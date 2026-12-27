import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s15992 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9002641686692668473352) (lf 57349) (lf 57349)) (node (lf 516155) (lf 9003056036550084984874) (lf 516155) (lf 516155)) (lf 16712114419) (lf 100059182366736)) (node (node (lf 1812045835) (lf 972858892767887372) (lf 1812045835) (lf 1812045835)) (node (lf 1089988771729391762) (lf 8707908145663846449220) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3187075) (lf 6442778652)) (node (node (lf 14429905047) (lf 8560054943508725055508) (lf 14429905047) (lf 14429905047)) (lf 778327) (lf 3293509) (lf 117653516173356)) (node (node (lf 1368103) (lf 972885282657959972) (lf 1368103) (lf 1368103)) (lf 62129454243881) (lf 10939072528) (lf 990873288258060308))) (node (node (node (lf 1409359877) (lf 8560027915313891016712) (lf 1409359877) (lf 1409359877)) (node (lf 12027664488512300269574) (lf 1062968271261499442) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 66528440295481) (lf 136347495546896)) (node (node (lf 15944059559947) (lf 8707610877302113878028) (lf 15944059559947) (lf 15944059559947)) (node (lf 12617996332616565440534) (lf 9003056064037875679324) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3244301) (lf 5234966556)) (node (node (lf 118757524668552) (lf 8117450179329202356244) (lf 118757524668552) (lf 118757524668552)) (lf 1925349) (lf 3359063) (lf 1116992771199991862)) (node (node (lf 57728185999369) (lf 1062968270321975332) (lf 57728185999369) (lf 57728185999369)) (lf 8255266859) (lf 13087146012) (lf 107758515421240))) (node (node (node (lf 13221666949) (lf 9002812823478508863496) (lf 13221666949) (lf 13221666949)) (node (lf 1777801) (lf 118761349333048) (lf 1777801) (lf 1777801)) (lf 8389615707) (lf 1116976278524887064)) (node (node (lf 3422724115) (lf 7305793435686459179020) (lf 3422724115) (lf 3422724115)) (lf 14564384921) (lf 3522845) (lf 3892674600)) (node (node (lf 270351) (lf 8560280123490093989908) (lf 270351) (lf 270351)) (lf 7047258149) (lf 3195235) (lf 119855089844314)) (node (node (lf 1466419) (lf 1062940778772758566) (lf 1466419) (lf 1466419)) (lf 62129722662957) (lf 13086867514) (lf 1099000917779185732))) (node (node (node (lf 13356032135) (lf 9002893888271801679880) (lf 13356032135) (lf 13356032135)) (node (lf 1810629) (lf 972886384317087812) (lf 1810629) (lf 1810629)) (lf 1007735) (lf 83571205570584)) (node (node (lf 10268876947) (lf 8707908114877520871436) (lf 10268876947) (lf 10268876947)) (lf 9224371956933029675162) (lf 3309867) (lf 117656066375720)) (node (node (lf 6509830169) (lf 7748398213060121411620) (lf 6509830169) (lf 6509830169)) (lf 15369543845) (lf 3375481) (lf 738667311078342668)) (node (node (lf 93696104730989123407757334) (lf 1098971775351849002) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1990771) (lf 2684583952) (lf 127557845188703)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7748299118475156291592) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 614467) (lf 990889780730855474) (lf 614467) (lf 614467)) (lf 8121147479) (lf 6442811408)) (node (node (lf 5033517067) (lf 6125057699778824273932) (lf 5033517067) (lf 5033517067)) (node (lf 7852499027) (lf 990910678834053194) (lf 7852499027) (lf 7852499027)) (lf 3260675) (lf 100059182366748)) (node (node (lf 31337759285257) (lf 972875385979420692) (lf 31337759285257) (lf 31337759285257)) (lf 1585337444088922204) (lf 3227975) (lf 117654187327532)) (node (node (lf 12282290311) (lf 9002893903664964468772) (lf 12282290311) (lf 12282290311)) (lf 66527500738601) (lf 13087014928) (lf 1098959680724262932))) (node (node (node (lf 4630618117) (lf 972868788104249352) (lf 4630618117) (lf 4630618117)) (node (lf 1035945575395639430) (lf 9003056040948131495986) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 13872528070710259515448) (lf 7516979216)) (node (node (lf 9463480452) (lf 972870987395973132) (lf 9463480452) (lf 9463480452)) (lf 135804250415315) (lf 3457297) (lf 136347495546908)) (node (node (lf 6107127827) (lf 7748524305053594992660) (lf 6107127827) (lf 6107127827)) (lf 1925351) (lf 3490135) (lf 136347495825466)) (node (node (lf 15771984011) (lf 9003001990056021557284) (lf 15771984011) (lf 15771984011)) (lf 15906726091) (lf 4496654376) (lf 120952655151160))) (node (node (node (lf 1006706695) (lf 945830694041878536) (lf 1006706695) (lf 1006706695)) (node (lf 12175328519692063694914) (lf 120960775323704) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16846315739) (lf 83568118530072)) (node (node (lf 12013707411) (lf 8560172032700990390284) (lf 12013707411) (lf 12013707411)) (lf 1794139) (lf 3522847) (lf 6442811432)) (node (node (lf 188431) (lf 9003074038853966594068) (lf 188431) (lf 188431)) (lf 7852564549) (lf 3309929) (lf 136347764326512)) (node (node (lf 1089971177395601554) (lf 972886382303821862) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 15906717924) (lf 13087146062) (lf 1044943972181205062))) (node (node (node (lf 13745036271621) (lf 1062968268442927112) (lf 13745036271621) (lf 13745036271621)) (node (lf 1810573) (lf 9002902928456405270596) (lf 1810573) (lf 1810573)) (lf 115457138689183988937637950) (lf 83571205849112)) (node (node (lf 1677910035) (lf 738671706507608084) (lf 1677910035) (lf 1677910035)) (lf 68725987057755) (lf 3424567) (lf 8322285608)) (node (node (lf 352291) (lf 9002776810074652622884) (lf 352291) (lf 352291)) (lf 7047274535) (lf 3187075) (lf 945832893937762316)) (node (node (lf 100617260679318) (lf 8707746001783609655338) (lf 100617260679318) (lf 100617260679318)) (lf 16577896691) (lf 6442680336) (lf 1099000919389798492)))) (node (node (node (node (lf 1597573) (lf 6125057697579801018376) (lf 1597573) (lf 1597573)) (node (lf 1663171) (lf 8117459203021131530290) (lf 1663171) (lf 1663171)) (lf 16712130791) (lf 100063074762768)) (node (node (lf 13624254603) (lf 7748371178268217606156) (lf 13624254603) (lf 13624254603)) (node (lf 7852417045) (lf 8560280157574954451026) (lf 7852417045) (lf 7852417045)) (lf 3326211) (lf 119852807585820)) (node (node (lf 10330428900450345598984) (lf 118757188370452) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1585337444088922144) (lf 3244363) (lf 7516979244)) (node (node (lf 22542605918217) (lf 9002902910864219226148) (lf 22542605918217) (lf 22542605918217)) (lf 16712016103) (lf 83567380365336) (lf 118758262431780))) (node (node (node (lf 9463472261) (lf 765686707202113544) (lf 9463472261) (lf 9463472261)) (node (lf 1908935) (lf 118760409694264) (lf 1908935) (lf 1908935)) (lf 136905775456473) (lf 8322416656)) (node (node (lf 1171595) (lf 9002812825677532119052) (lf 1171595) (lf 1171595)) (lf 118211661586583) (lf 3375385) (lf 119855089664028)) (node (node (lf 119857170497674) (lf 972892978165727252) (lf 119857170497674) (lf 119857170497674)) (lf 1990891) (lf 3375457) (lf 136347495694414)) (node (node (lf 59926403964941) (lf 972870989140803622) (lf 59926403964941) (lf 59926403964941)) (lf 16846250187) (lf 13086867500) (lf 909834883244310596))) (node (node (node (lf 9597689991) (lf 1062924286098341896) (lf 9597689991) (lf 9597689991)) (node (lf 14698504331) (lf 1044956066809086008) (lf 14698504331) (lf 14698504331)) (lf 114852675792889672658419804) (lf 83571205537816)) (node (node (lf 12013756563) (lf 8117513225325939146764) (lf 12013756563) (lf 12013756563)) (lf 121510733439179) (lf 3309861) (lf 100062001020968)) (node (node (lf 1826971) (lf 972868789983297572) (lf 1826971) (lf 1826971)) (lf 16443580645) (lf 3375473) (lf 891787499385962504)) (node (node (lf 16443138213) (lf 8560280133385698639910) (lf 16443138213) (lf 16443138213)) (lf 1958123) (lf 10939760736) (lf 990902975072010314))) (node (node (node (lf 9740061023700435124228) (lf 8707908112678497615880) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12322920488879339913230) (lf 9002956971651933814852) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 137455464202462) (lf 1116976278525444120)) (node (node (lf 5838659603) (lf 8117306064141126238228) (lf 5838659603) (lf 5838659603)) (lf 68725718605853) (lf 3359035) (lf 100060793061420)) (node (node (lf 1400995) (lf 882795691481956388) (lf 1400995) (lf 1400995)) (lf 15638257831) (lf 3441021) (lf 1062926485121916940)) (node (node (lf 31339772715033) (lf 9002956957358282653738) (lf 31339772715033) (lf 31339772715033)) (lf 16577880243) (lf 2953117712) (lf 5460866824533992112136)))) (node (node (node (node (lf 1335435) (lf 7305649318299359805448) (lf 1335435) (lf 1335435)) (node (lf 1876165) (lf 8117513246216660074546) (lf 1876165) (lf 1876165)) (lf 16577781943) (lf 136347495383056)) (node (node (lf 13624369291) (lf 9002749775282748817420) (lf 13624369291) (lf 13624369291)) (node (lf 7852302357) (lf 1098999269853921372) (lf 7852302357) (lf 7852302357)) (lf 3293449) (lf 8321859612)) (node (node (lf 119307280490633) (lf 1098959680723943444) (lf 119307280490633) (lf 119307280490633)) (lf 942187) (lf 3457359) (lf 8322416684)) (node (node (lf 57727112241161) (lf 8707809048879858073636) (lf 57727112241161) (lf 57727112241161)) (lf 7315742795) (lf 13086588956) (lf 1098969576328912934))) (node (node (node (lf 10000375941) (lf 9002776794681489833992) (lf 10000375941) (lf 10000375941)) (node (lf 1613961) (lf 1098986069003108408) (lf 1613961) (lf 1613961)) (lf 136905708339416) (lf 83568118431768)) (node (node (lf 1224996691971784716) (lf 990868890009927692) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 9076798002144061571222) (lf 3391773) (lf 136347495825436)) (node (node (lf 10478164980977407000588) (lf 990910675210174484) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1876069) (lf 3490145) (lf 117655261151318)) (node (node (lf 1958059) (lf 882796790993584166) (lf 1958059) (lf 1958059)) (lf 1941613) (lf 136347495268387) (lf 1004423676336767044))) (node (node (node (lf 11208351879) (lf 972885280778911752) (lf 11208351879) (lf 11208351879)) (node (lf 1941707) (lf 1099005860212703288) (lf 1941707) (lf 1941707)) (lf 14020102025498824900700) (lf 963853888912719896)) (node (node (lf 15944596496403) (lf 1062968268711362572) (lf 15944596496403) (lf 15944596496403)) (lf 120410684874907) (lf 3309863) (lf 136347495383080)) (node (node (lf 2214830105) (lf 9002758795676143108132) (lf 2214830105) (lf 2214830105)) (lf 15906676933) (lf 3482023) (lf 1044909887320743944)) (node (node (lf 16443023509) (lf 118758664765482) (lf 16443023509) (lf 16443023509)) (lf 1657386792662171752) (lf 83569326358544) (lf 1004423677276291154))) (node (node (node (lf 10268778629) (lf 6272559594774731063308) (lf 10268778629) (lf 10268778629)) (node (lf 5839151123) (lf 1098997069488488516) (lf 5839151123) (lf 5839151123)) (lf 8658034801) (lf 1116976278794076184)) (node (node (lf 12282175639) (lf 9002758786880050085908) (lf 12282175639) (lf 12282175639)) (lf 8389369885) (lf 3547567) (lf 100063880069164)) (node (node (lf 88255274378863047984037892) (lf 1062939679261130788) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 16577781927) (lf 3359103) (lf 1004410478975811604)) (node (node (lf 1405189058262908968) (lf 1098997067743658026) (lf 1405189058262908968) (lf 1405189058262908968)) (lf 9224480056519836713138) (lf 6442778640) (lf 7231754255613330292744))))) (node (node (node (node (node (lf 90117) (lf 6051198663690790535176) (lf 90117) (lf 90117)) (node (lf 516151) (lf 9003074050948594499626) (lf 516151) (lf 516151)) (lf 16712114405) (lf 3892674576)) (node (node (lf 2885787659) (lf 8559955859918876213260) (lf 2885787659) (lf 2885787659)) (node (lf 1089990970752647314) (lf 9003056050843736145988) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 3195139) (lf 7516520476)) (node (node (lf 1253401) (lf 8707628896098669903892) (lf 1253401) (lf 1253401)) (lf 778319) (lf 3342661) (lf 6443089964)) (node (node (lf 10846928731713944436742) (lf 8117450188125295378468) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 66527500754985) (lf 13086588944) (lf 1004423673115541524))) (node (node (node (lf 2483101701) (lf 8707601867903835865096) (lf 2483101701) (lf 2483101701)) (node (lf 12027736546106338197510) (lf 1098997068280528946) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 66528306077753) (lf 8322138128)) (node (node (lf 24740957921293) (lf 765688906225369100) (lf 24740957921293) (lf 24740957921293)) (node (lf 12618104422856248672278) (lf 9003074085033454960744) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3326221) (lf 7516667932)) (node (node (lf 3959660571) (lf 8560172037099036901396) (lf 3959660571) (lf 3959660571)) (lf 1990885) (lf 3408215) (lf 1116992771468492854)) (node (node (lf 1400875) (lf 1098997067341004836) (lf 1400875) (lf 1400875)) (lf 7181262891) (lf 13087244316) (lf 14496030776))) (node (node (node (lf 13221798021) (lf 882780298319167496) (lf 13221798021) (lf 13221798021)) (node (lf 1908873) (lf 990907372917112888) (lf 1908873) (lf 1908873)) (lf 8389615675) (lf 83571205439512)) (node (node (lf 5570453523) (lf 7748515293456293724172) (lf 5570453523) (lf 5570453523)) (lf 136903762043033) (lf 3359007) (lf 5234851880)) (node (node (lf 778273) (lf 9003001981259928535060) (lf 778273) (lf 778273)) (lf 7852630117) (lf 3309923) (lf 136347495825504)) (node (node (lf 11289920813158002606098) (lf 1098969576328593446) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 68727060930605) (lf 13087146042) (lf 909835982755938374))) (node (node (node (lf 1122313) (lf 8117513223126915891208) (lf 1122313) (lf 1122313)) (node (lf 1941701) (lf 8117459212916736180292) (lf 1941701) (lf 1941701)) (lf 1007727) (lf 819738701508034584)) (node (node (lf 10268876933) (lf 9003056020057410568204) (lf 10268876933) (lf 10268876933)) (lf 9224371956933029609626) (lf 3162419) (lf 119855089664040)) (node (node (lf 6509830161) (lf 972870989006585892) (lf 6509830161) (lf 6509830161)) (lf 9003074085041038983332) (lf 3424633) (lf 76972189745164)) (node (node (lf 100617327796375) (lf 972885283060613162) (lf 100617327796375) (lf 100617327796375)) (lf 7852679251) (lf 2953019408) (lf 129756868477023)))) (node (node (node (node (lf 1106053) (lf 972858892499451912) (lf 1106053) (lf 1106053)) (node (lf 680003) (lf 1098976173398360114) (lf 680003) (lf 680003)) (lf 8121147447) (lf 7516553232)) (node (node (lf 9597722763) (lf 738667308461096972) (lf 9597722763) (lf 9597722763)) (node (lf 6241804309) (lf 990910679370924114) (lf 6241804309) (lf 6241804309)) (lf 3285391) (lf 3892674588)) (node (node (lf 10330320810210796666888) (lf 9002812830075578630164) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1585320401457348640) (lf 3293511) (lf 117655261069356)) (node (node (lf 15503646887) (lf 972886382169604132) (lf 15503646887) (lf 15503646887)) (lf 66528037642281) (lf 13087146000) (lf 1099000914557960212))) (node (node (node (lf 2483200005) (lf 8560036922513145774088) (lf 2483200005) (lf 2483200005)) (node (lf 1630405) (lf 9003074055346641010738) (lf 1630405) (lf 1630405)) (lf 13872528070710259417144) (lf 136347495694352)) (node (node (lf 1140973579) (lf 8117333081340843999244) (lf 1140973579) (lf 1140973579)) (lf 119311441748119) (lf 3490065) (lf 8322138140)) (node (node (lf 6107389979) (lf 8117459186528457113620) (lf 6107389979) (lf 6107389979)) (lf 1990887) (lf 3359067) (lf 8322416698)) (node (node (lf 128654337392778) (lf 8707908128071660404772) (lf 128654337392778) (lf 128654337392778)) (lf 15906726059) (lf 13086588968) (lf 129749620613176))) (node (node (node (lf 2617319431) (lf 118756383064072) (lf 2617319431) (lf 2617319431)) (node (lf 12175256455500754599946) (lf 127557845188664) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16846250203) (lf 83569326489624)) (node (node (lf 14161191059) (lf 8707745985290935238668) (lf 14161191059) (lf 14161191059)) (lf 51133398278219) (lf 3178789) (lf 7516553256)) (node (node (lf 778255) (lf 747687701855387684) (lf 778255) (lf 778255)) (lf 7852564517) (lf 3178861) (lf 630578720997998600)) (node (node (lf 1466533) (lf 1044953871946678310) (lf 1466533) (lf 1466533)) (lf 1957999) (lf 13087244366) (lf 1062958370959122502))) (node (node (node (lf 22541129293829) (lf 1098997065461956616) (lf 22541129293829) (lf 22541129293829)) (node (lf 1941645) (lf 972892981386952772) (lf 1941645) (lf 1941645)) (lf 2056439) (lf 981868288093667352)) (node (node (lf 1677910023) (lf 7231862348601457147924) (lf 1677910023) (lf 1677910023)) (lf 53332555816989) (lf 3506487) (lf 136347495825448)) (node (node (lf 417827) (lf 972875387053162532) (lf 417827) (lf 417827)) (lf 6912794663) (lf 3219847) (lf 118756651819020)) (node (node (lf 135252212596902) (lf 9002893906963499352106) (lf 135252212596902) (lf 135252212596902)) (lf 16846332147) (lf 7516422160) (lf 1062977062656868447)))) (node (node (node (node (lf 1138823) (lf 6272631650169745866760) (lf 1138823) (lf 1138823)) (node (lf 1728707) (lf 9002902918560800620594) (lf 1728707) (lf 1728707)) (lf 16712130775) (lf 1116992771199516688)) (node (node (lf 11476787339) (lf 972867688861040652) (lf 11476787339) (lf 11476787339)) (node (lf 7852499013) (lf 9003002015344788996178) (lf 7852499013) (lf 7852499013)) (lf 3350935) (lf 6442811420)) (node (node (lf 10330428900450345582600) (lf 990873288056438804) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 843877) (lf 3293515) (lf 136347495694380)) (node (node (lf 57727112241189) (lf 972888581192892452) (lf 57727112241189) (lf 57727112241189)) (lf 16712016101) (lf 107212584615960) (lf 990882084351082532))) (node (node (node (lf 10000343173) (lf 972870987127537672) (lf 10000343173) (lf 10000343173)) (node (lf 1630345) (lf 990899676335603768) (lf 1630345) (lf 1630345)) (lf 136905641238745) (lf 136347764326416)) (node (node (lf 1171591) (lf 882782497342423052) (lf 1171591) (lf 1171591)) (lf 135804116066455) (lf 3424537) (lf 7516979228)) (node (node (lf 85837127537679366701088780) (lf 8117513229723985657876) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1925315) (lf 3408225) (lf 8322285646)) (node (node (lf 59926403915789) (lf 972875387187380262) (lf 59926403915789) (lf 59926403915789)) (lf 16846250155) (lf 10939531308) (lf 1004418178778546244))) (node (node (node (lf 10134560903) (lf 1098953083654176776) (lf 10134560903) (lf 10134560903)) (node (lf 1053962173196812426) (lf 1062970465587003448) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 14020102025499227619436) (lf 819738698689380376)) (node (node (lf 14161240211) (lf 9002956940865608237068) (lf 14161240211) (lf 14161240211)) (lf 138003542139091) (lf 3326245) (lf 100063074762792)) (node (node (lf 1237135) (lf 8117315080136474017828) (lf 1237135) (lf 1237135)) (lf 15638241477) (lf 3408241) (lf 909801897895477256)) (node (node (lf 1351829) (lf 8707908129171172032550) (lf 1351829) (lf 1351829)) (lf 62129856946281) (lf 83564762955792) (lf 1044946171204460618))) (node (node (node (lf 9740061028098481635332) (lf 9003056017858387312648) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1728595) (lf 990910678431400004) (lf 1728595) (lf 1728595)) (lf 8658067577) (lf 83571205996568)) (node (node (lf 5838921751) (lf 8707601874500905631764) (lf 5838921751) (lf 5838921751)) (lf 8389402717) (lf 3506491) (lf 100062001020972)) (node (node (lf 1466531) (lf 118758262112292) (lf 1466531) (lf 1466531)) (lf 16040911047) (lf 3473789) (lf 1098955282677751820)) (node (node (lf 66524279136297) (lf 990910676686569514) (lf 66524279136297) (lf 66524279136297)) (lf 16846315731) (lf 100059182333968) (lf 6051162634893771505672)))) (node (node (node (node (lf 1597579) (lf 7748371176069194350600) (lf 1597579) (lf 1597579)) (node (lf 1613957) (lf 8560235103986494619698) (lf 1613957) (lf 1613957)) (lf 16577650871) (lf 8321974288)) (node (node (lf 13624500363) (lf 747674507715854348) (lf 13624500363) (lf 13624500363)) (node (lf 1531287651154952212) (lf 1062977069904658536) (lf 1531287651154952212) (lf 1531287651154952212)) (lf 3326217) (lf 100060793061404)) (node (node (lf 84122707067016) (lf 7305793440084505690132) (lf 84122707067016) (lf 84122707067016)) (lf 942147) (lf 3490127) (lf 136347764326444)) (node (node (lf 31338833158153) (lf 9002956954059747770404) (lf 31338833158153) (lf 31338833158153)) (lf 7315742763) (lf 13086703644) (lf 1098971775352168490))) (node (node (node (lf 11074117765) (lf 7748434226463977652232) (lf 11074117765) (lf 11074117765)) (node (lf 15638143173) (lf 118760543928376) (lf 15638143173) (lf 15638143173)) (lf 136905574121688) (lf 981868287690506264)) (node (node (lf 1224996691971784712) (lf 1044912086343680012) (lf 1224996691971784712) (lf 1224996691971784712)) (lf 9076798002144061472918) (lf 3440925) (lf 8322416668)) (node (node (lf 10478164982626875768844) (lf 1044953870738718740) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 7315726437) (lf 3514795) (lf 117656066457686)) (node (node (lf 1368207) (lf 118758396330022) (lf 1368207) (lf 1368207)) (lf 68727060930667) (lf 136347495456812) (lf 1044942872669577284))) (node (node (node (lf 13355835527) (lf 8117450172732132589576) (lf 13355835527) (lf 13355835527)) (node (lf 1663117) (lf 1099008059235991608) (lf 1663117) (lf 1663117)) (lf 1056891) (lf 83569326522392)) (node (node (lf 15944596496389) (lf 1098997065730392076) (lf 15944596496389) (lf 15944596496389)) (lf 138003407855771) (lf 3326247) (lf 8321974312)) (node (node (lf 2214830097) (lf 765702100364902436) (lf 2214830097) (lf 2214830097)) (lf 15906676901) (lf 3506545) (lf 1062924286098661384)) (node (node (lf 134152365310100) (lf 990885382684344362) (lf 134152365310100) (lf 134152365310100)) (lf 1657395039200723052) (lf 83570400100368) (lf 1099000918718709842))) (node (node (node (lf 83572078723204) (lf 666609714423037964) (lf 83572078723204) (lf 83572078723204)) (node (lf 63228026183699) (lf 8560280149878373056580) (lf 63228026183699) (lf 63228026183699)) (lf 8658034785) (lf 2953117724)) (node (node (lf 14429659287) (lf 765693304271880212) (lf 14429659287) (lf 14429659287)) (lf 1810650) (lf 3178821) (lf 6442926124)) (node (node (lf 10773348921001831055364) (lf 1098968476816965668) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 15503777959) (lf 3383707) (lf 1004418175557320724)) (node (node (lf 1405189058262794264) (lf 8707854088174666743850) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 2007157) (lf 7516520464) (lf 972854494452875272))))) (node (node (node (node (node (lf 90119) (lf 666607515399782408) (lf 90119) (lf 90119)) (node (lf 565315) (lf 945853783786061874) (lf 565315) (lf 565315)) (lf 136355885498596) (lf 5234851856)) (node (node (lf 5033271307) (lf 8707529812508821061644) (lf 5033271307) (lf 5033271307)) (node (lf 8929206034056095482002) (lf 9003074065242245660740) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3219847) (lf 136347495235612)) (node (node (lf 13745439023113) (lf 9002776801278559600660) (lf 13745439023113) (lf 13745439023113)) (lf 1827035) (lf 3162439) (lf 136347495546924)) (node (node (lf 10847144904496058220550) (lf 8560172045895129923620) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 66528037642341) (lf 13086703632) (lf 1044916484390510612))) (node (node (node (lf 4630585349) (lf 9002749773083725561864) (lf 4630585349) (lf 4630585349)) (node (lf 12027736550504384708614) (lf 8560280139982768406578) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 13872528070710259515496) (lf 117655261069328)) (node (node (lf 9887652990688889487364) (lf 7231889365801174908940) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 12618104422856248573974) (lf 3375377) (lf 6443089948)) (node (node (lf 6107144219) (lf 8707745989688981749780) (lf 6107144219) (lf 6107144219)) (lf 1876163) (lf 3424599) (lf 7516979258)) (node (node (lf 10994736873683535806474) (lf 8560280132286187012132) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 16040960235) (lf 2953117731) (lf 14496292920))) (node (node (node (lf 7231862348606289805445) (lf 891787497708126216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1044953874094915720) (lf 1044950569250865208) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 8255332443) (lf 83565836828696)) (node (node (lf 10134659219) (lf 972885281047347212) (lf 10134659219) (lf 10134659219)) (lf 16711884953) (lf 3473695) (lf 117653515894824)) (node (node (lf 221207) (lf 8707908119275567382548) (lf 221207) (lf 221207)) (lf 7315693637) (lf 3178857) (lf 8322416736)) (node (node (lf 12282388627) (lf 972885282792177702) (lf 12282388627) (lf 12282388627)) (lf 13429734148749317144620) (lf 13087244346) (lf 118760544133190))) (node (node (node (lf 13745036271623) (lf 9002956938666584981512) (lf 13745036271623) (lf 13745036271623)) (node (lf 1613965) (lf 8560181070686570725444) (lf 1613965) (lf 1613965)) (lf 974959) (lf 819738703387082776)) (node (node (lf 83572884127876) (lf 9003074034455920082956) (lf 83572884127876) (lf 83572884127876)) (lf 1810525) (lf 3227955) (lf 7516979240)) (node (node (lf 303139) (lf 8117333094534983532580) (lf 303139) (lf 303139)) (lf 7986815079) (lf 3449251) (lf 882782499154460684)) (node (node (lf 135801968418983) (lf 8117450191423830261802) (lf 135801968418983) (lf 135801968418983)) (lf 7852679219) (lf 3892543504) (lf 134154915053663)))) (node (node (node (node (lf 1138821) (lf 8707529810309797806088) (lf 1138821) (lf 1138821)) (node (lf 1614019) (lf 972885283597484082) (lf 1614019) (lf 1614019)) (lf 7986667575) (lf 136347495268368)) (node (node (lf 10403029131) (lf 7231862344203410636812) (lf 10403029131) (lf 10403029131)) (node (lf 7852417093) (lf 1062968273408983122) (lf 7852417093) (lf 7852417093)) (lf 3293443) (lf 5234851868)) (node (node (lf 10330428900450345598996) (lf 882786895388934164) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12987084341976450695200) (lf 3342663) (lf 1117010363385823276)) (node (node (lf 1035927981061849222) (lf 8117459195324550135844) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 13282160193960349040680) (lf 13087244304) (lf 882795693293994020))) (node (node (node (lf 4630683653) (lf 8707610875103090622472) (lf 4630683653) (lf 4630683653)) (node (lf 13356277897) (lf 891820483057057848) (lf 13356277897) (lf 13356277897)) (lf 136905775554793) (lf 8322285584)) (node (node (lf 1140973575) (lf 8560054939110678544396) (lf 1140973575) (lf 1140973575)) (lf 135804250415303) (lf 3522833) (lf 119853210615836)) (node (node (lf 14698111123) (lf 9002902902068126203924) (lf 14698111123) (lf 14698111123)) (lf 1892547) (lf 3391835) (lf 117654187327566)) (node (node (lf 24741897609229) (lf 9003056033251550101540) (lf 24741897609229) (lf 24741897609229)) (lf 16040943819) (lf 10939662376) (lf 134148203995192))) (node (node (node (lf 4764803079) (lf 990866690986672136) (lf 4764803079) (lf 4764803079)) (node (lf 12175328513094792527882) (lf 129756868476984) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 138004951548122) (lf 83570400231448)) (node (node (lf 12013723795) (lf 9002893890470824935436) (lf 12013723795) (lf 12013723795)) (lf 104575551798932480008470554) (lf 3195173) (lf 136347495268392)) (node (node (lf 86441664369572614215221262) (lf 7231871364596804927524) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 6778560549) (lf 3244397) (lf 738665112055087112)) (node (node (lf 1466517) (lf 1062968270456193062) (lf 1466517) (lf 1466517)) (lf 7584211051) (lf 7516979235) (lf 1098987168514957382))) (node (node (node (lf 22541666230281) (lf 8560280116893024223240) (lf 22541666230281) (lf 22541666230281)) (node (lf 1062970471896088716) (lf 8117513256112264724548) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 2056431) (lf 981868289972715544)) (node (node (lf 3691192343) (lf 7748371182666264117268) (lf 3691192343) (lf 3691192343)) (lf 8389369947) (lf 3277113) (lf 8322416680)) (node (node (lf 1351843) (lf 8117369123332002562084) (lf 1351843) (lf 1351843)) (lf 16040927463) (lf 3391869) (lf 990868890211549196)) (node (node (lf 135252212596886) (lf 8707755008982864412714) (lf 135252212596886) (lf 135252212596886)) (lf 16443662547) (lf 136347495137296) (lf 1099005860212703327)))) (node (node (node (node (lf 1204359) (lf 738665109437841416) (lf 1204359) (lf 1204359)) (node (lf 1613893) (lf 9002920932959310135346) (lf 1613893) (lf 1613893)) (lf 16712130743) (lf 5234966544)) (node (node (lf 13624270987) (lf 8117306059743079727116) (lf 13624270987) (lf 13624270987)) (node (lf 6241689621) (lf 9003056058540317540434) (lf 6241689621) (lf 6241689621)) (lf 3178761) (lf 7516553244)) (node (node (lf 84122774184073) (lf 1044916484390191124) (lf 84122774184073) (lf 84122774184073)) (lf 876645) (lf 3342667) (lf 8322285612)) (node (node (lf 31338833174537) (lf 972892979239469092) (lf 31338833174537) (lf 31338833174537)) (lf 136355080093924) (lf 2953076764) (lf 1044925280483532836))) (node (node (node (lf 11074084997) (lf 8560054936911655288840) (lf 11074084997) (lf 11074084997)) (node (lf 1777861) (lf 1044942872669356088) (lf 1777861) (lf 1777861)) (lf 136905708437736) (lf 83565568294936)) (node (node (lf 10035172900632860393480) (lf 945832893065134092) (lf 10035172900632860393480) (lf 10035172900632860393480)) (lf 9076798002144061571270) (lf 3490073) (lf 136347495694364)) (node (node (lf 10478164982626875818004) (lf 8560235087493820203028) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1990851) (lf 3440993) (lf 8322416718)) (node (node (lf 1400999) (lf 8117369124431514189862) (lf 1400999) (lf 1400999)) (lf 15772246187) (lf 13087014956) (lf 118760409915460))) (node (node (node (lf 11208302727) (lf 7305793433487435923464) (lf 11208302727) (lf 11208302727)) (node (lf 1663173) (lf 1098999263142838328) (lf 1663173) (lf 1663173)) (lf 14020102025499227619420) (lf 83566776385560)) (node (node (lf 14161436819) (lf 990910674673303564) (lf 14161436819) (lf 14161436819)) (lf 121510733439131) (lf 3162407) (lf 100063880069160)) (node (node (lf 1826967) (lf 8560036937906308562980) (lf 1826967) (lf 1826967)) (lf 15638241445) (lf 3441009) (lf 118756383383560)) (node (node (lf 2007205) (lf 9002812842170206535722) (lf 2007205) (lf 2007205)) (lf 70926084186217) (lf 83565568262160) (lf 1098989367538212938))) (node (node (node (lf 9740061028098951421956) (lf 9003074032256896827400) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 6107619411) (lf 1044953873959944260) (lf 6107619411) (lf 6107619411)) (lf 8658067569) (lf 1116976278525575192)) (node (node (lf 10268893331) (lf 747678905762365460) (lf 10268893331) (lf 10268893331)) (lf 6510321693) (lf 3522875) (lf 100063074762796)) (node (node (lf 1351717) (lf 990882084149461028) (lf 1351717) (lf 1351717)) (lf 16040911015) (lf 3506557) (lf 81368088772628)) (node (node (lf 66524279136281) (lf 1044953872215113770) (lf 66524279136281) (lf 66524279136281)) (lf 16846315699) (lf 3892641808) (lf 6272523563778688778248)))) (node (node (node (node (lf 7158066364012550996100) (lf 972867688592605192) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1630279) (lf 990910677223440434) (lf 1630279) (lf 1630279)) (lf 9150697582724241866934) (lf 117653516173328)) (node (node (lf 7453250302387237781643) (lf 972868788372684812) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1761367) (lf 1099005866923688040) (lf 1761367) (lf 1761367)) (lf 3178765) (lf 100062001020956)) (node (node (lf 118757524684948) (lf 7748515297854340235284) (lf 118757524684948) (lf 118757524684948)) (lf 106994141370981130044981282) (lf 3539279) (lf 1116992771199860790)) (node (node (lf 57728185999397) (lf 990910676283916324) (lf 57728185999397) (lf 57728185999397)) (lf 7449960491) (lf 13086867484) (lf 1098976173398417458))) (node (node (node (lf 13221601413) (lf 972875385174114312) (lf 13221601413) (lf 13221601413)) (node (lf 14564237449) (lf 1062958370958917688) (lf 14564237449) (lf 14564237449)) (lf 2056315) (lf 83569326391320)) (node (node (lf 1224996691971768328) (lf 1062926485121597452) (lf 1224996691971768328) (lf 1224996691971768328)) (lf 9076798001593970114710) (lf 3473693) (lf 136347764326428)) (node (node (lf 270363) (lf 1062968269248233492) (lf 270363) (lf 270363)) (lf 7852597349) (lf 3539297) (lf 119854284406874)) (node (node (lf 1958055) (lf 990883183661088806) (lf 1958055) (lf 1958055)) (lf 62129722712109) (lf 136352529055788) (lf 1062957271447494724))) (node (node (node (lf 11208417415) (lf 8560172030501967134728) (lf 11208417415) (lf 11208417415)) (node (lf 15906463941) (lf 7453376426261984362564) (lf 15906463941) (lf 15906463941)) (lf 1056879) (lf 83570400264216)) (node (node (lf 1946361877) (lf 8707854071681992327180) (lf 1946361877) (lf 1946361877)) (lf 9224371956933029675210) (lf 3162411) (lf 6443089960)) (node (node (lf 6509830173) (lf 7231889378995314442276) (lf 6509830173) (lf 6509830173)) (lf 16443547845) (lf 3539313) (lf 1098953083654496264)) (node (node (lf 1499191) (lf 1044928579018096682) (lf 1499191) (lf 1499191)) (lf 1657395039200723048) (lf 1116976278524854288) (lf 120960775348316))) (node (node (node (lf 1138699) (lf 7231790286609372577804) (lf 1138699) (lf 1138699)) (node (lf 1089990970954113218) (lf 8707854102468317904964) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 8657969249) (lf 100059182333980)) (node (node (lf 12282159251) (lf 7231889370199221420052) (lf 12282159251) (lf 12282159251)) (lf 794719) (lf 3195205) (lf 7516667948)) (node (node (lf 10773348923200854310916) (lf 7453367401470543560740) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1908841) (lf 3506559) (lf 118757188689940)) (node (node (lf 11585104751532957909018) (lf 9003001993354556440618) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 68727597867123) (lf 136347495235600) (lf 8559919828922833928200))))) (node (node (node (node (node (lf 155655) (lf 7231790284410349322248) (lf 155655) (lf 155655)) (node (lf 581699) (lf 118759201636402) (lf 581699) (lf 581699)) (lf 2023543) (lf 117653515894800)) (node (node (lf 2885902347) (lf 9002677717688710758412) (lf 2885902347) (lf 2885902347)) (node (lf 6241804357) (lf 9002956972751445442630) (lf 6241804357) (lf 6241804357)) (lf 3227907) (lf 8321826844)) (node (node (lf 18143619751945) (lf 7231925398996240449556) (lf 18143619751945) (lf 18143619751945)) (lf 1827031) (lf 3211591) (lf 8322138156)) (node (node (lf 88859811120682653817520134) (lf 8707745998485074772004) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 62129454227497) (lf 10939531280) (lf 1098959680724000788))) (node (node (node (lf 2483134469) (lf 747672308692598792) (lf 2483134469) (lf 2483134469)) (node (lf 14430036103) (lf 9003001997752602951730) (lf 14430036103) (lf 14430036103)) (lf 113643749955258445950943288) (lf 117656066375696)) (node (node (lf 9887652997285959254020) (lf 7305676342096147333132) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 119311441748167) (lf 3408145) (lf 7516831772)) (node (node (lf 3959644179) (lf 9002893894868871446548) (lf 3959644179) (lf 3959644179)) (lf 1876131) (lf 3473751) (lf 8322285626)) (node (node (lf 90068884532266470469812234) (lf 8707854084876131860516) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 16846266603) (lf 10939105320) (lf 14967046200))) (node (node (node (lf 1105927) (lf 909801896486043656) (lf 1105927) (lf 1105927)) (node (lf 1663051) (lf 1098993765584617528) (lf 1663051) (lf 1663051)) (lf 8255135803) (lf 819738698689347608)) (node (node (lf 10403094675) (lf 8117450174931155845132) (lf 10403094675) (lf 10403094675)) (lf 136354006220952) (lf 3490079) (lf 119852807585832)) (node (node (lf 221199) (lf 9003056024455457079316) (lf 221199) (lf 221199)) (lf 7315693605) (lf 3211625) (lf 136347764326496)) (node (node (lf 16308953267) (lf 8560172046994641551398) (lf 16308953267) (lf 16308953267)) (lf 13429788191944845590572) (lf 10939531342) (lf 990900776048754758))) (node (node (node (lf 22541129293831) (lf 1044953869933412360) (lf 22541129293831) (lf 22541129293831)) (node (lf 1941725) (lf 8707755023276515573828) (lf 1941725) (lf 1941725)) (lf 909407) (lf 83569326800920)) (node (node (lf 1237015) (lf 6272631656766815633428) (lf 1237015) (lf 1237015)) (lf 6510321755) (lf 3277107) (lf 136347495694376)) (node (node (lf 319523) (lf 8560054952304818077732) (lf 319523) (lf 319523)) (lf 7047274567) (lf 3506553) (lf 909804096918732812)) (node (node (lf 135801968320663) (lf 8560172049193664806954) (lf 135801968320663) (lf 135801968320663)) (lf 7718199347) (lf 5234720784) (lf 134155385634932)))) (node (node (node (node (lf 1204357) (lf 9002677715489687502856) (lf 1204357) (lf 1204357)) (node (lf 1630403) (lf 9002893911361545863218) (lf 1630403) (lf 1630403)) (lf 16712130803) (lf 8321859600)) (node (node (lf 11476770955) (lf 7305649320498383061004) (lf 11476770955) (lf 11476770955)) (node (lf 5570600981) (lf 1098997070428012626) (lf 5570600981) (lf 5570600981)) (lf 3318163) (lf 117653515894812)) (node (node (lf 10330428896601853558792) (lf 945837291111645204) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12987084341976450695200) (lf 3162443) (lf 119855089664044)) (node (node (lf 31338833174565) (lf 8707755005684329529380) (lf 31338833174565) (lf 31338833174565)) (lf 13282196222757368004648) (lf 83565836787736) (lf 891802892548751396))) (node (node (node (lf 4630814725) (lf 9002758780282980319240) (lf 4630814725) (lf 4630814725)) (node (lf 1777863) (lf 945863679390810168) (lf 1777863) (lf 1777863)) (lf 136905775554777) (lf 136347495825424)) (node (node (lf 5301739535) (lf 9002776796880513089548) (lf 5301739535) (lf 5301739535)) (lf 135804116164807) (lf 3326229) (lf 119854284357660)) (node (node (lf 14698111115) (lf 9002920916466635718676) (lf 14698111115) (lf 14698111115)) (lf 1892515) (lf 3318163) (lf 7516979278)) (node (node (lf 59926403964965) (lf 9003074047650059616292) (lf 59926403964965) (lf 59926403964965)) (lf 16040943787) (lf 10939760680) (lf 891820484734795844))) (node (node (node (lf 4765048839) (lf 1044909887320424456) (lf 4765048839) (lf 4765048839)) (node (lf 12175328519691862294538) (lf 134154915053624) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 68727732084845) (lf 1116976278524985368)) (node (node (lf 14161207443) (lf 8707754992490189996044) (lf 14161207443) (lf 14161207443)) (lf 104576584825608357357961242) (lf 3260709) (lf 8321859624)) (node (node (lf 1269911) (lf 7748380198661611896868) (lf 1269911) (lf 1269911)) (lf 15906709733) (lf 3285391) (lf 882780300131205128)) (node (node (lf 2007219) (lf 1098997067475222566) (lf 2007219) (lf 2007219)) (lf 7584211023) (lf 10939662432) (lf 118760812568650))) (node (node (node (lf 9739988966106397196292) (lf 9003001974662858768392) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12322920488879339945998) (lf 8560235113882099269700) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 2023663) (lf 83570400690200)) (node (node (lf 5838675991) (lf 972867689397911572) (lf 5838675991) (lf 5838675991)) (lf 6241869853) (lf 3326265) (lf 136347764326440)) (node (node (lf 1368227) (lf 9002812838871671652388) (lf 1368227) (lf 1368227)) (lf 16577798375) (lf 3416479) (lf 1044912086343999500)) (node (node (lf 135252212498582) (lf 8707773023381373927466) (lf 135252212498582) (lf 135252212498582)) (lf 16577880275) (lf 8321728528) (lf 1099008059235991647)))) (node (node (node (node (lf 1204363) (lf 7231862342004387381256) (lf 1204363) (lf 1204363)) (node (lf 1459221259480481796) (lf 972892980178993202) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16577880247) (lf 7516667920)) (node (node (lf 11476885643) (lf 8560027917512914272268) (lf 11476885643) (lf 11476885643)) (node (lf 7852498965) (lf 1062970472834891868) (lf 7852498965) (lf 7852498965)) (lf 3211529) (lf 136347495268380)) (node (node (lf 119307280507029) (lf 1062930883168108564) (lf 119307280507029) (lf 119307280507029)) (lf 876647) (lf 3359055) (lf 136347495825452)) (node (node (lf 57728185999399) (lf 8117513238520078680100) (lf 57728185999399) (lf 57728185999399)) (lf 8255283307) (lf 4496654364) (lf 1098968476817285156))) (node (node (node (lf 13221568645) (lf 8707628889501600137224) (lf 13221568645) (lf 13221568645)) (node (lf 1908933) (lf 1062957271447273528) (lf 1908933) (lf 1908933)) (lf 136905708437720) (lf 83565836730392)) (node (node (lf 1224988445433233416) (lf 118756651499532) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 8191327264458147414166) (lf 3375389) (lf 8322285596)) (node (node (lf 10478164982626875817996) (lf 9002956945263654748180) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 8929278100447367282850) (lf 3473761) (lf 136347764326478)) (node (node (lf 1400975) (lf 9002812839971183280166) (lf 1400975) (lf 1400975)) (lf 9224444023324234301610) (lf 13087146028) (lf 990899676537126980))) (node (node (node (lf 13355786375) (lf 7748515291257270468616) (lf 13355786375) (lf 13355786375)) (node (lf 1810635) (lf 1062977062656868408) (lf 1810635) (lf 1810635)) (lf 14020102025499227553884) (lf 83568118562840)) (node (node (lf 1220629) (lf 1044953870201847820) (lf 1220629) (lf 1220629)) (lf 138003542139035) (lf 3211559) (lf 7516667944)) (node (node (lf 122056126677134) (lf 8707610890496253411364) (lf 122056126677134) (lf 122056126677134)) (lf 16443613413) (lf 3457393) (lf 990866691188293640)) (node (node (lf 2007189) (lf 882798990016839722) (lf 2007189) (lf 2007189)) (lf 13577380161132323242088) (lf 83565836697616) (lf 122610043732050))) (node (node (node (lf 10268778631) (lf 6051198665889813790732) (lf 10268778631) (lf 10268778631)) (node (lf 7718232147) (lf 1062968272469459012) (lf 7718232147) (lf 7718232147)) (lf 8658067553) (lf 83571206127640)) (node (node (lf 10268893319) (lf 972868788909555732) (lf 10268893319) (lf 10268893319)) (lf 68725987057693) (lf 3350935) (lf 1116992771199516716)) (node (node (lf 10773348923201055662114) (lf 1044925280483213348) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 16577781959) (lf 3539325) (lf 882786897200971796)) (node (node (lf 66524279021593) (lf 1062968270724628522) (lf 66524279021593) (lf 66524279021593)) (lf 16309182643) (lf 5234819088) (lf 630578718380752904)))) (node (node (node (node (lf 872488965) (lf 8117306057544056471560) (lf 872488965) (lf 872488965)) (node (lf 12027736550504854511682) (lf 1044953872751984690) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 2039929) (lf 6443089936)) (node (node (lf 1155085) (lf 8560036924712169029644) (lf 1155085) (lf 1155085)) (node (lf 12618104422856248672326) (lf 1099008065946943596) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3195149) (lf 100063074762780)) (node (node (lf 118757524684936) (lf 972885281584218132) (lf 118757524684936) (lf 118757524684936)) (lf 1892581) (lf 3391829) (lf 100063880413238)) (node (node (lf 57727112224777) (lf 1044953871812460580) (lf 57727112224777) (lf 57727112224777)) (lf 8255266891) (lf 10939531292) (lf 1098976173398679602))) (node (node (node (lf 11074183301) (lf 8117369107938839773192) (lf 11074183301) (lf 11074183301)) (node (lf 1908953) (lf 118760812396600) (lf 1908953) (lf 1908953)) (lf 8389615731) (lf 83570400133144)) (node (node (lf 1204243) (lf 1098955282677432332) (lf 1204243) (lf 1204243)) (lf 16711885015) (lf 3490077) (lf 100059182366760)) (node (node (lf 270359) (lf 1098997066267262996) (lf 270359) (lf 270359)) (lf 7047258181) (lf 3162467) (lf 119855089713242)) (node (node (lf 130853293572238) (lf 1044926379994841126) (lf 130853293572238) (lf 130853293572238)) (lf 68727060930661) (lf 13087244332) (lf 1098986069003329604))) (node (node (node (lf 13355901063) (lf 8707745983091911983112) (lf 13355901063) (lf 13355901063)) (node (lf 15906463885) (lf 7748524331441874059332) (lf 15906463885) (lf 15906463885)) (lf 1056863) (lf 1116976278525018136)) (node (node (lf 10182728842672787832836) (lf 9003001976861882023948) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 8191345281055680184474) (lf 3244331) (lf 8322138152)) (node (node (lf 2214797329) (lf 7305676355290286866468) (lf 2214797329) (lf 2214797329)) (lf 16443547813) (lf 3252619) (lf 666609717040283660)) (node (node (lf 31339772796967) (lf 1062942977796014122) (lf 31339772796967) (lf 31339772796967)) (lf 1657395039200706664) (lf 83571205406736) (lf 122610312216668))) (node (node (node (lf 1006739467) (lf 7748299120674179547148) (lf 1006739467) (lf 1006739467)) (node (lf 981902380672499858) (lf 9003002007648207601732) (lf 981902380672499858) (lf 981902380672499858)) (lf 3162371) (lf 5234819100)) (node (node (lf 12282159239) (lf 972870987932844052) (lf 12282159239) (lf 12282159239)) (lf 778331) (lf 3227973) (lf 136347495383084)) (node (node (lf 125355399856260) (lf 7748515306650433257508) (lf 125355399856260) (lf 125355399856260)) (lf 66528037642343) (lf 13086457872) (lf 122610043224084)) (node (node (lf 11585104751532957843482) (lf 8707908131370195288106) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 8389599349) (lf 8321826832) (lf 8707493781512778776584))))))
set_option maxRecDepth 524288 in
private def p15992 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2bce02a818c95e30c14183827c86eb0de41ba8470838705ac0e14aed8426032c14048ed95da23b414388f095db0a5414789968a93084c140449986ce01341c780730a920ed6297849881370ed404d81aa95d70cfc1c74ae984520912573c8b702122202572c46b08712b8e23a84548a0314bc2804adf829e047a257c4f7095d010e021817e90c7218c437828d10b52b761908323089915ae1bd856a861f0bf423e830e95b70d1c1cd816901062b540d28ab109952b6604481a495af2b5c1a5834715092b5e4c38343131101be012821700de2b460be84fc959b009410b4acb841e016c1144ac985fa0c3c0998ab78a6612e62b784b8954f03ec08f47a788fa0bf41e7827107ba2adc28b456b82de2a9a29cc53b0a71143e1aa84e3807605fa26ac03915c5125e07c811e891f0c7427183c682f70d040bd448186d6013c112431b80e2094e266817d8ad6125a01bc339006e292c1aa835312e628c40b2802f063605f401b8a4b06aa25cc1a78a4d1596094a18dc03714961344247850106a628c41aa820512e600bc56c40c989021354520405787320f1a01bc219006e212c02b8973033e0594287833902f600dc4258a310a1e0c6c51f8209067213442478501042d015e01b884b0a1e0c6c51f820915b60ce41b0835b1462293410b84fb0902135429f87a7148226ec02b8acd14760d9c56480c8959b0c9418f806104512b260b481b513b1015e527832506460f8c02b8ae69483059c1b4819900960612503c06104891e9e0e5803710960d84518850f063628fc104833906b6293410b84fb090214fc56d8a4f064e0c7c5038ad302d60f94064836706d228ec55389ba8a1f00940118ae914610c6e18d8255146114160b2817a89bb14842bd84b086372b6c527829905260a344888a491482032c282407d833e05e201bc037047228c201bcadb149e00dc1498a48806f2b6c5278037002e01f42828a3e86332acc27d407d806e2b6c52784dd07c6290418d831900fa005c19c832506462b2427d84810a1e093c16482828a0b0c94191828d15a113765668a4d06b228c4102835b12e6059401b807d002e004c56d8a4f06720c9418f87a7159213ec240850f0a7e137445b8091011e28fc4ec83a3063a093c1b482c913760d9c51d8229064e0c94191831f031a0a0c56244dd86722b6c527803706b228c45648501091e13441ad897302ca141456b8a3f15be13ec24084dd06b625cc0b2807d035a0e8c0d24ad782ca026c4ec81ad02f92b3601b8adb149e0ce4566897306c228c41028ac909f6120429f8ad7147e026c4ec816907360c741b3823314752b261028217005222dc0468ac895af0e64566897306c228c410283390a7e08cc51d8367063a05ac5784acd87722b6c1be817504720d8a271c54b0ad214fa064c20907320c7202bc3e307ca290406a8a06806f00dc4888adb149e2b5c518829704c2292201bc05713b22b3456e897315ae28c401b816506720d645268ae515d6132c24084d506d20614027822d1475015e56e897302ca2b6c5278057064e0c9456b8a31006e00740648a0707ca02fc19c8359149a2bac265848109c6070c0ee80cb148214fc105831f07360c741b4818d1375094e1938321035e094a575cad515d52b9656e897300ae1e9c0c989bb03762b9256ac165004e2b5256bcadb149e2b5c0198aec95af015c56d8a4f064e0c9456b801c95db0a644884ae182ca05f256ec057064e0c9401a801d06c228c456d8a4f15af0a64488828d0196290202bc05715ae0d84518802d03a6244256bc05712e6009c57688b68a0b0d6c1ac8973005e28c2129c1ab13b1015e282805513762b845188add12e6015c51d8367040e0d6c526816715b6293c192832115e60e6451f825303a62b5a579c339042e13ec240853f063a0f94578c1cb140d2bbe27f854d8abe1532576c00b01512bae05488b695bb01544dd816706722b72570c16706720d8456e89728a0b015c51d8047002a14145188ae115d30d844b94505899612042828367040e2b6c52783250646089414e828d15cf0a045204ae180ae28ec1b380551376132c24084d5008e059c0c9818495af2b5c4884adb95b60d7c4b9835d146200bc0b2833915c205f2567cacf09b92b96193832500662b8e062801c95c30d7c4b9835d146200bc0b28357149a0ce40d78adf93b206d44dd8add832605ea56dc4d1091e14041af897306ba28c4017820515b30ce410b4ad7852e0a4452482d114812b560d9817c95a7106c08081ec95a329041688282959f15a427d4acd836a26ea565c1af0366276404788b69593081414c8911002e00343d382170052009445b884b01160394563c11502ad2b1620d810105712b0e2168470958303bc2048111085612d625a853b0acd2afe04780a8957b10c42384abb83aa2462063c1d50396242a062c0c7018a055a26dc0f90235124e24984da95731364285c52f0a152ade2bd8550956b15a42874ab3890214122a2c5050ad21512558c56909b9151e07d815689df124c27744e786ce088a242c4850a8d122e24584e68a0f12142834aaf86aa05fa289c51309c12ab623a83dc89af15ac26b4513891e144a0bfc16d02fd13962b484d489bf13942af84de955702f4254c53701ff156425440fd81fe03f400e4aa981ee03d400e4aa780c20632552c293050e291a0bcc16502f1) (q (ReplayFast.packedGroup 6 0x140410b41658046059259fc39b099113ae59f84ea96870d045a1816484a7094c0bc4b9b86ce087a5ccc0890746093a5cbc3ed08092e5606a83f703912e4e04180a697230d9c02681e0971f0d9c5754b8d8402110c29f43f5967205e21f8c3f507e12e2e221845696b30df45ac824496cf058c0578b6706212e2603982530a092e1e08684b30a6a0c422b7c4770add2e16091844303f912260b184889707058c18841c581de102415140fd81fa00740e281ec97030f3c1ed44d5811e05c426a4b7f88c60f5a5bec1f501da102c0c3470f8716295a348c6910e1e0bac34c469185d20bdc3484adb87162b6a5bdc2e90c852de62048428819f034c067815696ef2c5407c81cd02392dd617a8636967711ec0b08b3a969f2d3c10b45518a7e15425b9c0af02b614f629e8b71895202e2262c4c501712dbe0b18b37966e02ea5b6c0310151059e025816696d70ecc0d54b6982ba14f225fc4bf02692d9e1378b658a3214da5b1c10105752d8607d82ba96bf0bcc5ab456f95f615bc22a457988ee15e25aec251025e0b8a28ec47502b60f0c051855c8987130c28e4b5b81f2046c5acc0630175129625280ba89e7111c09b44bf897e13ca2bbc123088615dc09b4b57878611725aac44708a92d4e05284a30a052d4624684e0969f0e3c5a6c48509f92d2e028807a969315bc57d413381ba04ca5a3c52d0a65122e0af806d0175122605780b881d71484298831081d303ac07481c3091612225a2c15703c606fa262c0ff098915462a883da87e30fc42384b43871e2d0624284cc967f14e4188454b82b6152c29e41ff8246110c0ff4547860e151a24fc485093d2cf658e83da96770c4458f81109673134c2814b3789520c4259ac153023512b625680b896670bdc596c15d01460c3c5968537028e03fc05c4557881a03cc152454b8886048c17b847702ba14c429984f1097215040ff813708ae155c041839b078a152c55881a496570f3c595457788ae111e2238576915322a40d989f6966304dc2bec57d017115e62bc8afa965f03bc0884b2d82ba2cb2123c24704dd117623a8b2f061d0f7e06e813487b30f7c22e83d8965f14cc29b85410a86115c23183da848f091c1364b2d861e2adc09b4b2b815e09ba594c123026d2c9e09b8ab715f52c960a4810a963b2b341884af984ea0b3a56dc3cf07b92b6657d8acd8a72156a252c51709492b261b88af2955702ec25683dc8afb03fc25e457b82a6047a2bcc4570adf15042994053895202ea028c05100a6055a2b6c34f072911a6555830e829b0534234455d81720f6c256c4ad0ab915a601880a90acb004c03d455f869e2a4a2acc0af017514f623b82f715f513d627a853c8aaf11541a184568a9f00e4054453b82de2c72297c16f15f1146e0ae8ac880df081403742cd85fe0b32186c47b061904ae17f812a89f306cc56d44e7840a2b32112c3a315b105ee10384e682cb05940bd40c783a6031a0d3c169034d06960b481a4843f081c10f41e1840e08920c3c20303c1059e0b38186830b059c0c2418382ce060a126c209049905de0b28176842f081410b4221840e0882111c207044509be181826e898713e426144f589f213d2256c4f90959053629d814c897f14ec25f44f78a76146a255c53b0955002627b800889a713dc26944a389ee128a24dc4f709351236297848c8a8715642ab45198ab21462292c5650a4915062b7856c8a5b15bc296451f8ade147a29fc57b0a7d12462bd84908a5715ec29545218af6148228bc57b0a2d13c62bd84f089db153c27645118abe1442250c55f094113262b484c888ff15a423f44698afa11a229fc57908d10c762a0831c899314fc18e44c78a860c720a6c4c702991316262814c898713240a6449189860532004c491001112362468008891312240044487890e0022241c483001111fe23f800883fb08040fe41ff840207fa167c2ff059d0a7e180829e85470c0415142a186020a82152c301054909c6181827084970824125424f8412093a124c20904912bee17e830c86130bf4184430b85fa0c2a579c16f15e5084e1098afa861f058c1874ad5868e2b52240c20709010b7618282dc84fb084c13e418d82de06320d5c17103550a16109828484ff084c13f42bd860e0af215dc30705750ae618382b8839305cc0e44229841e08a2141c21305050ad618382b4856f0c1c15b42e1860a0b8216fc30505bd0b8e18282e29633083c58c4b2386b6138a578c21315e1026e0b8809a958b0c1c5624b21821a2c7e29a84b38aca12ca58ec56b031a0dc41224b139626273a294c53b0a5113a62b284e896370de41b88434940f01545034b1980c20dec11440b3816602c400e4b17882a2c5607c81ec926324c4148828d123d24c6498829914d50a0610982809627271414c88f6962305b401a8af3063e05fa587c16d06e22abc005818c961b048c09a4a6d852229b2585c299052229ba584c47b05ea1306581815d0a7a04d4223c4f9098104ae095844704ea0b3a476c8ed12fe23ac145898286230bf41884b0785fa11ec1868425160b14d42b1c5650ac52c0e17e815d05ea0c32549c37107290d861ad817e80870d840214a7f928629fc1478a9285030fdc06a8280859b049413a82cc960300e455f4aff829e046a57ec05500f52bee065828295f30dd45794af78066039457ac01500f5) (ReplayFast.packedGroup 6 0x6bc4464837935620dc47042d981320b6409849df869a00bc5ce48c38522230a46cca95051e251a454c8a911b10f6e23e8ad907b5274e1a0804d063520b64e98871032e20b24e9c1a1032a274a4bcc3551815255e4ef897912ae208a4efc9df12ae063c41649df90a206444e04957833606544ab48bd92f222f40d689de93ef057406e8b208feb27dc3fa48a99152258c0d8889293ef06c40d9881291b327dc46c81ad1341270e149828710c9255608481df0c8d252e0cd81911385243e4868919051a243a427cae116721f5a408c94b105620844088197102920ae427819d031e20aa427cc2d109d252e4a581a1032a066c4aa494b937e252c0cc8976937f067c0c889be98630d1419f89aa985f0d041a3834d150130b60c988269013202414c828f148d202651c8291145d201e616880710120a344074c2d985a0a641478864985b218414888569857212c4b98191137527fe4dd8a4b0332212a3fac7f5035e1fca41bc1ad13fd1ffe3ff8837104522a60d788a8985323bc08489728637008c18d8504984f2aa408f407589ce009403a4c2586922f8a60ec3f71839308e015880698430d1456b457d82ba15f25d3c1f5174d24ce499828d124104e61a68138967b11f459e493981ba24e2099c1590265307e0d6899c88af083c1068244826b110c091813508ad13d65b484f503fd2de61ff82f30add113e077844f16f10f7e17c83de88a315042284c1d81aa0a0a129c25300e5306e1cc848e96832d040bb457d824615f25a4c2f716913066017802b123d032e06580e49393013402589c8982f02340458156982b00f40544b6185822d82609caa918260072601c01701c92c8617a8c0296132c840a280dd1611304e070811a974f03b42058ba698230e941e44c0f82de05cc0f54c0d843a08541224c0b86da0e52604cb85024612fa214c47307fe10a258fc2f501ba0c2c58f810a8b6b16cc2da8336838f071c58a4b2182c203745908b02970f03bc0758b7905222e1a5a6c3ff08a915f62be830a857b053c15e4447824612e45a64135888e04d25a4cb491715301e06e8112860f0c1c0534ba7974e10a2602c47b0621300e590830a88b32d2422c4c0181e60a8a5ffc71303ea1bca5fec16102be17e25fdc47b0dd515f655b857c97e307240ed44dd97e204f2241c47705e62bea088c4dd022105f60be848297f305745944b7d85c60b74096854889d711ec2754b4388120a92275c16109d513de23e8310821b03b408644eb89d62df225ac3671685113e25a811087eb113c29f424789ae14120f7c10103dd06160178504827f2ec42654139805e04e209ec36b030904ee29c84f706120c441728141048d04e61fa87d6822704e409e813a821f044c09f810e97ef01740c64ad1811a02a203acad100e92fd64918bc9128d2fce23d8161062119ae005866a97e31364285848097df008440b4bed83ea07dc35f4beb8d7e1b340fa864497d3108c54f4be7802e02a25f2c40b08552f8e012807117c32b442734b05960a0c421ebc54307ad2efe5df821697bf2f54249c49314812d3e19f8b4e968f0b9c5a34bdd8052085a5c7c33f171d2f3e1b68bce975f009c5d74bdb805614125ecc3570791015e1a28056859b0bbc166430d85fa0c323ebc34d0fad2f4e0d88bd280fb008c03e4bb983322ee25dac02f176908960b4822497af00d45574bd5867e139a5e9c08317a30e6c0d247db867e00bc3ed4b6388362d8a1b7c36d06de11c25e7c3a5069e0cda5e6c05b02ad2f261498299128124e617a8938978f0f0c23a83da974302bc1e78270973f023c0d544a1879e12825a3c12b168e0c2a5a6c15d026915f60ae8136838b02bc2be8b2881d711ec0b080eb03892cfe05f82848ac30d5c5e145218a42158257ec03115f92bae01a817e8fcf00845d047db833a14120b2c19f02c91f5e017821688d3058c23447b382d20cec59f42eb85d61aea3c5cb4d15d51d065cf821685d71d04175874480fb0d0403e477f806601ea3bdc3ab03551de65e0877884f711fc13d84c88ef31dec3d987830f161dfc14987788f671dec5e387b3046a09fc3f382890fad1ece5e3877b0f6609fc5e482930fb52f2e258811097932f1c3bd82870f65130e261826e8f8302bc5b747b384fe1f0414487b2978f1dec3f487df04fe1f6411a828d0f711dee0eb877a978b2ad427d821697870eac1e4477b95e21e0c3bd82870ef21dfe11a877e809f013c1b58222958303bc0b0847716422bea336c1f7158119ae00980a88c7718ec5e1866b05ee19b25e1c2eb05e219ca5e0c30505f52b360ae848715f5128623e830f090f2b341ee43078942121a13fc307060a09fa578c3ed15e109fe065827e96f700d41b0445988ee116231dc63b16f618f25dfcb4d071906160278184906f06b441b4bbd82060b1a126c085073209325ddc367009a088a5dcc36902cd2ede1b3838e976b009c01187f889af135c2664ae1869a00bc5704bb386621012249c4930a052ec62728184975f06cc0bc4bad86ce0e325d5c3ed0a912e765ce8504959f142c26344fd8342009428184fd0936121403981f515d5149e56782168a3314642934ba981de2de45d3c4b502192e96168827c971f00bc5c78504974701340394b89805604240cd8b88971f13342428b8e974301340848072973f140c2698ad4814b020c0524b9d89a2))) (q (q (ReplayFast.packedGroup 6 0xf0c2ae4a9580ee0072501c40d1801084623b821115c5239647281ad1405274e0188b4a937f100c20083368a8b2e440d085448a7b028c29e49bd836226ba498c47d07b904de25c813691a3017c5e6489b87260e4419b482b82c62de23ffcacf04450dce1b98c208feb2ae409e401180223102096c01102591cfe0088c328ba3004461345cf8022304a2e5c011179d03f600880fc89ab004426a45c980222aa200ec01100390cde00883368587104c62482c303ae10da2e3c0291129170644d8193117516b60ae85c082cf06540b343c58b5a20aa1bbc02f078902f61bb80bc8b8b0d0461b40b38022147405945c382c22e1a2e0c477169116fe0ac8b1e81d305ac07445b388f62c222d6c19b137d167e0cf89d28b0f06bc419458180522e4a28ec5810b8e161c05785b30b9e0f3c2e8851d0b3d16062c0816d02de16b412082430b5f26f454a45ad82da05bc2d6823f0b5e20a440e818f185516be0b7816d0b5e25cc2dec19512a116be0b7816d033630aa2d6c16d02de20422c0c5810b5e16b22ccc16300da16622cdc15f00da166a2d7c5a716be16ba2dbc9bb0326292a095c40d0255043e036810e803711d400d45b587a206fa2d8c47b17c916ae21784708b470a541478a428b430bbc17c82f50e7d16764b98a4d035e27622cdc47d0b3302bc59b45238fea1ffa199c025066504ae2cc8523025505f60be80728b3309d46004593918e234414688de8a8b15145db458d835a22da029c16300a5114622885328b17053c08e458992f627840d688be82a305442384585836622da0c2c34d0309160e20a81ea8aff09e45c145778212247a1b5c34b14f104fe1b5813e8aeb149c5e94553868a139a1e2c34d02f10cd61a281b1078a2bbc273433397c201ca196c46b086d0b2e1658b98864b24c453c893f051e2a3a184c163017108462ba85390611083e0b18b7115f5071623c80af079e0e2c5554011838a0044172859d0b4616841e7859908ea2f1c2a985410036166a106c16307b507160088211038a16fc1728335064a0ccc19685b50b5616c4057815b041a083c5b4853701fe02ec03685930b6e12841c58b59058a16f20e2c2110146056c17281c50b9202bc05c84a709722ca42e141c58422028c0ad82e50aee172c0e285c48aef028c0ad8475078615dc62785c0842316242c5857f02ba0b9423e8afb0a6615042c1858508fa0b942c6801b87862e2a008c01b002202a41084c5581462dca108c211064a0ccc1e44c5388f20e2c25f4c51879e2cf2108c20d042209b2627c0af079e1472151c0fb056d09e629b80ff091103c623f80f104f20a8a548ca91051e2502626ca8b14e60a3454c4155882a07b40f58155037a11c2625c6bd03ee190a624c0fb05860472522c915146a0a3c5224b27880610ea2bcc2f5164d0e9e17b815d0af10e961d283a708e124e6372864d12721a0a477c981132a0a3c4774c2f87da0a0a590c46f0871261e6178b21130e0cec4c24c05933e108c4d14be997d22a6a578c93d05322a7a15cc413057127a60168216921f0cfc1b48bbe9197232c0ea81d3127d232e4d181d711dd1e2e46289df1125044607781111685146618c87d68a0f00dc1ca8a4a898f058c602426f881203bc1e780af04de1464151448d8f162f5218eca5b119622fa0e8c1d115a5082e02683670416007c19d816901060e6c18e84c70a0e123413c8b908e830fbc14142d185a20a0a28fc0bf05050ace01483450e8105061f881c8817b0acc11440b7816e050405e429b95f60a6c28f8532894b02bc2528ba08f4f02bc3d3456d97ba15b2465c1b113c1229620a8438901311f42438b828fd3202448747df868a0cfc1a48aa28fb30ca419083948f730cbc19383948f0722944f48987035a232a1e3c39b078d1de601f8aae84ff1f7c3dc827f0fd22bc43ec828f0ef109fe14c828d04fe1e0a5a9cb5309cd1f7e11a87de84ff09fc3ec4b7f869e0f2222cc47708b104fe09f81788adf0bdc0ae856e8a5b2dfc229412b85da04aa291c52d0a45311e0eb811c964f05745934b55839e2b4a096c12f025913ce279845487bf0be45aa83de988b0d44202412d825a0072621c03301953106224844b066d300e0068c02987f00ec054400386060bfc0014c3d85261f7261ac029178a30d261dc01501c9000e2848ab30a2213ec1258003042d30d618182ff186930e618182ff073209225cdc30306022e6a61bc19d17b530d6042824a824f013411040879562021c0d3812708fd13f61cc824e82cf0da402584fb09fa13940b34acd879e0bd4566466d882a11c225fc15f00da19b205ac14901690fce09184bf03fd0fbe1f983ef08e125fe144897e932f0a344cb43eb86e206321f4c3eb07d211c209bc15b014604da619c411081e0cda5a1c0ef16852e0e23e8b82986311e45c185350a6e158c2a1842508ca0f72616c413057530861bb847094df29ec1458a6e97670d5c5d983c891b323645414bdd863e0ca41e44baf874e0f22566c47d15990bc639e874505e21aca5cec34517b92c861a68c3095d30ee46104ad9868e2eba0e3c417038d07be20d81ee84f7082c13d44c38606130a074c0ed01d1115e22b8ae8952b292c4b98193137526f64de819d032e25424dec99f031e272a4adc1b312b526ae0cb819d12a523864de8a51032625d2452c8a5036606c44ae48a5914a) (ReplayFast.packedGroup 6 0x11fe5738ab9103a26044d08205004a0d14638896302d2139c27d8ab5046209a412d898b133a264c02682cb01122e644ca847f0592147a638c981068a20740da85bd12a208c44c584d9827a136428084e695cf1f645cf859c93eb235c0d889f495b7065c0ca8866927b06840ca89ca91ff2b9c49e8109036223fa565ca9b034221a2440c8c515962202419c8690ff606c441949b1936227340d8889c917b31cc45e819d15b531564b98a3118e6277a61dc9df14ee06bc4f14577963e277c2bb8858958b2b144514c138c96175431a865118aa1922005c00b187507260ed81c917cf003c5f34417882e07aa550c66b07d526f6627832d0cd60dd21f8c3f1182525a60e58aa0913322644de896898c70d442168c4098c3245451a829914b1309e6138244982f245c47d81b110f52b0e1d783b315850cc62b681d516fe0cc4557800f00860c9421b84130a912a860aa8b0e94db29b455040e580160392609c66d019a0722607cbdd08ad2fde0f9866281fb075c21d40e59806039400a80fd03192fd65e1809c9793196c036860895b7066c433405b80b606fa566c67b159a1b0a2c3c19b0b0d16f663885bc958b31842914aa18ad62fdc61642b5958a15ac15a82b706f22fda2dec5bd10391b4e36983c30da91ac62d082f30d612a7646b8c63153529d61988c0e94db0afc5b149338d26048c37d4741857e30b2391c32915e616d2068cbed03e21bda066c0cd01a116fe0f88722882b1d04499829714d9054607785be819f054406743b197ea29d456d43ad875a0ec21bac66d06e90e9620a83a494eb2fd45e48295154103f620a80fc8e3b19c40f8871c927729d449d829915392ae61958ab8951f0a1c5474c0f86460f22539ca73109e26725a9c67b0d921b3c2d686c095eb1a0c37686e50b5a1b5a36cc6850dce1bbc27a86d895b72a0c14b8a7a826b056406e82f9026926be0078af48a2708942898b9892bf004c2a7412f88f226ba05ec12f12bd017e02f80bc87bf05641ef4a7f804a2d4a19ac39b0669021e0b480868b8711ec2e14a7188f22b6a07ecc0f01f91596006856493f323fc14c89f894db0a2c60b8a7081a303440ab474194fe304c5368932819f033c3a0445188ee114457d4c778c8a1b3436484eb0d7d31d617b871a803b038c070801c98e725cc525819f109531c60cd818f105131be140832498db04bc2264a51909a29440cf8974818b03140724c6b85ea0bcc3434c6987d2101260fc2f708b116364ec858d12e523564f98c1f11a926e64dc8971032628d24a6c197033a25322e0c5c11115275e4eb88b3035a25c2358c2e70d6122b60d781b311592ba618f832b0809174657485d08b93172400e80c50239319e51b88b30362275a632c3b308e13006434819b1341256e5f0895b1801318e0d9899e98c306840cd883712cf225c0d8896698bf276452681b1116d256e0d98b1e917b267c0d0881c914722f445181b112b5228e44581af11451616526858512e507b60e581ec98bb057c2f44c5b9806153a2f9c1f703ea17ca52fc29114bd025e04b81aa90b7042414c829710b53166084886f052a218262bc34f18812ba601c8120885711e421549af88f611cc3a246af86920d3457489ae85d7038c2e742e985d60bdc17486ae989f11bc21b4c4986ae31061d283c8986f0fbc2a448db91ae108c46d437586ea0632619c15d02b617e2613c56b16aa2c62610c295053226a260bc2951265304e499829914fd2b2e14c88da8a8b108c2a2437386e62b2a4f6c1ab065227b2600c93d10d12f8657387fa8fd324cc40381090fd12f3e46684231191234e147829911a52f361f78bc1819e152243fc87d110e0a3443f4abb95762efe5df8295052e28e25dfca330532295255dcabb121a2ec6149891288331af417986b4882f106420b833697270044171c12d05c50ec61d88470970f26fc0ed4b7995e229da4f6c3310839263e4b88975052a23a24b2c15316e2046a4a9c11702ad24f6084893c929f106c0808b0901f910d62358434914f0b1420e42a1804a012c1504495929a254c143894e854301c45f1849506262ec214fc33f177d026629a85310a4a14ac14f82a108c20514167409581320254563488f911e229c46781ad13d9229e0d781b3114d054616d815084a304b4128809c92bf094416f488f911e263c0d8895e912b259444a81b1134d2dde07c815696e3038407180b295c70be45714b59816606fa02ec05d00b2055a010c04d034204240108072926724cc5ac8937052624725acc2870512249a499c93312852d3604b81569697105421a456f888615ba5a4c415058a2dda5a2c34f175d2cde20982bf08710aee119824105752c7e614881c91a302bc0b180ff0a862d64498427f84fe23424e9c27f13a50dce13f83728b5709fc2d543a584fe0e923a0c27f0e812af613f8abc828309fc0a04b0984fe305a1f7c27f07dd0fa613f83e88cdb09fc3364ac784fe2b1a1b7c27f06dd0fc613f83f089ab09fc26a40cf84fe033a577c27f1689014613f805086eb09fc1ba452f84fe14ba561c27f1585031613f80c488e309fc238415784fe055a571c473169913ce091844309e50c164b581df12a109fe1828bc104fd2b3e0cf89de95730c8c1ca4aab836604e20b3c16717a90c1618285a115560b9c17686b695570c142d086b105e61ab2554c0af079e)) (q (ReplayFast.packedGroup 6 0x1b2c364807f0be22e0c298851701920914021805901021b0403280590d921b2c2f88b830c8a2fb4298851701922d8c362807f048a05840c4818b0b4e086412a821b04c22e4c5a386c680cb0164322808117da1b2c2f886c9170614c428b80c916c61b1403f86c90d9617c45c185350a4a2d0c07584090a62145c06482450a6e150c360847d05fa01941bf83850a2e16a42d2826309ae1b0c1e9827716562e3460d4065933e219c4e583d9068e008c032813e8103016436586c900fe17c45c185310a2e02040218245019308745d086c28103016436486cb0be22e0c29a85630c8a212c032807f14960e141bf897302ee132c5598081045628ec2e181e0810301fc62a403f80fe22f4021824500b200fc06480810bae07dc30640c98cba07dc38b403f80fe09fc45e8043048a0dec503853b006e28c40bf803f1222115c0e881e881030874040838b03ee196c3d386568103197c382806d02be129203fc07f0102318c627832d08e2104c064804306c21de40078267186e1052040c56d00ff0324287877900b20df4021808101ca2f84118851d020e01fc3648acd0d9501fe03f81f1020a05443498bc901ba202a083c391082630b45368154820b07245b186f481cb196c32e865708fa0f3c07283dc810308c402c813b17c2016404086cd0d921b2c2f886c302de2fca040c18100ff212c3d18a4d14622444036834514fe0414083860b0c0a01fc0408085079e130a09dc6450cb6197c32e865708fa0f3c53880e58276156a064c37d00b205b411b80e500b20df406481c902a22f2440e884f10b105460b084f70a6e150c49883cf0c0a1c040a8868c83931c44305870b0d2a054603681508193196c5ba80c8830306040fb87130e2e18342cd87048303196c32e85d70cae058c27b816f879e234429b416d8d9219140b086cb09ee14dc2a18931079e1b0a072c0e5072205b41188a6c82db104c28e8391046230b40aac15301a103961be805901ca06041b8850704622d8c02f8c76819f033c0ab40e586fa016402d81ef0d9a1b2432286bf08f605845f68b0517c9034621b89bf158616d2064c65b0cba195c25085d680bf034432f81f30ca5016602c826300b2010c02f80e5087622f40648585115206d40e781d70b06256c323864d0ca20f0c4e681df14410326072805900860322072c23700b1016e2de8c2a80b305b402c805f0876309c5938bc317ba2c8421c8413048a016c22b405982da017c0b78b7f00b20e94587405982da05bc02f8c6306e20cb402c81cd02aa039429d4059989e0cb40ed837500b20fc20b7c05f02da07246318c4f065a0d3c1be83b9178610dc209816f0ef20cc20b7c58d0b7a2bd43c581f901ae07ac0df8373139205bc1ec80a30ab61a0429c8b8283f331bc0ed41c98a1e318c627832d0cda29d462d81c882df05bc4ef836b063505be4c08c25119505b602f816d036a05bc21d81f903aa22a20fcc05f054205be0b681b500be05bc45481d5065a25a20b7c16d036a0ac41b8816f00be26f4200842d137e073c1d681bd076e2a842258ad305f609f40fc8a97151a0a1c53b41f980be075c55081dd0a1e107c15a81f91272304c27683c1163e147c2678bda856b06d42c3850f103a0dc40b7805f085a26fc0eb81bd08e230a4225863b05f62672158cc5f0a1e16720b6c05f02da10ec15881d504fe026a158c05f02da0a8659384e3019105b602f841f02da0a843bc81d50396160c5bc82b505620b6c4e2891f12aa283216dc34509ce140c27781fb03f2042447b81df12110ad6589819505632164405829910d50a860b682a102da143c0c1c5bd030607ae40e89df10b1060e0c1898114ee27141a381af0096278c5c4808f0a9e247a0c1c5bd13be26844a8804b068a00942de84e709f6140c272849b00e62c7c0c181cd060905b6518816d0b0a1de448881d503d30a64527416d8a1e30ac4ef897280bf05b4131805e82db05b40de81bb036a017c23f8a070a76303c15a841b15a611c46208aef05b62b720b6c47f00be05b43f4827f07722bd40f581e90c9e028c5fe868118a219fa0f5c7fb11ae23140b3889c83d317ec2ea85f90bee2ff4628416d84d6017e23f816d056215dc02f81b51066317c0e988ff1825017e02187e9105207540e9805f0362220202fc0430fd2091441481cb0db2193c0fa86d303d6017c0f44829953621a453b81671399193e327864b0baa18d432484c7014609e23f4c84b149628c45ef89ba856309fc0da883318be06844fa8aca84ff20a44ff416d88fe15dc0b68043048a138c18f803b03aa09a40e98ad104fe30fc6098b0908ae0ac43f4416d808609142718037105215ac01b8829140e091401d816d129e2c62414cadb127a20a22bbc577115206d40d1858508fe22f40dc84d711261b6446d835d18d1236e60281b311b5224e45481b5013515de23f80c98192099445e8c1318b615da28fcb1f13be247a26bca9b10d227344d0816509ae2902064c84b12e6292c2ce8165036a132c06489ba88ff15b43ec847f0a1e2abc00683550a3e2a4c3bc81ab106626c447f81951825147e0d58c5e88ff08dc2b6847f115206d428f82a18b7a026e454809b0542277c53b81b311890a8640e898111262544150826d01460b94341868116ae1a1a28fc973146230ac4ef447f95ce11fc28f8c3b0b0e300228fc7d9173d) (ReplayFast.packedGroup 6 0x2bf45688ac68677018401981da815301844b7802701510c9e030896f006213e445840a980c225bc1a08bd309c2140410b8239141d024601c806112de01f42658ab101522c0404889d5044a2852171c23f14450b7e0da82de8547020c0da89d484e308dc5074229845e00fa030c0610086283a030c2a31082282c03081a11452031e11f803e80c309c45158345054621042738503093601845098a0b0fce031a030c2a31082282c03089b7045608c4507816714510186030856b06f62b4c11442df97a62752151c241144509c60638043141e0a541338a26843b0e4453e42038556055a0fec8e113560d7207dc03f03fa08cc1ab8323064e0d6c133825901f626bc57b8b6317e103ee07d803f046601dc03c82bb054611ac1718213023907f60fe826706b20d5c191803f046601dc03c81a315da080c13e41fd84ce0d5c1ac803f064626bc0fe420386b60d5c193812d05be076c5ca8b63050107f62a481a28383049457c40698d261a5434c80690d2e178c33d838b014f0ffc61840698bc6058c27b853109e214dc07f80690d121a643458443014e18dc101847d05fa0b0c347840d0a7e0f3c3464069814e18dc2f1816300d22c5c0e0866d087a1a2c0fe81cd028e2d6a053c67b0bc601b434686930d3211dc3e040698d26029c34a821d0d2e11bc03482c5087101a60348636843b178c1be83cb10121a4a034c693043a01a434b421d8d26029e34a85e3170614dc34680ff014e1222078c47d163a29c2053c16306761564057847b0796131c5b385310a2e09c410e804d014e106431b40a7898e14d42928085003e11bc2cb859516c21a3c20480a701e2127219dc0ff0a6e131a034c695083e178c0b0847d07962e0c59e85310a6e145c07f854307ba0cec216868d0f822d9c5d0848900d202145db849f014d10b629b80ff00da1564346441980da19ea209c41308fa2fea209c6e508f21b9a158cb6b0561101e519884f12e910062b085b517b10fd643c8885035e21da1f9cbff0cb50fc6013817884a7008c12942ab85562f021f5c085010627ba1e0c29914bd07462308426835307440cd81a8875b06740cd885c874b021427e438f871e0bd4179869887271abc56b4391930606bc4f2438f8e2a0be434943859466168c4894181830229421bfc2930f050d0e3ef837f15060d0c540437f86760cf45424373831e271a1b8c29911c50db62358c4886bb0d74470436b906e259c456883686bb26940c789d086a70f4c1fa40ed82b203b2198c1af115d0cb605186bc840f08141038a5c86370a2c517409d95be15ec04e416f98d605bc374430582a62dc408e42df84ce096416f4181830221b40ce881e85db0d045a0838e85d711d455440658162019216dc15b16610b6610387fe857b216c62c41c98d62072215ac28d1465043e0fb810e820f041c31a42b1837211c2152caa514710a8637386d103ea192a068c16101a10a6e03c8a9483a3074443140cf85560aa4067413d94c204f44e2427f881603cc15285210b61091623183da8437106417a82f90e8d0866012802d100507e633c82f70c8104be097847708fa1d220f5c16318a107a6066814083bf0af416f41a983be06a40f441a3834631320f4c97f1311077e4d48997130507464e18857051221820d1c1d10526068a0e8ca8f14f1072635b82ed0d59034e06982d883530a4c143899a83470a2453541838fe6068444b4181833606844d2417791b22c2c49a828d124505c643f88d3118623320b7c2f90d0105b60b1853c82ab075455d409381262d320a8c965037d045e08b813f9612153a02fc05f17d504ae35f86cf0d821b1c09586c4827717e42f085ff0b5a17d2027c7f5009d04e65df890d1762246208fcc65173d041e34281f50cf90416036847b0f8103b60ad85d881a3058c0ae85d2810328d4421819f12e101fe42889c10332295a02dca31027225ca01fc51d007e047c07b8aa700b601fc2bd812115be0bac0408c0f06b209745fa408184d6016e01f807f0102016c01f812101ae034436486cb0cf617c45c1853309721b3c0ae82f7161a1b02068c0d1007e04840e988a901a200fc09081d3092e047c07b859d04ca14ec0c140d1807e016c09080d10d9219ec0ae81a301ae1b3c17b83f30d81034601f80d100fe016c09081d303ae03b437386850dd617f459986ee81db161446d8be881a32c040904081810210ea04dc35d172d01fe03f809b007e15ec28e8497023e03dc1f581bf08de0db4068407f807e047c07b809b037206d40b8857b02420e4c0eb807e813703b401f83cb013615b4090877906fa016c08288a90d921b342f886cb098e11e4243410581da302c1a9803f023e03dc1b6846d092e0fac2b687b902421de41be805b0ba209a45ae850703061b243488a7281db026c01f8497023e03dc1f5857b037d026e11b803f0242047c07b857b09aa125c1f5856d0ef20df402d809b0d921b342f886cb01cb30c41ff86ce80b301643fb40c992c222440d889988103075c090405b807e048424b811f01ee016c45e827f008614ea02dc77907d6016a03fc4370e7e0bac032c1a9037d016645d819f111500fe02c807f007e019436486450d9611f421d81610d9e120c29a852505e60fec45286bf0cf610e459b80ed01ba101c362829b181a0a92032c03f00fe10ec0ea88bc807f016401f86cd00b2)))) (q (q (q (ReplayFast.packedGroup 6 0xd1e1a380cb00720a4c61e82410ead0d3e120874c86971e140e98794869308fc3b740cb8632050c01c826904ae1dc43b287671872145426982990ebe0c6401c828d0ed21dac06581d30ec1032e18c80390ec6032c0c8874a868f1d3c12087b4867b08bc3da4319828600e41808319067a08d411f822f04821ebc1a187bb068e1d3a19ec1430fc60c6419e8349046e1f821a4c7bb0683090c01f433d86321ed411582390f8a1d545cd850d09a6010c3c881b300f90c660a1802906960c6419e87e30f8a0d04159433d869600e41a481430602090419e87cb0eb615143d5433d869230d401482b309f62acc5cd87c304ae0a4c3e34319869600a40a1833d047e09043e487eb0eb20acc18c8126867b00e41a48c3506790d2e01c8349186a08bc01c833d987a095c3e741438072098c19e8349077209641338143186a0a4c3e8433d8f6a00e4180823f045e09043dd87af0e9e0cf41a3c5450f410d0618c8b9a82970a4c14c87808287119c18181430296117c17e861f0aba1cba01cc3410f2e00e43f7826b04c609643b987bf0faa0d3461a434180721fbc591877306060bf4381824d8c3e028c3524039807208bc3f240398f9a09343ae82390f7e09343ae80390f2e074c004834109f62acc5cd834a868300b4159424d86060c0402682210a12144412683410ee509361818301009a088455984fb0a12144400f824d0faa0acc12a87be85670d1410b403985660d4c3df80390f9a1464093403980721dcc1a987bf05662aac0cf82310fd900e601c84cb156a0d0661c834e824f0c0c180812680730acc0118347007205e40cd87ac80730d1c0d783410f3600e40da80090f32023c3d643538566008c1a383550ee608dc01e87ed033e0d4c265834102f10d4e11b87ed06060d4a1aac355046e1fb21aac1b305660c0c03e84cb06a72acc5dd822b0f990d2e12187ec85671d741a5877304720acc3df434b869608e43df434b86960d3e12d87d486970c0c17f839904922ad427d87d6868306bc55f879a8677279c0d88a80864f0d442198394862f0f546048b0d07ca12dc264836506a50bc611c812085b727b41584125824a0b6a177c3b30b550bb61e183da84bf0fd40d881b311cd065e0cb85c080e326e412f8070832f065c0c7819d113d065e44b819711110ba611c82e3846a00fa0e4c5a103910b7e53e89df134d056617b815d16d22adc5944113852a044a086c15902190b2e04985c885570d142938224853f018c01f41138526002205ac15b022612ec25e84b301fe02d4085414d829a114a13dcc0512e5094606080de84470dbc21c4209854e2eaa103c12f15f507461aa8394828b203443a829910bd04ce0a28533097204ca0e3c1f70e1d07060ea8b4a826b11d409a4167878631420afc6cf0d821b242b78068829b116c0e840198656071c0c640138032004a076c2ef0381034e0ae80ec81130824103406587a20192009c01304a1021e069826c80e30dcc4c24057835e2782004c009127d012e0258025068a2f540cc836909f6243c5f18333091a13941ea815f174e2ee2004c241101e0aac493827b12920d1411f822f09ce251c49684fb06ce013455981e1044600240d08918801309ec4a482ab124e0d1427384ff0a9a140c24d84fb004a08143c48787053e1234038833307aa0f4c20480af02be03bc5d4816711f20024044839900ae021c0da8904810f1ecc043843f0299022613d89490556249c1028787098606d4482839b010d002613d89490556249c1a28205077a06d448281b10f66221c1f08009011109be137856c84f709ec01f82cb047e251a165c259125e099c4a182ab124e09ec407833f17aa13ec2498ab511f206d448281bd07460b2c00483ef126d0ad655e803e84f7090449f408984b624ba004c919040a018c0128bd502ce00fc27d850311f22acc55a81b5120a05a45cc8089059208bc4968367009a078413d8009053a2cfc49b42ab846a24fa152c3ed05550a8e17482f085130a241528a5485130a2415a8a4285132a941448a2e84e309c432886d503ea1bba138c2710b7e19e2138c1f703e61992137c43118ad097e4a689b8849f2b945908374834b2b542658ab5073202140c9c24f05920bea0c8c34b0046066c2824091976e2eb45dd8b9104de2e8a047c18f17b5018604889b700c225bc047819103260694420408f80c225bc04784d10a02097c3eb8a0e84bf08d4511408f84be28a4030896f011e0ddc138408f84be28a4030896f011e22c456c8a2b069e06b45e189d4811f097c514806112de08dc507834d06ee09ac51581af13aa023c2a78bdb1215097e030896f04be0a8c0c28a0e854701844b78265116206cc1318a2a84bf01844b7837700fa283c11c8840819700cc08c80ca834b090c51440a980c6031a048c09105c628a2048ca0b00c225bc0548841068206d44ea825f035e0e6c03e84cb15620b7c0d288b1000a02445c4890a84bf06d44ea806112de28ac12f81ad04d622c208bc11718b5097e51581b513aa01844b780a91082067c50583410f3e1e7403e84cb099a2ac42428225142a097c45882a305d902a618b81b513aa06ec0308327015222c41ae81da862f06d44ea806112de282c0ce833b068206ec3cf879d03b60d7445882a3035a0fc426584cd15621214176c1a5062e0e841ce838d05da11e4210855086bb) (ReplayFast.packedGroup 6 0xbfe039883a84bf1a0c37282f50bf6056c185853309721b5c12f86ec826f0bdc09b42fd881e0fe2176c1230af10b7657b803e85970b2c162834085970b1401f8b4900ee0b2c5908305037d0b2e564824e8567147416581be836722640d9833082930c140e9858b0a8e0522155c241153d0a962198ae9064d0a7e16082808307060c0ce819b0ff90666388871900d20664305429383ea04320ccc54b0df9061e0d08199030d0a1e1ad8c4085070a0c211887102122512141c009021221d2132c22502aa0a543c140b580da02d212fc2f70a96028c594424d8b962af20a7c14f027e2bfa125c46b05b9089644a8225035e06cc455420b87ce082a111c2990fe10886208822280270034009402f865e0882011c02f0045087e0e9821e819f033c5e6424982a60a920fcc1f90ce108c6118894112460a1c49a423194de0a54548416d8dce08c4375413782da2da40a381370a6508c63778685018a1b32099c2f513ee04cc185405180a201ea062c15d05ee0f0c1768463074d010602080c48457148c451810902a9089646e81ad13f5088618f83290316105a10cc95d0a2625f20a5c14b176a205c00f888c812b025400e40278432231c0138982843300bc2e34205886631120eec219044a07740eb858883bb086417489d7040a077411081ad0526276a110c219044a0ba44eb81dd12ea075c110422585d2000410c81dd040a275c11281ad052a276a112c21903ba263a110c2930b1108660ea82e903ba074c09c41dd84ce0772102c1dd04ce077417488b3040a22fc14988b8840b0d5c13382e911720db44598c11006e16ac5cb82871169077645181dd03aa0c720eec20503ba319a102c8a30532074c60b41dd8086228a02dc423096900de14f884b047208145268a31006e0a7c425805b15d625cc01781b513b216740ee825b055628fa0eec205006e0a7c425805b15d606d44ec8a4d146225cc1a6802f0aea22da02dc21912e60a7c42582430b6e0884526823914622aac45b81dd00b5088614f884b04720816133820484330a7c425803715d508165188a49052a0a4c00081d7149d07762ce8b0104d2000414a8a48834f10d42258449113506461c285a3063505a60178218805700b40158bee82ab097c1fa88f3035a240a054c12f06210296057807c809719cc39d8c530e8d000e5f38abf16b10006000819112190006000891704ce02a2000c0a9000209a443d4001818e2454014809f068a0ee410a820501520b943ba804b17aa000c27d850309fe002455884e5094615340aa81b511f6305c0b4839b01060cd40d38581014a0f1c0ad80008097012c40240c78486031a0aaca4111e902a6025819102aa23a440280a9122a067c0ee41558322055210fc1d5001102a6054880483d72b242af8b45037a19b20f2c2c1114d012e120891080070fec486800311f606d447a85610096245a001c1d511d2018c0018917007e00965d9842f1891000e01282b31672000a0eec8e913be24320c8c2351221053602e8bca829700a4012802f0fe50466221882a81eb11d407a8563029a109c2b9846507ad03d623a85550ae214b2061cbd7007d02c6341867f0bc207ac34040978756098c00c826714ea025c0db85610ef60034101841512a6031200cc3ab01f60f2200bc01700aa03e408e8ac915e603d41958b1117e2093c574401780aa005c0dd814a802f015401981190a3a005c0dd85c8802f00cc00b81150232073462381d300aa006428e80b1158e04b414181c91612024c04a81bd032211ac29781dd0185070e4fe88df035a26a2061ca991516287454489f311aa0f8c06181c309be08920c8c0b1162a11c43918c6c829700cc28e8ac7025a0bea07cc0f9023905265e083248047008c611414388f601b40fb8b3b02922dba00ac1e506f2063400a8140824f12a45c1400180020c5a065c001171901f600084c480bb0004248403980ba0632002c43506e9000600082310009000600087c5047e0016000807d0f8a001411a87ae800b000403e87c9000a00e4567878e80fb00e403e822f0f2101f60028063007201f411788bc80fb277c0a54005800a1d54000822f0ea10016000824104661f12001c1af00f90006001824d0002050c3f0877d1736074c286879109a61f6c3d24003849a050c065829504d21f72000c22b0322032c12d814300021f3c284851106060bfc001831504910006065825b06060bfc18081270442087c00280010626085c27d8ab50496090c3a9424d845606463da8143819609ac115814304821d3c09385090a22032c12d83530f7900e60ea80388287050c0658191067e2e6c271824c832306442848ab30a2213ec3eb8265047e0d2a132c30305fe27a418a8249047e032c12d87d2828700e419c835106be050c126cab309f61f5c273834e8457099406541438482050a0c8c241047e050a065c19101960c0c17e824c83230c0c17e8702829708ac19e41439736049c3ac40cb8072032c0eb875e81971dac065876d046a0a543b240cb8196050c3b240cb805a1dac1a4833f04ce095c3b88767178a30e201cc319019600e40a1c2350ed5032e13280398632050c01c80cb068e052c3b287bd0f6e0a5c3bb81d30f1a0d5426581910f410d5655a825b06a730e43d8414b868e032c01c8293029630f40e9879306a6132c5598127045e1f1a1a9c1910f51)) (q (ReplayFast.packedGroup 6 0x28614c8842813b1fdc4218029068a085c27d8ab117a606d4418409783660dfc1124083879a083202ec2f7061e14cc2a084b90a6213c423b820117162e140918b29088613d4050845507ca03a402e80ad0105024e48e89251236241c10588fc80e7028c23e820e802b11bc00a405b855621d2013c10300e500960ae81328043067402d401985de0bc2007c00f04de0062007c26b0042025c0ee82670032003c15f82c1048200940e981cd15a6024c0c080268127003c00c8021057e00940e68ad3058209ac04b81dd0436024c04e863d0ba618fc5af8642813b0ee403981f50d361a7c628869c81270bd417c867303ea1c7a012c0190042003c01282bf045e09ac04b81dd04c6096413380930392086c04e82a9050e044c1d884230165027612581de81270064007824104ce0ee4049809d0202106c0f681810161027600c800f004a098c133809c81270064007802504c6099c049809d882a0aa414381908127008404b826b04ce006400780250836040415f81ed038608bc12082c103ba098c1d88423062a0b5415e86708043006400783b9057e0b040cc8069071e009402f826304ce024c09c83b1004204d42118c51024d024e034805f0332003c1dc81d3039a101c569830280bf05740ad8608804f041c12f82a104e2031402f4019801e0064080815301f62f0c1e48723007d0066049811d027e003c01382270126006408e809d003902ce4668989035a27aa04ec25904660272049c2dd001e009c04982b9176600fc1168324812700fc0078027055e0aea013ca75001e1d0415b8b63176600fc5bd802718860642013c11d01c2038c14d8213027e02cc0498012801f009c0ea802714ea069c0e9804306c2003c1338285082903de59a811b09b603dc0c681be824f0ee406884590e0e1aac3118b2d0e6902fe0938308804f29d40d38027004a072417d824104fa098c135823f03020c6a022c0e30089009e01381a704fa099c13181a2804f069c13e80c706ae101417d81c9007e08cc5ee88a5007e2bcc20f81fd04c609ac01381a913be125405f89a48353260c53d84b514c5069e13381a906b6069c07d41a994ea2ebc18b83c8834f025c0128a7504ce09645be81a7058e11b4135824104ba05440dd8bc103520c6e1dc8b53027602c40b780a30b25097653a825d06b22ebc5be431983321a8c0518616862f0ea45be41358e2a1bec09a865a862b034c1dc812f15f614cc25c8315062e066422e871a862f028c5968bf90e510c563178633018a1832189c37111910c2e5798adf0071014e0298b8286070fcc62886570e0a07d4378420f8a36051c10742d5925624840c08941171e23c2043c13105aa021a0b4c25f035e0f0c2ff86db02c61b8c5a386e0805718b42f7863302ba17fc31880f10c45008e0b4802300550a6e28e829a812b147404a41a78a3a069a180c51d170d007628e801c85ff14742e442f18a3a26fa008c51d002104b628e812c85a714742e742b38a3a0cda152c1c905f6089208fcb9f075e047a144cc750e250a0639b81f70cd109460638810832702141cc84fb156a064a0d9c8990366239203dc03312be01ec08a813e8197032c298424d848200da122c901110606c44a24237806605b403d8b21049e045416581b7056508262218ae2840b0b141788237058a03f2101c24508a107ae5ce84e70fed0786211816c835f1b241e186e8835306a414441958182020e0418b5117a5060e5958b65061d0246048859e80b3060c02c4191972a076a0c2c67300da18b20b9c9df051e03220b2c191000105361e7814c805700ac475414d88f20f72088c84f1029037e091820103ee01b4239815b081203bc59784bf0222113c0a684b107060e241fe80ad015e13c406582d9073a07fa06bc45b08c60f7205fc369169d023e187853701fe058c2ac81a1094101ce06980d118b9015e0dd8b77007100b60da88a880431bfc38d85ad0e25001e01684af09a6094406f8299051e02fc02b8061000e008450b8bab00e6023c0ea896a811f00dc56987db1592287a039c4af053200b4128805700c2008426989b303aa25ac1a6808f006d00861208007895e00b4128805701be001c147849b0042285c41d823f05fe286c0d08a048043126c269802d095e094414780df000e02fc02b829900c207540398021054a204406b4021895e00b406f80bf0532094402b806109a60fb424d8295051e001c0108c2f05a60754039820501ae05940de85aa82cb01cc5d582c10c8218f431f86390ba6058c0784073907a25ac0c2819b006d00860168a1d107e28641f68bab04122844039816512da28245698195004226d45878a2482cb05941028a2481af06140f04057839e134c0e58057048207aa02bc4d3039607ac016828f0532126c02b8ae101ad015e26981cb03d600b414782990936015c06bc8251842266c1fb8281183a0a9c16a8991174625ec0ca89590376080a02bc4d3039607ac1478299052a061402b88650336291a02bc299030a05cc06b821507ee30740d7813910a60b4c4a5816514b209340da805714b506be0c2834d0fb6023c0cd887310de20bc169824d10ea06bc0da8838849b09342af41eb807e0a644d18037042a035c570834d05321f6c047893b139e07ac0da8af1035e27e20f0c02d00e6208440d833f1756082414e881906ce078455984fb13d1) (ReplayFast.packedGroup 6 0xafc069801101b6028c00a86710c96059406d80fb0ccd007605784ac80230b0406982bf0022007c00e80dd05ea0c3429a84b30526009403985f30b65009612f810f0c2100760b6801d010e049c012401f800a07ba00ec16d08fa037417a8b030a6a12cc0398051021a184a008c2c1057e090406e801d006e003c002800100f6300c0e981d7114606dc0d582b100821f64156834304a20044088401d85820afc00281ef026a1c74150401585ea005200cc04f119d00560b28b2d01b500460d7825e8017003c0028956800f003c002882d00fd00160088075001e06d40058019006a010c0ea81cb002a06f40dd81dd003a0d0c003802d1696001458d80cf0ad6011c07b880702ee05c404481a1003e00e401d8093091a0a341b38928807706840848499078100e600f81cb043e0184084816b0182041c1f5817c805b003c0b68039005a068401d88008073003c01c81a10076088c3fc403b801e049c07183c30289001e00384230073091414c811a800f00d410f802d0072001c5e780cf11a5001e1a181b10506016c54281a1000e2f5201cc9eb051e033c4f8402d8176238a00ec0c3003306d40078011016600fc11f803f046a00440da800f158a00fc00c800b005a055200cc019083e06d400780111146007404d81b30476108c1b5401d836a003c00580110456148c3c1822f111e08fc0268ac5130e0cca00cc1bb037a00640da800f0022033c4544019802206d4007800b02aa007400c802d82e61e0a00cc011036a003c00e80c706d6002c0aa88a3003207ec27684cf0b8a032414580e0803b003c0da8011018e0dac00581551146067456280c9051e00b411e87828033002c0da800f002208e41154015806a00fa005c1cd03ae074c0da800f0022002c0dd803d03120a945698013003a0b1c11f8b4a801700440e981b5001e075c0d988a3039a01d40de81bb007600f4067824105f6002c224832305fa0062005c075002200ec00781d303ae00f417d8241037a06d40058b1b00720b5c13082b5002900f601f8055002e1dfa01dc00f05d209b2005c01103a606d400781d70366228c120800b00332a4c56281e106d5002e17d81bd063e063401c800b05ae07942384011836a00f4008826b0096090401d808d037a06ec06783e904d2045c00c8056811b012c120822880af008c0638405083e08c4476811d096a05bc02b40198cd6012c008803b063e100c00c818d16aa0b1a02bc21d13be2632025c03d0022031c503807b007e093c0de8afd07d203e4185831f080900f611a803d15a200fc00b8190802b0edc1b182b2802300ec0da807b037a06ec0ed801508e203340a081e315de062c0258b09007e30540988011047e09ac1b1404b96da2bf40468b76807700ec56881d304d200d40dd81bd09c60c8c190831f164607542878043013e055c02b80390202079c61f8b4b08e2113405e8273015200dc04b80b90162061403680d1009619a2058c16d0ca21ba407586e0812f000404b825f0786294c14a8a36812f025c0368c6102ca0f0c1c581f914a5025e06d8027012e187c31080eb0c39025e05880df012e18a206fc0eb01e21892058c62f02ce18aa054c11f016202a406d802703ee18bc31581670c4102a605480df026e1cb4333873118a61cba06fc63903ee1aa2054c0df0256034413c80a8825718f40fb86b481bf034c09b82eb0b9a1ce40b2872501be1d0a058c25f02da0f0c141813b0162192c5b98648823f047c06980b90256097c36f857f0dd104ae0258280817318b406d863301d6189a025c0af017203fc29b80a900961d1208fcc4b0d0d01d603a8035008606f40dd825703aa074c01f80cf0829046e19d8312812f0f0c0e3407584b2096c0da807504aa095c132407584b206d412d825504ae075c04b401980f6090459a84db029e151c08d81b9023e006403a411b80f6090426d866b031a2cd4200823f023609240a8846d048219ac0c6881100f62cd40a78547046a05bc13482e105be05a4095419193a600fa03dc11700f600fa0bfc71b0d9e050c38a41658cee066431f80db026e19ba06dc5d30bb2175c2ed80c50bbd0366204842880bb017406c84c08143031c572405d861e14cc25c816300ba036c586406780ce02820a9c40b03e60e2c2154149872e1104222848e813309d404c4135883e0a840fb8bf6826711e43e0403583aa00d2043c72103e219d2028c5dd03e2184a01ac241006a05fc19182390292090401a800f04722bdc2b289af0ad201440438324824f1ae4051862e823b23b4118819d02c904464e08a3709b228f203ac3e90839001e281800700e9041e08380a30221001e05180068223190c1e1863e820f177c1e185da81f702bc2568a7081d302bc24540e38e360cb431940ab81562f42070c2610449030e11f80c2817728040d88aa28167090445440a1815a02ea01bc24d005300a44218235006d02760da83c4805300a40078850805300a40e982150166027405040b38052045c01f40a18fee20541288aaa805308540008029108600fc08b8001052a09a4426402981421fdc4218029068a0a641478295006e214c424884d07da085c27d8ab3156a02cc14e82a7108a12040da8826816709f45d282c9074a211a050c7f710860d1441880a110a607ac0d8850309a60754570881481431fdc41881b11086028400081d30221))) (q (q (ReplayFast.packedGroup 6 0x2c0cc81030006090440881b50022006c306838b03ee00c200dc103002f000c0cc847d00da050c3e08704802306640b0800f00d2005c30782f716d20afc29a85370c0e12cc2a180dd00222b0430281a10029005e0cc847d00da008400b80530f8200b405680ab09c2142c117817b0035002e36481990e2a11d400580430052196c162871307160b0438483ff081210942b38529008e1bcc0f98a0314b209cc0ec8a44808f00d40e984da805300d430486c900da00a40f881f70de60704389400b8e2a1b240cc80470cb60b14389838b048200c40f983ff0de6002c0eb84da808f066438a84750c121b240368241005220440f881f7037a1bcc3898b4b07f616ac4998069087a0f7a020c035047200ca000c001043100f6000827a806700044774031800225da016c0011025008e000899e80430004410401b8002206200bc0011045002e00089ac80132684000c00f002e00fc0ba82e9001201ec063800104a206f40dd80cf04d20472000c175000201ec0ed83fb002e00fc003815e8013002c0638017013a0022005c017007e001c36780690d822d4c364815909f213d2004c01702ea016400580090051006606583108003000400b82e28017005c0ce819b106a13e44384009802e05d402c819f14ae13e44ee4001839a073c0008017007d0006000826b0002002c00b8175001209a411f811303010026004800b82ea0e4c000809f002e097c001800702060a7c36485f1100e02fc02482528003000400b8041109d000600b8001007e002611f80188003003c00b801b047e05d400b8023005a0e4c0038179099a121426883b509962acc1178009000228dc51c88b3145a04e451a8291034a0242004c175002e008c018800b0012248c010891a801705d43f3800b14ca299c534829701aa0fdc21181a905a2069452e403190fa1f9c460402d802e00a4430885d004208bc42a401b8242000a00cc01702ea00b200bc239002e006c08a813f006601dc007809516e22b1c09682fb04d9005e11c801b003209044ef8243001e05d44c38233002e3064123813c8037000c00cc2390482003c00c8063006e006c0ce8175018e2a74427401b80c600dc0ce800f003205d40638071150223240da801a8033018c01b85690486063c0ce8241002e272a001c01900061a0200cc01905e6000c2f08019000601a45ab825e80331a1c001c0190bfe000c3674019803217e412f80c50be1006600c825f00061b242d285a9001a1b0200cc0db0c6a1914001c041006a028c002800f02b600f40018233048600c41e182eb032e00644504031808e1ba40518003048600d40028196800700f402380630146056c0188b6d15a2022c00187270e66080409180af00fa039c0ab4003814602dc255855b000a2f1c1e58002807b018c05180b7094e12e4023800502b61cbc057803d009600c45b6872516520b94001846d16b9012e01a8243032e097a023c0630146056c05b80ff0a6e011c17a8206808f00d400380a3000a107c06388a5008e01dc03c82cb01422c841108abf036e065c17f81e9046e01941804047818e018c0518035000a15a40cb825f02de11a2020c007007d00f605182a3024a1cf201dc1990cb6197c0788656807301b4592848a805f097c2f880e50d9100b61d68080805719840bf860e803b14dc07f80670a8614c429580ed059a026406b8445073e0e1c1c0801d05b100961c383bf07b1007e17b85ad161a13d45c2819502b1007613a82e7061e14dc07f80670a8614c4295847d0ab212240c18b8100d602140a480ed059e04a4183401b89f2279a00ac3cf1559004607780dd02150036091847505ee0172005c3c1150e0a3c5344007800e002c162812f001a004435d86310e56028c1764011800e002c162800d025e004401580a3017e051c2bc40118bde1af40b1868701e21aaa006c00d00222d7c17985e50bda110c1ff821080230f0c0ae8b330b5a307c1ff8618801b00345b485330a8204dc31782090c2d003635186b9023217aa005c00701a2003424182f308ee14cc25c85410022097c0b2800b0bd61a9c01287c080230f0c00d8c510c2a2ccc350400d802211f400686870bde190c2cc86aa80231aec318872b05ea028c2be400d88fa0bd45818b2d002a14cc30d80dd088d002e60380dd161a0c62003c01f0016004400387430c52097c16280a3001a059417c80dd0169001e00f800b0022090400e800d078608fc003401182b6034c162862a801b002c0068010804f0b1406d40118ce60b143a3400d803e004431680a30e761c9c39980ef0019007600f8c33005a1ba2006c20102460292005c01f003a002c12f8c330059002e00e8473003e00e40088241001618a417c83ff0146056c27987248017107c00283c30716002c013800703e62abc4bc81d10396003401782db02a2198a013c3c3004d00763a286e90716007c31680a302b61ccc00e814d0e6500e620f8011177900b62fc80a305d61b72013c3ff01e900960b2806d0bd5007e12086810d661adc1e180c7000d004615f82c10022007c01285e90d0204ac0368036804b0afc1608011003e009c012825f0d721a9c08285ea804b009433f86a90286179a012c4f70a62145c14e8005004a05b42f08ba109ba13ac0f7867c804b13dc29b80ff01e203a42f6401f82ca18f432080d10c6a03c431c40118582) (ReplayFast.packedGroup 4 0x66400780010086004400985f10c1e18341c580150206011c16086010c0e07cc13f803714ae28d402683bf00dd00560cc860d01a203c430240138332058c5c185350ac6004c02380190582005438d81530df100560cc8b830a6e150c00b8015014e1c1200bc199170614dc2a1802502c603fc033853509d2149423e838b070216e437b870d05e603cc5018557081a061c13b87c105b20eec041401382c6000c00b803a8023002c008860f058a01a45b4853309720bdc02f80db01ba2c34301401180160b14034805f002206645c1853109e211f400185910b1e198417b82bf0cb2007432b83cf16ce144c0ff8654802306645c1853701fe14d425980690206000c06e80388003002c0cc80110002004c2f8860f0c1a036c1c582c10c0e01a41c783ff0812017c58340138016000412080110332058c5c185350a6214cc29b856309e212e407f801b12ca00644088067036a0ba41c7818104d2007c17d8045002603c40a982d303121bc200fc71b0b7616e403482690296007c37f4019833211f4367816d058200bc36283ff05e60364210820307a60064360401b8076000a000c011004e0904008800b003620440da82c5033201a402f847d0cc20bdc0c082e905f609a412b8657059201641e78b670f82314400081930aa5006e16280028023)) (q (ReplayFast.packedGroup 3 0xfc182803500c600442d7841304be001c0078009035e0f0c2ff87c10dbd000e0008007007e090c0018007007e00d400285ae800300041a0823f0003000401f80350016003418280110026005c00a860c802f06641c58022802b00fc126806903320a240478704802700fc03181990be205b409986c2801b00fc001801300560054068800300c60664006865f038a195a006c1990006050c2dc85bb0dfe00340344013807e26bc21d8b3705ba2eac020400b800200fc01a86c900160c140088713007a09340f986f303ae03e2008cb21058608145e680fd0065002e364803f0cb609340f881f70de6229438940018016) (ReplayFast.packedGroup 0 0x8007007e000c1218005000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15992 : (runProg 6 (evenMask 217) (s15992,get4 s15992 0) p15992).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h42 h44 h84 h86 h88 h90 h94 h100 h102 h104 h106
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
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
  have u87 := (R (R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88) u120 120)
  have u96 := (R (R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88) u120 120)
  have u93 := (R u96 (R u94 (R u90 Z1527 90) 94) 96)
  have u78 := (R u96 (R u94 (R u90 Z1538 90) 94) 96)
  have u126 := (R u96 (R u94 (R u90 Z1539 90) 94) 96)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u32 := (R u96 Z1606 96)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u80 := (R u96 (R u94 (R u88 Z1646 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u23 := (R u87 Z1129 87)
  have good : Claims4 f s15992 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6730,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7487,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u90 Z2995 90),(R (R Z4786 u72 72) u86 86)⟩,⟨⟨(R u1 Z199 1),(R Z6896 u44 44),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z2133 u106 106),Z7766,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3318,(R (R (R Z5069 u78 78) u84 84) u112 112)⟩,⟨⟨(R u79 Z557 79),Z7079,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u63 (R u15 Z2420 15) 63),Z3639,(R (R Z5391 u86 86) u103 103)⟩,⟨⟨Z917,(R Z7252 u44 44),Z917,Z917⟩,Z2654,(R (R Z3982 u72 72) u84 84),Z6155⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6761,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1787 u36 36),(R Z7625 u44 44),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z3080,(R (R Z4881 u72 72) u103 103)⟩,⟨⟨Z249,Z6930,Z249,Z249⟩,⟨(R Z2211 u44 44),Z7850,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3375,(R (R (R Z5130 u78 78) u93 93) u103 103)⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z7133,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,(R u113 Z2526 113),Z3716,(R Z5650 u120 120)⟩,⟨⟨Z990,(R Z7285 u44 44),Z990,Z990⟩,(R u49 Z2718 49),(R (R Z4180 u78 78) u120 120),(R Z6455 u92 92)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6817,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R (R Z7673 u44 44) u92 92),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,(R u63 Z3127 63),(R Z4919 u78 78)⟩,⟨⟨(R u1 Z414 1),Z6992,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u100 Z2277 100),Z3458,(R (R (R Z5196 u84 84) u86 86) u93 93)⟩,⟨⟨(R u15 Z728 15),Z7167,(R u15 Z728 15),(R u15 Z728 15)⟩,(R u49 Z2545 49),Z3767,(R (R Z5867 u120 120) u126 126)⟩,⟨⟨Z1235,(R Z7341 u92 92),Z1235,Z1235⟩,Z2766,(R (R Z4484 u93 93) u103 103),Z6568⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6847,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z7736 u44 44),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,(R u63 Z3237 63),(R (R Z4951 u86 86) u126 126)⟩,⟨⟨(R u90 Z488 90),Z7034,(R u90 Z488 90),(R u90 Z488 90)⟩,Z2344,Z3524,(R (R Z5302 u84 84) u126 126)⟩,⟨⟨(R u15 Z765 15),Z7196,(R u15 Z765 15),(R u15 Z765 15)⟩,(R u113 Z2577 113),Z3858,Z6035⟩,⟨⟨Z1366,(R Z7433 u92 92),Z1366,Z1366⟩,Z2912,(R (R (R Z4751 u72 72) u78 78) u84 84),(R Z6679 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6742,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7574 u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u63 Z3024 63),(R (R (R Z4795 u72 72) u86 86) u112 112)⟩,⟨⟨(R u1 Z213 1),Z6901,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u42 Z2142 42),(R Z7808 u44 44),(R u42 Z2142 42),(R u42 Z2142 42)⟩,Z3323,(R (R Z5075 u78 78) u86 86)⟩,⟨⟨Z579,(R Z7102 u44 44),Z579,Z579⟩,(R (R Z2475 u40 40) u44 44),Z3645,(R (R Z5404 u86 86) u112 112)⟩,⟨⟨(R u87 Z960 87),Z7256,(R u87 Z960 87),(R u87 Z960 87)⟩,Z2662,(R (R Z4036 u72 72) u112 112),Z6167⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6774 u44 44),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1817 u103 103),Z7631,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z3094 u44 44),(R (R (R Z4898 u72 72) u112 112) u120 120)⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R Z6941 u44 44),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,Z2218,Z3395,(R (R Z5170 u78 78) u103 103)⟩,⟨⟨(R u15 Z631 15),Z7139,(R u15 Z631 15),(R u15 Z631 15)⟩,(R u113 Z2530 113),Z3722,(R (R Z5705 u93 93) u120 120)⟩,⟨⟨(R u87 Z1065 87),Z7289,(R u87 Z1065 87),(R u87 Z1065 87)⟩,(R u113 Z2732 113),(R (R Z4191 u84 84) u86 86),(R Z6479 u92 92)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6823 u92 92),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1892 u38 38),(R (R Z7678 u44 44) u92 92),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u127 Z3162 127),(R (R Z4929 u84 84) u103 103)⟩,⟨⟨(R u65 Z440 65),Z6998,(R u65 Z440 65),(R u65 Z440 65)⟩,Z2295,Z3467,(R (R (R Z5204 u84 84) u86 86) u112 112)⟩,⟨⟨(R u15 Z735 15),Z7172,(R u15 Z735 15),(R u15 Z735 15)⟩,(R u49 Z2549 49),Z3799,(R (R Z5872 u120 120) u126 126)⟩,⟨⟨(R Z1287 u93 93),(R Z7365 u44 44),(R Z1287 u93 93),(R Z1287 u93 93)⟩,(R (R (R Z2801 u86 86) u120 120) u126 126),(R (R Z4640 u103 103) u120 120),Z6591⟩⟩,⟨⟨⟨Z152,(R Z6876 u44 44),Z152,Z152⟩,⟨(R u104 (R u102 Z1965 102) 104),Z7740,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,(R u63 Z3247 63),(R (R Z5035 u103 103) u126 126)⟩,⟨⟨(R u15 Z513 15),(R Z7041 u92 92),(R u15 Z513 15),(R u15 Z513 15)⟩,Z2351,Z3575,(R (R (R Z5309 u84 84) u112 112) u126 126)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z7201,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u49 Z2598 49),Z3866,Z6079⟩,⟨⟨(R (R Z1388 u92 92) u95 95),Z7451,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,(R u113 Z2940 113),(R (R (R Z4764 u72 72) u78 78) u112 112),Z6700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6748,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7601,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z3049 127),(R (R Z4835 u72 72) u120 120)⟩,⟨⟨(R u65 Z227 65),Z6911,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u42 Z2146 42),Z7837,(R u42 Z2146 42),(R u42 Z2146 42)⟩,Z3327,(R (R Z5083 u78 78) u86 86)⟩,⟨⟨(R Z590 u44 44),(R (R Z7113 u44 44) u92 92),(R Z590 u44 44),(R Z590 u44 44)⟩,(R (R Z2479 u40 40) u44 44),Z3665,(R (R (R Z5412 u86 86) u112 112) u120 120)⟩,⟨⟨Z973,Z7264,Z973,Z973⟩,(R u100 Z2681 100),(R Z4059 u86 86),(R Z6215 u44 44)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6781 u92 92),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R Z7647 u44 44) u92 92),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,Z3105,(R (R (R Z4902 u72 72) u120 120) u126 126)⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z6970,(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,Z2230,Z3432,(R (R Z5186 u78 78) u126 126)⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R Z7158 u44 44),(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,(R u113 Z2534 113),Z3758,(R (R Z5833 u103 103) u112 112)⟩,⟨⟨Z1086,(R Z7302 u44 44),Z1086,Z1086⟩,(R u113 Z2743 113),(R (R Z4284 u86 86) u103 103),Z6539⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6827 u92 92),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u102 Z1906 102),(R Z7682 u92 92),(R u102 Z1906 102),(R u102 Z1906 102)⟩,Z3198,(R (R Z4936 u84 84) u126 126)⟩,⟨⟨(R u65 Z449 65),Z7023,(R u65 Z449 65),(R u65 Z449 65)⟩,Z2326,Z3495,(R (R Z5243 u84 84) u112 112)⟩,⟨⟨(R u79 Z750 79),(R Z7183 u44 44),(R u79 Z750 79),(R u79 Z750 79)⟩,(R u113 Z2569 113),Z3826,Z5995⟩,⟨⟨(R u90 Z1323 90),Z7392,(R u90 Z1323 90),(R u90 Z1323 90)⟩,(R u127 (R u87 Z2847 87) 127),(R (R Z4718 u112 112) u126 126),Z6615⟩⟩,⟨⟨⟨(R Z164 u36 36),Z6881,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z2002 u40 40),Z7758,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z5052 u112 112)⟩,⟨⟨(R u15 Z525 15),Z7049,(R u15 Z525 15),(R u15 Z525 15)⟩,Z2358,Z3589,(R (R Z5344 u86 86) u103 103)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z7228 u92 92),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u113 Z2624 113),Z3876,Z6095⟩,⟨⟨Z1402,Z7478,Z1402,Z1402⟩,(R u113 Z2953 113),(R (R (R Z4768 u72 72) u84 84) u86 86),Z6713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6755,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z7619,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,(R u127 Z3062 127),(R (R Z4847 u72 72) u93 93)⟩,⟨⟨(R u65 Z238 65),Z6916,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u42 Z2156 42),(R Z7845 u44 44),(R u42 Z2156 42),(R u42 Z2156 42)⟩,Z3357,(R (R (R Z5087 u78 78) u86 86) u126 126)⟩,⟨⟨Z606,(R Z7117 u92 92),Z606,Z606⟩,(R u49 Z2518 49),Z3684,(R (R (R Z5416 u86 86) u120 120) u126 126)⟩,⟨⟨Z980,Z7281,Z980,Z980⟩,(R u49 Z2706 49),(R (R Z4128 u78 78) u86 86),Z6291⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6792,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z7651 u92 92),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,(R (R Z3122 u92 92) u128 128),(R (R Z4913 u78 78) u103 103)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z6978 u92 92),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,Z2238,Z3452,(R (R Z5190 u78 78) u120 120)⟩,⟨⟨(R Z696 u30 30),(R Z7163 u44 44),(R Z696 u30 30),(R Z696 u30 30)⟩,Z2541,Z3762,(R (R Z5857 u112 112) u120 120)⟩,⟨⟨(R u88 (R u87 Z1159 87) 88),(R Z7333 u92 92),(R u88 (R u87 Z1159 87) 88),(R u88 (R u87 Z1159 87) 88)⟩,Z2753,(R Z4305 u86 86),Z6556⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6843 u44 44),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z7686 u92 92),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,(R Z3203 u30 30),(R Z4946 u86 86)⟩,⟨⟨Z460,(R Z7029 u44 44),Z460,Z460⟩,Z2339,Z3505,(R (R Z5256 u84 84) u93 93)⟩,⟨⟨(R u15 Z759 15),Z7187,(R u15 Z759 15),(R u15 Z759 15)⟩,(R u113 Z2573 113),Z3830,Z6019⟩,⟨⟨(R u90 Z1334 90),(R (R Z7429 u44 44) u92 92),(R u90 Z1334 90),(R u90 Z1334 90)⟩,(R (R Z2882 u24 24) u40 40),(R (R Z4747 u72 72) u112 112),Z6660⟩⟩,⟨⟨⟨(R u100 Z182 100),Z6886,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u42 Z2087 42),(R Z7762 u44 44),(R u42 Z2087 42),(R u42 Z2087 42)⟩,(R u63 Z3269 63),(R Z5056 u126 126)⟩,⟨⟨(R u79 Z544 79),Z7067,(R u79 Z544 79),(R u79 Z544 79)⟩,(R u42 Z2367 42),Z3620,(R (R Z5351 u86 86) u126 126)⟩,⟨⟨Z887,(R Z7236 u92 92),Z887,Z887⟩,(R u113 Z2635 113),Z3880,Z6132⟩,⟨⟨(R (R Z1416 u26 26) u32 32),(R Z7482 u44 44),(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,Z2961,(R (R (R Z4780 u72 72) u84 84) u112 112),Z6721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6731,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7488,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u90 Z3006 90),(R (R (R Z4787 u72 72) u86 86) u93 93)⟩,⟨⟨(R u1 Z200 1),Z6898,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z2134 u106 106),Z7767,(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3319,(R (R (R Z5070 u78 78) u84 84) u120 120)⟩,⟨⟨Z565,Z7080,Z565,Z565⟩,(R u63 (R u15 Z2421 15) 63),Z3641,(R (R (R Z5393 u86 86) u103 103) u112 112)⟩,⟨⟨(R Z938 u23 23),Z7253,(R Z938 u23 23),(R Z938 u23 23)⟩,Z2656,(R (R Z3988 u72 72) u86 86),Z6156⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6762,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1788 u36 36),(R Z7626 u44 44),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z3086,(R (R (R Z4882 u72 72) u103 103) u126 126)⟩,⟨⟨Z261,(R Z6934 u92 92),Z261,Z261⟩,⟨(R Z2212 u44 44),Z7852,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3380,(R (R (R Z5135 u78 78) u93 93) u120 120)⟩,⟨⟨(R u15 Z621 15),Z7134,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u113 Z2527 113),Z3718,(R Z5652 u126 126)⟩,⟨⟨Z1023,(R Z7286 u44 44),Z1023,Z1023⟩,(R u49 Z2719 49),(R (R Z4188 u78 78) u126 126),(R (R Z6473 u44 44) u92 92)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6819 u92 92),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z7674 u92 92),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,(R u63 Z3128 63),(R (R Z4920 u78 78) u126 126)⟩,⟨⟨(R u1 Z426 1),Z6995,(R u1 Z426 1),(R u1 Z426 1)⟩,Z2278,Z3460,(R (R (R Z5200 u84 84) u86 86) u103 103)⟩,⟨⟨(R u15 Z730 15),Z7169,(R u15 Z730 15),(R u15 Z730 15)⟩,(R u49 Z2546 49),Z3773,(R (R Z5869 u112 112) u120 120)⟩,⟨⟨(R Z1259 u26 26),(R Z7342 u92 92),(R Z1259 u26 26),(R Z1259 u26 26)⟩,Z2768,(R (R Z4504 u93 93) u120 120),Z6571⟩⟩,⟨⟨⟨Z141,Z6870,Z141,Z141⟩,⟨(R u104 (R u102 Z1962 102) 104),Z7737,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,(R u63 Z3238 63),(R Z4987 u112 112)⟩,⟨⟨(R u90 Z499 90),Z7035,(R u90 Z499 90),(R u90 Z499 90)⟩,Z2345,Z3553,(R (R Z5306 u84 84) u126 126)⟩,⟨⟨(R u15 Z767 15),(R Z7197 u44 44),(R u15 Z767 15),(R u15 Z767 15)⟩,Z2593,Z3860,(R Z6055 u92 92)⟩,⟨⟨Z1381,(R Z7448 u44 44),Z1381,Z1381⟩,(R u49 Z2920 49),(R (R (R Z4752 u72 72) u78 78) u86 86),(R Z6683 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6743 u44 44),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7577 u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u63 Z3025 63),(R (R (R Z4796 u72 72) u86 86) u120 120)⟩,⟨⟨(R u65 Z221 65),(R Z6905 u92 92),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u42 Z2143 42),(R Z7833 u44 44),(R u42 Z2143 42),(R u42 Z2143 42)⟩,Z3324,(R (R (R Z5076 u78 78) u86 86) u93 93)⟩,⟨⟨(R Z587 u44 44),Z7106,(R Z587 u44 44),(R Z587 u44 44)⟩,(R (R Z2476 u40 40) u44 44),Z3649,(R (R Z5405 u86 86) u120 120)⟩,⟨⟨(R u87 Z961 87),(R Z7260 u44 44),(R u87 Z961 87),(R u87 Z961 87)⟩,Z2665,(R (R Z4040 u72 72) u120 120),Z6168⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6776,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z7632,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,(R Z3096 u44 44),(R (R Z4899 u72 72) u112 112)⟩,⟨⟨(R u15 Z302 15),Z6942,(R u15 Z302 15),(R u15 Z302 15)⟩,Z2219,Z3397,(R (R (R Z5171 u78 78) u103 103) u126 126)⟩,⟨⟨(R u15 Z634 15),Z7141,(R u15 Z634 15),(R u15 Z634 15)⟩,(R u113 Z2531 113),Z3733,(R (R (R Z5706 u93 93) u120 120) u126 126)⟩,⟨⟨(R (R Z1074 u86 86) u93 93),Z7290,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,(R u113 Z2733 113),(R (R Z4192 u84 84) u86 86),(R Z6487 u92 92)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6824 u44 44) u92 92),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1893 u38 38),(R (R Z7679 u44 44) u92 92),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u127 Z3164 127),(R (R Z4933 u84 84) u112 112)⟩,⟨⟨(R u65 Z441 65),Z6999,(R u65 Z441 65),(R u65 Z441 65)⟩,Z2300,Z3488,(R (R (R Z5205 u84 84) u86 86) u120 120)⟩,⟨⟨(R u15 Z739 15),(R Z7176 u92 92),(R u15 Z739 15),(R u15 Z739 15)⟩,(R u49 Z2550 49),Z3810,Z5955⟩,⟨⟨(R u94 (R u90 Z1319 90) 94),(R Z7389 u44 44),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,Z2806,(R (R Z4648 u103 103) u126 126),Z6595⟩⟩,⟨⟨⟨Z153,(R Z6877 u44 44),Z153,Z153⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z7754 u44 44),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,(R u127 Z3253 127),(R Z5047 u112 112)⟩,⟨⟨(R u15 Z517 15),Z7043,(R u15 Z517 15),(R u15 Z517 15)⟩,Z2352,Z3578,(R (R Z5310 u84 84) u120 120)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z7222 u44 44),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u49 Z2610 49),Z3868,(R Z6083 u44 44)⟩,⟨⟨(R (R Z1389 u92 92) u95 95),Z7452,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,(R u113 Z2943 113),(R (R (R Z4765 u72 72) u78 78) u120 120),Z6703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6749,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7604,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z3050 127),(R Z4836 u72 72)⟩,⟨⟨(R u65 Z232 65),(R Z6912 u44 44),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u42 Z2153 42),Z7839,(R u42 Z2153 42),(R u42 Z2153 42)⟩,Z3328,(R (R (R Z5084 u78 78) u86 86) u112 112)⟩,⟨⟨(R Z591 u44 44),(R Z7114 u92 92),(R Z591 u44 44),(R Z591 u44 44)⟩,(R u49 Z2509 49),Z3668,(R (R Z5413 u86 86) u112 112)⟩,⟨⟨Z974,(R Z7267 u44 44),Z974,Z974⟩,(R u100 Z2687 100),(R Z4060 u86 86),Z6219⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6788 u44 44),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z7648 u92 92),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,Z3111,(R (R Z4903 u72 72) u126 126)⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R Z6972 u92 92),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,Z2235,Z3434,(R (R (R Z5187 u78 78) u112 112) u120 120)⟩,⟨⟨Z693,Z7159,Z693,Z693⟩,(R u113 Z2535 113),Z3759,(R (R (R Z5834 u103 103) u112 112) u126 126)⟩,⟨⟨Z1095,(R Z7327 u44 44),Z1095,Z1095⟩,(R u113 Z2744 113),(R (R Z4298 u86 86) u112 112),Z6548⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6828 u92 92),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1923 u103 103),(R Z7683 u92 92),(R Z1923 u103 103),(R Z1923 u103 103)⟩,(R Z3199 u30 30),(R Z4939 u86 86)⟩,⟨⟨(R u65 Z450 65),Z7026,(R u65 Z450 65),(R u65 Z450 65)⟩,Z2327,Z3496,(R (R Z5244 u84 84) u120 120)⟩,⟨⟨(R u79 Z751 79),Z7184,(R u79 Z751 79),(R u79 Z751 79)⟩,(R u113 Z2570 113),Z3827,Z5999⟩,⟨⟨(R u94 (R u90 Z1331 90) 94),Z7395,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,Z2860,(R (R Z4733 u72 72) u78 78),Z6619⟩⟩,⟨⟨⟨(R Z165 u36 36),Z6882,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z2083,(R Z7759 u44 44),Z2083,Z2083⟩,(R u63 Z3265 63),(R (R Z5053 u112 112) u126 126)⟩,⟨⟨(R u15 Z531 15),Z7051,(R u15 Z531 15),(R u15 Z531 15)⟩,(R u42 Z2360 42),Z3595,(R (R Z5348 u86 86) u112 112)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z7233 u44 44) u92 92),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u113 Z2632 113),Z3877,Z6099⟩,⟨⟨Z1403,(R Z7479 u44 44),Z1403,Z1403⟩,(R u113 Z2955 113),(R (R Z4771 u72 72) u84 84),Z6714⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6758,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z7620,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,(R u127 Z3063 127),(R (R (R Z4848 u72 72) u93 93) u126 126)⟩,⟨⟨(R u65 Z239 65),(R Z6920 u92 92),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u42 Z2162 42) u44 44),(R Z7846 u44 44),(R (R u42 Z2162 42) u44 44),(R (R u42 Z2162 42) u44 44)⟩,Z3359,(R (R Z5119 u78 78) u103 103)⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z7128,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,(R u49 Z2521 49),Z3686,(R (R Z5417 u86 86) u126 126)⟩,⟨⟨Z984,Z7282,Z984,Z984⟩,(R u49 Z2707 49),(R (R Z4144 u78 78) u93 93),Z6347⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6812,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u100 Z1858 100),(R (R Z7655 u44 44) u92 92),(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R (R Z3123 u92 92) u128 128),(R Z4916 u78 78)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z6979 u92 92),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,Z2240,Z3454,(R (R (R Z5191 u78 78) u120 120) u126 126)⟩,⟨⟨(R Z697 u30 30),(R Z7164 u44 44),(R Z697 u30 30),(R Z697 u30 30)⟩,(R u49 Z2542 49),Z3763,(R (R Z5859 u112 112) u126 126)⟩,⟨⟨(R u88 (R u87 Z1161 87) 88),(R (R Z7338 u44 44) u92 92),(R u88 (R u87 Z1161 87) 88),(R u88 (R u87 Z1161 87) 88)⟩,Z2755,(R Z4307 u86 86),Z6559⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6844,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z7687 u92 92),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,(R u63 Z3232 63),(R (R Z4948 u86 86) u112 112)⟩,⟨⟨Z470,(R Z7030 u44 44),Z470,Z470⟩,Z2340,Z3506,(R (R (R Z5257 u84 84) u93 93) u126 126)⟩,⟨⟨(R u15 Z760 15),(R Z7190 u92 92),(R u15 Z760 15),(R u15 Z760 15)⟩,(R u113 Z2574 113),Z3831,Z6023⟩,⟨⟨(R (R u90 Z1338 90) u92 92),(R Z7430 u92 92),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,(R (R Z2883 u24 24) u40 40),(R (R Z4748 u72 72) u120 120),Z6672⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R Z6889 u92 92),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z2102,Z7763,Z2102,Z2102⟩,(R u63 Z3270 63),(R (R (R Z5057 u78 78) u84 84) u86 86)⟩,⟨⟨(R u79 Z545 79),(R Z7070 u92 92),(R u79 Z545 79),(R u79 Z545 79)⟩,(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126),Z3632,(R (R (R Z5359 u86 86) u93 93) u112 112)⟩,⟨⟨(R Z888 u26 26),(R Z7237 u92 92),(R Z888 u26 26),(R Z888 u26 26)⟩,(R u113 Z2636 113),Z3881,Z6148⟩,⟨⟨(R (R Z1420 u26 26) u32 32),Z7484,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,Z2965,(R (R (R Z4781 u72 72) u84 84) u120 120),(R Z6726 u44 44)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z6736 u92 92),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7572 u92 92),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z3012 u106 106) u126 126),(R (R (R Z4791 u72 72) u86 86) u103 103)⟩,⟨⟨(R u1 Z201 1),Z6899,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z2135,Z7768,Z2135,Z2135⟩,Z3320,(R (R Z5071 u78 78) u84 84)⟩,⟨⟨Z567,Z7081,Z567,Z567⟩,(R u127 (R u79 Z2443 79) 127),Z3642,(R (R Z5395 u86 86) u103 103)⟩,⟨⟨(R Z940 u23 23),Z7254,(R Z940 u23 23),(R Z940 u23 23)⟩,Z2658,(R (R Z4004 u72 72) u93 93),Z6159⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6763,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1789 u36 36),Z7627,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R Z3092 u44 44),(R (R Z4891 u72 72) u120 120)⟩,⟨⟨(R Z270 u38 38),Z6936,(R Z270 u38 38),(R Z270 u38 38)⟩,(R Z2214 u44 44),Z3392,(R (R (R Z5168 u78 78) u103 103) u112 112)⟩,⟨⟨(R u15 Z622 15),Z7135,(R u15 Z622 15),(R u15 Z622 15)⟩,(R u113 Z2528 113),Z3719,(R (R (R Z5702 u93 93) u112 112) u120 120)⟩,⟨⟨(R Z1046 u23 23),Z7287,(R Z1046 u23 23),(R Z1046 u23 23)⟩,(R u113 Z2727 113),(R (R Z4189 u84 84) u86 86),(R (R Z6475 u44 44) u92 92)⟩⟩,⟨⟨⟨Z87,(R Z6820 u92 92),Z87,Z87⟩,⟨(R u100 Z1868 100),(R Z7675 u92 92),(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R u63 Z3136 63),(R (R Z4921 u84 84) u86 86)⟩,⟨⟨(R u65 Z434 65),(R Z6996 u44 44),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u100 Z2288 100),Z3464,(R (R Z5202 u84 84) u86 86)⟩,⟨⟨(R u15 Z731 15),Z7170,(R u15 Z731 15),(R u15 Z731 15)⟩,(R u49 Z2547 49),Z3793,(R (R (R Z5870 u112 112) u120 120) u126 126)⟩,⟨⟨(R u90 Z1264 90),(R Z7357 u44 44),(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R Z2776 u38 38),(R (R Z4512 u93 93) u126 126),(R Z6583 u44 44)⟩⟩,⟨⟨⟨Z146,Z6873,Z146,Z146⟩,⟨(R u104 (R u102 Z1963 102) 104),Z7738,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,(R u63 Z3241 63),(R Z4990 u126 126)⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z7036,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,Z2348,Z3557,(R (R (R Z5307 u84 84) u112 112) u120 120)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z7198,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R u49 Z2596 49),Z3861,Z6063⟩,⟨⟨Z1382,Z7449,Z1382,Z1382⟩,(R u49 Z2921 49),(R (R (R Z4756 u72 72) u78 78) u93 93),(R Z6687 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6746,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7592 u44 44),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u63 Z3037 63),(R (R Z4797 u72 72) u86 86)⟩,⟨⟨(R u65 Z225 65),Z6907,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u42 Z2144 42),(R Z7835 u44 44),(R u42 Z2144 42),(R u42 Z2144 42)⟩,Z3325,(R (R (R Z5080 u78 78) u86 86) u103 103)⟩,⟨⟨(R Z588 u44 44),(R Z7108 u92 92),(R Z588 u44 44),(R Z588 u44 44)⟩,(R Z2477 u44 44),Z3651,(R Z5406 u86 86)⟩,⟨⟨(R Z967 u84 84),Z7261,(R Z967 u84 84),(R Z967 u84 84)⟩,(R Z2670 u36 36),(R (R Z4048 u72 72) u126 126),Z6195⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6777,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u100 Z1848 100),(R Z7643 u92 92),(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z3099,(R (R (R Z4900 u72 72) u112 112) u126 126)⟩,⟨⟨(R u15 Z305 15),Z6943,(R u15 Z305 15),(R u15 Z305 15)⟩,Z2223,Z3399,(R (R Z5183 u78 78) u112 112)⟩,⟨⟨(R u79 Z657 79),Z7144,(R u79 Z657 79),(R u79 Z657 79)⟩,(R u113 Z2532 113),Z3735,(R (R Z5824 u103 103) u112 112)⟩,⟨⟨Z1082,Z7291,Z1082,Z1082⟩,(R u113 Z2738 113),(R (R Z4242 u84 84) u120 120),(R Z6491 u92 92)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6825 u92 92),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1894 u38 38),(R (R Z7680 u44 44) u92 92),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R (R Z3175 u93 93) u126 126),(R (R Z4934 u84 84) u120 120)⟩,⟨⟨(R u65 Z446 65),Z7000,(R u65 Z446 65),(R u65 Z446 65)⟩,Z2317,Z3489,(R (R Z5206 u84 84) u86 86)⟩,⟨⟨(R u15 Z741 15),Z7178,(R u15 Z741 15),(R u15 Z741 15)⟩,(R u49 Z2551 49),Z3813,Z5963⟩,⟨⟨(R u94 (R u90 Z1320 90) 94),(R Z7390 u44 44),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,(R u63 Z2808 63),(R (R Z4709 u112 112) u120 120),Z6599⟩⟩,⟨⟨⟨Z158,Z6878,Z158,Z158⟩,⟨(R u102 Z1975 102),Z7755,(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u127 Z3254 127),(R Z5050 u126 126)⟩,⟨⟨(R u15 Z518 15),Z7047,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u42 Z2354 42),Z3585,(R (R (R Z5311 u84 84) u120 120) u126 126)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z7223,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,(R u113 Z2621 113),Z3874,Z6087⟩,⟨⟨(R (R Z1390 u92 92) u95 95),Z7459,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,(R u113 Z2946 113),(R (R Z4766 u72 72) u78 78),Z6707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6752 u92 92),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1712,Z7611,Z1712,Z1712⟩,(R u127 Z3051 127),(R (R (R Z4841 u72 72) u93 93) u103 103)⟩,⟨⟨(R u65 Z233 65),Z6913,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u42 Z2154 42),Z7841,(R u42 Z2154 42),(R u42 Z2154 42)⟩,Z3351,(R (R (R Z5085 u78 78) u86 86) u120 120)⟩,⟨⟨Z593,(R Z7115 u92 92),Z593,Z593⟩,(R u49 Z2510 49),Z3670,(R (R (R Z5414 u86 86) u112 112) u126 126)⟩,⟨⟨Z978,(R Z7278 u44 44),Z978,Z978⟩,(R (R Z2695 u84 84) u120 120),(R (R Z4125 u78 78) u86 86),Z6223⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6790,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z7649 u92 92),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,(R (R Z3119 u92 92) u128 128),(R (R Z4904 u78 78) u84 84)⟩,⟨⟨(R Z375 u40 40),(R Z6976 u92 92),(R Z375 u40 40),(R Z375 u40 40)⟩,Z2236,Z3437,(R (R Z5188 u78 78) u112 112)⟩,⟨⟨(R Z694 u30 30),Z7160,(R Z694 u30 30),(R Z694 u30 30)⟩,(R u113 Z2537 113),Z3760,(R (R (R Z5836 u103 103) u120 120) u126 126)⟩,⟨⟨(R u88 (R u87 Z1156 87) 88),Z7328,(R u88 (R u87 Z1156 87) 88),(R u88 (R u87 Z1156 87) 88)⟩,(R u113 Z2745 113),(R (R Z4300 u86 86) u112 112),(R Z6551 u44 44)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6839,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z7684 u92 92),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,(R Z3200 u30 30),(R (R Z4940 u86 86) u93 93)⟩,⟨⟨(R u65 Z452 65),(R Z7027 u44 44),(R u65 Z452 65),(R u65 Z452 65)⟩,Z2328,Z3498,(R (R Z5246 u84 84) u126 126)⟩,⟨⟨(R u79 Z753 79),Z7185,(R u79 Z753 79),(R u79 Z753 79)⟩,(R u113 Z2571 113),Z3828,(R Z6011 u44 44)⟩,⟨⟨(R u94 (R u90 Z1332 90) 94),Z7422,(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,Z2870,(R (R Z4734 u72 72) u84 84),Z6627⟩⟩,⟨⟨⟨(R Z167 u36 36),Z6883,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u42 Z2084 42),(R Z7760 u44 44),(R u42 Z2084 42),(R u42 Z2084 42)⟩,(R u63 Z3266 63),(R Z5054 u120 120)⟩,⟨⟨(R u79 Z539 79),(R Z7056 u92 92),(R u79 Z539 79),(R u79 Z539 79)⟩,(R u42 Z2361 42),Z3596,(R (R Z5349 u86 86) u120 120)⟩,⟨⟨Z864,(R Z7234 u92 92),Z864,Z864⟩,(R u113 Z2633 113),Z3878,(R Z6121 u92 92)⟩,⟨⟨Z1404,(R Z7480 u44 44),Z1404,Z1404⟩,(R u113 Z2956 113),(R (R (R Z4772 u72 72) u84 84) u93 93),Z6716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z6759 u44 44),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1765,(R Z7623 u44 44),Z1765,Z1765⟩,Z3068,(R (R Z4877 u72 72) u103 103)⟩,⟨⟨Z244,(R Z6927 u44 44),Z244,Z244⟩,⟨Z2189,(R Z7847 u44 44),Z2189,Z2189⟩,Z3372,(R (R Z5123 u78 78) u112 112)⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z7131,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,(R u49 Z2524 49),Z3688,(R Z5648 u112 112)⟩,⟨⟨Z985,(R Z7283 u44 44),Z985,Z985⟩,(R u49 Z2713 49),(R (R Z4160 u78 78) u103 103),Z6445⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6813 u44 44),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u100 Z1859 100),(R Z7658 u92 92),(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z3124,(R (R Z4917 u78 78) u112 112)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z6980 u92 92),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,Z2241,Z3455,(R (R Z5192 u78 78) u126 126)⟩,⟨⟨(R u15 Z726 15),(R Z7165 u44 44),(R u15 Z726 15),(R u15 Z726 15)⟩,(R u49 Z2543 49),Z3764,(R (R Z5863 u112 112) u120 120)⟩,⟨⟨(R u88 (R u87 Z1162 87) 88),(R Z7339 u92 92),(R u88 (R u87 Z1162 87) 88),(R u88 (R u87 Z1162 87) 88)⟩,Z2757,(R Z4308 u86 86),Z6563⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6845,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u102 Z1956 102),Z7733,(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u63 Z3234 63),(R (R Z4949 u86 86) u120 120)⟩,⟨⟨(R u42 Z472 42),Z7032,(R u42 Z472 42),(R u42 Z472 42)⟩,Z2342,Z3517,(R (R (R Z5288 u84 84) u103 103) u112 112)⟩,⟨⟨(R u15 Z762 15),Z7192,(R u15 Z762 15),(R u15 Z762 15)⟩,(R u113 Z2575 113),Z3832,Z6027⟩,⟨⟨Z1341,(R Z7431 u92 92),Z1341,Z1341⟩,(R (R Z2884 u24 24) u40 40),(R Z4749 u72 72),(R Z6675 u44 44)⟩⟩,⟨⟨⟨Z194,Z6891,Z194,Z194⟩,⟨(R Z2130 u106 106),Z7764,(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u63 Z3272 63),(R (R Z5060 u78 78) u84 84)⟩,⟨⟨(R u79 Z550 79),Z7072,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u63 (R u15 Z2411 15) 63),Z3633,(R (R (R Z5360 u86 86) u93 93) u120 120)⟩,⟨⟨(R Z889 u26 26),Z7249,(R Z889 u26 26),(R Z889 u26 26)⟩,Z2647,Z3885,(R Z6151 u44 44)⟩,⟨⟨(R Z1470 u30 30),Z7485,(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2966,(R (R Z4782 u72 72) u84 84),Z6728⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6738,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7573 u44 44) u92 92),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3018,(R (R Z4793 u72 72) u86 86)⟩,⟨⟨(R u1 Z211 1),Z6900,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u42 Z2141 42),Z7786,(R u42 Z2141 42),(R u42 Z2141 42)⟩,Z3321,(R (R (R Z5072 u78 78) u84 84) u126 126)⟩,⟨⟨Z576,Z7097,Z576,Z576⟩,(R u127 (R u79 Z2446 79) 127),Z3644,(R (R (R Z5396 u86 86) u103 103) u126 126)⟩,⟨⟨Z941,Z7255,Z941,Z941⟩,Z2660,(R (R Z4034 u72 72) u112 112),Z6165⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6767 u92 92),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u100 Z1800 100),Z7629,(R u100 Z1800 100),(R u100 Z1800 100)⟩,Z3093,(R (R Z4893 u72 72) u126 126)⟩,⟨⟨(R Z272 u38 38),Z6937,(R Z272 u38 38),(R Z272 u38 38)⟩,Z2217,Z3393,(R (R (R Z5169 u78 78) u103 103) u120 120)⟩,⟨⟨(R u15 Z630 15),Z7136,(R u15 Z630 15),(R u15 Z630 15)⟩,(R u113 Z2529 113),Z3721,(R (R (R Z5704 u93 93) u112 112) u126 126)⟩,⟨⟨Z1048,Z7288,Z1048,Z1048⟩,(R u113 Z2731 113),(R (R Z4190 u84 84) u86 86),(R (R Z6476 u44 44) u92 92)⟩⟩,⟨⟨⟨Z88,(R Z6821 u92 92),Z88,Z88⟩,⟨Z1871,(R Z7677 u92 92),Z1871,Z1871⟩,(R u63 Z3140 63),(R Z4924 u84 84)⟩,⟨⟨(R u65 Z437 65),Z6997,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z2291 u106 106) u112 112),Z3465,(R (R Z5203 u84 84) u86 86)⟩,⟨⟨(R u15 Z732 15),Z7171,(R u15 Z732 15),(R u15 Z732 15)⟩,(R u49 Z2548 49),Z3794,(R (R Z5871 u112 112) u126 126)⟩,⟨⟨(R u90 Z1265 90),Z7359,(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R Z2778 u38 38),(R (R Z4634 u103 103) u112 112),Z6587⟩⟩,⟨⟨⟨Z147,(R Z6875 u44 44),Z147,Z147⟩,⟨(R u104 (R u102 Z1964 102) 104),Z7739,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,(R u63 Z3244 63),(R (R Z5032 u103 103) u112 112)⟩,⟨⟨Z512,Z7038,Z512,Z512⟩,(R u42 Z2349 42),Z3559,(R (R Z5308 u84 84) u112 112)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z7199,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u49 Z2597 49),Z3863,Z6071⟩,⟨⟨Z1387,Z7450,Z1387,Z1387⟩,(R u49 Z2932 49),(R (R (R Z4760 u72 72) u78 78) u103 103),(R Z6688 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6747,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7596,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z3045 127),(R (R (R Z4798 u72 72) u86 86) u126 126)⟩,⟨⟨(R u65 Z226 65),Z6908,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u42 Z2145 42),(R Z7836 u44 44),(R u42 Z2145 42),(R u42 Z2145 42)⟩,Z3326,(R (R Z5082 u78 78) u86 86)⟩,⟨⟨(R Z589 u44 44),(R Z7112 u92 92),(R Z589 u44 44),(R Z589 u44 44)⟩,(R Z2478 u40 40),Z3661,(R (R Z5411 u86 86) u126 126)⟩,⟨⟨Z972,Z7263,Z972,Z972⟩,(R Z2671 u36 36),(R Z4057 u86 86),Z6199⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6778,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z7646 u92 92),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,Z3100,(R (R Z4901 u72 72) u120 120)⟩,⟨⟨(R u15 Z309 15),Z6945,(R u15 Z309 15),(R u15 Z309 15)⟩,Z2229,Z3420,(R (R Z5184 u78 78) u120 120)⟩,⟨⟨(R u79 Z659 79),Z7151,(R u79 Z659 79),(R u79 Z659 79)⟩,(R u113 Z2533 113),Z3756,(R (R (R Z5832 u103 103) u112 112) u120 120)⟩,⟨⟨Z1083,Z7292,Z1083,Z1083⟩,(R u113 Z2739 113),(R (R Z4250 u84 84) u126 126),Z6535⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6826 u92 92),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1896 u38 38),(R (R Z7681 u44 44) u92 92),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z3182,(R Z4935 u84 84)⟩,⟨⟨(R u65 Z447 65),Z7007,(R u65 Z447 65),(R u65 Z447 65)⟩,Z2318,Z3493,(R (R (R Z5207 u84 84) u86 86) u126 126)⟩,⟨⟨(R u79 Z747 79),Z7182,(R u79 Z747 79),(R u79 Z747 79)⟩,(R u113 Z2568 113),Z3823,Z5991⟩,⟨⟨(R u94 (R u90 Z1321 90) 94),(R Z7391 u44 44),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,(R u63 Z2814 63),(R (R Z4710 u112 112) u120 120),(R Z6611 u44 44)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z6880,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z2001 u40 40),Z7756,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u127 Z3257 127),(R (R Z5051 u112 112) u120 120)⟩,⟨⟨(R u15 Z519 15),(R Z7048 u44 44),(R u15 Z519 15),(R u15 Z519 15)⟩,(R u42 Z2355 42),Z3587,(R (R Z5312 u84 84) u126 126)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z7226,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u113 Z2622 113),Z3875,Z6091⟩,⟨⟨(R (R Z1392 u92 92) u95 95),Z7466,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,(R u113 Z2952 113),(R (R (R Z4767 u72 72) u78 78) u126 126),Z6711⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6754,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z7618 u44 44),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u127 Z3057 127),(R (R (R Z4846 u72 72) u93 93) u120 120)⟩,⟨⟨(R u65 Z237 65),Z6914,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u42 Z2155 42),(R Z7844 u44 44),(R u42 Z2155 42),(R u42 Z2155 42)⟩,Z3352,(R (R Z5086 u78 78) u86 86)⟩,⟨⟨Z595,(R Z7116 u92 92),Z595,Z595⟩,(R u49 Z2514 49),Z3680,(R (R Z5415 u86 86) u120 120)⟩,⟨⟨Z979,Z7279,Z979,Z979⟩,(R u49 Z2705 49),(R (R Z4127 u78 78) u86 86),Z6231⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6791,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z7650 u92 92),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,(R (R Z3120 u92 92) u128 128),(R (R Z4905 u78 78) u86 86)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z6977 u44 44) u92 92),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,Z2237,Z3451,(R (R (R Z5189 u78 78) u112 112) u126 126)⟩,⟨⟨(R Z695 u30 30),Z7162,(R Z695 u30 30),(R Z695 u30 30)⟩,(R u113 Z2540 113),Z3761,(R (R Z5837 u103 103) u126 126)⟩,⟨⟨(R u88 (R u87 Z1158 87) 88),Z7331,(R u88 (R u87 Z1158 87) 88),(R u88 (R u87 Z1158 87) 88)⟩,Z2750,(R (R Z4304 u86 86) u120 120),Z6555⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6842,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z7685 u92 92),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,(R Z3201 u30 30),(R (R Z4944 u86 86) u103 103)⟩,⟨⟨Z459,(R Z7028 u44 44),Z459,Z459⟩,Z2331,Z3500,(R (R (R Z5255 u84 84) u93 93) u120 120)⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),Z7186,(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,(R u113 Z2572 113),Z3829,Z6015⟩,⟨⟨(R u94 (R u90 Z1333 90) 94),(R Z7424 u92 92),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,(R Z2880 u40 40),(R (R Z4735 u72 72) u86 86),(R Z6656 u44 44)⟩⟩,⟨⟨⟨(R u100 Z176 100),Z6884,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u42 Z2086 42),(R Z7761 u44 44),(R u42 Z2086 42),(R u42 Z2086 42)⟩,(R u63 Z3267 63),(R (R Z5055 u120 120) u126 126)⟩,⟨⟨(R u79 Z543 79),(R Z7063 u44 44),(R u79 Z543 79),(R u79 Z543 79)⟩,Z2364,Z3613,(R Z5350 u86 86)⟩,⟨⟨(R Z886 u26 26),(R Z7235 u92 92),(R Z886 u26 26),(R Z886 u26 26)⟩,(R u113 Z2634 113),Z3879,Z6131⟩,⟨⟨Z1414,(R Z7481 u44 44),Z1414,Z1414⟩,(R u113 Z2958 113),(R (R (R Z4776 u72 72) u84 84) u103 103),(R Z6719 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6760,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1786 u36 36),(R Z7624 u44 44),(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z3071,(R (R (R Z4879 u72 72) u103 103) u112 112)⟩,⟨⟨Z247,Z6929,Z247,Z247⟩,⟨(R Z2210 u44 44),(R Z7848 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3373,(R (R Z5124 u78 78) u120 120)⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z7132 u44 44),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,(R u113 Z2525 113),Z3708,(R (R Z5649 u112 112) u126 126)⟩,⟨⟨Z986,(R Z7284 u44 44),Z986,Z986⟩,(R u49 Z2717 49),(R (R Z4174 u78 78) u112 112),Z6447⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6814,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R (R Z7662 u44 44) u92 92),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,(R u63 Z3125 63),(R (R Z4918 u78 78) u120 120)⟩,⟨⟨Z406,(R Z6981 u92 92),Z406,Z406⟩,(R u100 Z2276 100),Z3456,(R (R Z5195 u84 84) u86 86)⟩,⟨⟨(R u15 Z727 15),(R Z7166 u44 44),(R u15 Z727 15),(R u15 Z727 15)⟩,(R u49 Z2544 49),Z3765,(R (R Z5865 u112 112) u126 126)⟩,⟨⟨(R (R u87 Z1181 87) u95 95),(R Z7340 u92 92),(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,Z2764,(R (R Z4312 u86 86) u126 126),Z6567⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6846,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u102 Z1960 102),Z7735,(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u63 Z3235 63),(R Z4950 u86 86)⟩,⟨⟨(R Z480 u26 26),Z7033,(R Z480 u26 26),(R Z480 u26 26)⟩,Z2343,Z3521,(R (R (R Z5291 u84 84) u103 103) u126 126)⟩,⟨⟨(R u15 Z763 15),Z7193,(R u15 Z763 15),(R u15 Z763 15)⟩,(R u113 Z2576 113),Z3854,Z6031⟩,⟨⟨Z1343,(R Z7432 u92 92),Z1343,Z1343⟩,(R (R Z2885 u24 24) u40 40),(R (R Z4750 u72 72) u126 126),(R Z6676 u44 44)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6895,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z2131 u106 106),Z7765,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3317,(R (R (R Z5065 u78 78) u84 84) u103 103)⟩,⟨⟨(R u79 Z555 79),(R Z7077 u44 44),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u63 (R u15 Z2417 15) 63),Z3635,(R (R Z5361 u86 86) u93 93)⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z7251,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,Z2652,(R (R Z3980 u72 72) u78 78),(R Z6152 u44 44)⟩,⟨⟨(R Z1471 u30 30),Z7486,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u42 Z2977 42),(R (R (R Z4783 u72 72) u84 84) u126 126),Z6729⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15992 ok15992)
