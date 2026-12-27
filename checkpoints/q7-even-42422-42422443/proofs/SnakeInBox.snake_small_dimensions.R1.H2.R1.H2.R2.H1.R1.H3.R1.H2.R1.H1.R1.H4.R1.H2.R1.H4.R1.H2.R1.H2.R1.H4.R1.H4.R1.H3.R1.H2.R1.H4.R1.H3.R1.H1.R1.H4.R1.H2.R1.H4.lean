import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s29533 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810737552788455440) (lf 57349) (lf 57349)) (node (lf 10805813393) (lf 9298140883638609985564) (lf 10805813393) (lf 10805813393)) (node (lf 1053962173398221003) (lf 14965997610) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 2007283) (lf 828743702544842772) (lf 2007283) (lf 2007283))) (node (node (lf 684626317392527492) (lf 918833285130903604) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12953444497) (lf 8855364995867386429492) (lf 12953444497) (lf 12953444497)) (node (lf 16443482261) (lf 801715503818178568) (lf 16443482261) (lf 16443482261)) (node (lf 2105595) (lf 990902974870536228) (lf 2105595) (lf 2105595))) (node (node (lf 29138736029715) (lf 8855247882485865283600) (lf 29138736029715) (lf 29138736029715)) (node (lf 100617327796375) (lf 9298239989218691383372) (lf 100617327796375) (lf 100617327796375)) (node (lf 1056861) (lf 8117459179931387346952) (lf 1056861) (lf 1056861)) (node (lf 3391773) (lf 111057922768938) (lf 3391773) (lf 3391773))) (node (node (lf 1946378259) (lf 7379535382582227583000) (lf 1946378259) (lf 1946378259)) (node (lf 12953526433) (lf 860285395295158292) (lf 12953526433) (lf 12953526433)) (node (lf 7315742795) (lf 1044936275599491084) (lf 7315742795) (lf 7315742795)) (node (lf 3227987) (lf 111057922883658) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1335435) (lf 900809545872900120) (lf 1335435) (lf 1335435)) (node (lf 88255274414891845003001860) (lf 918839882200645672) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14765629642) (lf 105015306715186) (lf 14765629642) (lf 14765629642)) (node (lf 2023639) (lf 8560280123490093989908) (lf 2023639) (lf 2023639))) (node (node (lf 42333143965709) (lf 963872585778118714) (lf 42333143965709) (lf 42333143965709)) (node (lf 133602945179827) (lf 7600923351756606799930) (lf 133602945179827) (lf 133602945179827)) (node (lf 9076798001593970114710) (lf 8117233999950018412552) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658067569) (lf 134148204101668) (lf 8658067569) (lf 8658067569))) (node (node (lf 12147957909) (lf 7600977371862391160848) (lf 12147957909) (lf 12147957909)) (node (lf 35737953443865) (lf 122604673646600) (lf 35737953443865) (lf 35737953443865)) (node (lf 1990885) (lf 81366276538380) (lf 1990885) (lf 1990885)) (node (lf 3162411) (lf 9002902918560800620594) (lf 3162411) (lf 3162411))) (node (node (lf 15944730714125) (lf 7896125281440327368728) (lf 15944730714125) (lf 15944730714125)) (node (lf 47834057990151) (lf 105014500835364) (lf 47834057990151) (lf 47834057990151)) (node (lf 7584211047) (lf 7248478220) (lf 7584211047) (lf 7584211047)) (lf 3490145))) (node (node (node (lf 4764803079) (lf 963859940924637212) (lf 4764803079) (lf 4764803079)) (node (lf 1035923583015338118) (lf 1080981565829988392) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 647185) (lf 122608834936902) (lf 647185) (lf 647185)) (node (lf 140753999134904) (lf 1098969576328445988) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 13892706443) (lf 1080973869248479299) (lf 13892706443) (lf 13892706443)) (node (lf 64324987412501) (lf 7896125303430559924288) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003407855819) (lf 6567788562548890320904) (lf 138003407855819) (lf 138003407855819)) (node (lf 3285391) (lf 8560118003799113007142) (lf 3285391) (lf 3285391))) (node (node (lf 14429659287) (lf 7600761203478323494936) (lf 14429659287) (lf 14429659287)) (node (lf 11585104751532957843482) (lf 122604674187272) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1908965) (lf 101158828146700) (lf 1908965) (lf 1908965)) (node (lf 3473719) (lf 8117459206319666413624) (lf 3473719) (lf 3473719))) (node (node (lf 270363) (lf 1080949679992406044) (lf 270363) (lf 270363)) (node (lf 963883583378350214) (lf 120959097602084) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1974385) (lf 990873288056274964) (lf 1974385) (lf 1974385)) (lf 3260781))) (node (node (node (lf 22541666230281) (lf 819750800632234030) (lf 22541666230281) (lf 22541666230281)) (node (lf 10920940896786378424328) (lf 8855256909476329340980) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 12470512453668770955282) (lf 127556167467096) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846119099) (lf 1098976173398310948) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570207763) (lf 7379400270195359711248) (lf 5570207763) (lf 5570207763)) (node (lf 16443187381) (lf 9298086864632337252424) (lf 16443187381) (lf 16443187381)) (node (lf 8389369885) (lf 7305712368694143107080) (lf 8389369885) (lf 8389369885)) (node (lf 3195149) (lf 828760191729549354) (lf 3195149) (lf 3195149))) (node (node (lf 84628054252196339615170568) (lf 7527055291976643887128) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 532543) (lf 122609640030220) (lf 532543) (lf 532543)) (node (lf 9076870068535266164902) (lf 1098969576328445964) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211591) (lf 990893080339775544) (lf 3211591) (lf 3211591))) (node (node (lf 1564823) (lf 7600923335263932383260) (lf 1564823) (lf 1564823)) (node (lf 15638012103) (lf 1004418176765280294) (lf 15638012103) (lf 15638012103)) (node (lf 16443662515) (lf 81369766379540) (lf 16443662515) (lf 16443662515)) (lf 3375485)))) (node (node (node (node (lf 548871) (lf 900809545336029200) (lf 548871) (lf 548871)) (node (lf 1335331) (lf 864790088797028392) (lf 1335331) (lf 1335331)) (node (lf 1053962173398212746) (lf 134153237332010) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 2072821) (lf 8117459186528457113620) (lf 2072821) (lf 2072821))) (node (node (lf 900803498022609030) (lf 1135006073083625524) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1974417) (lf 7527136373262611120182) (lf 1974417) (lf 1974417)) (node (lf 48934106587207) (lf 990866690986311688) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105535) (lf 990907372917112868) (lf 2105535) (lf 2105535))) (node (node (lf 29139004465157) (lf 8855256889685120040976) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653869361651826838) (lf 9298239990318203011150) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 843877) (lf 9002920909869565952008) (lf 843877) (lf 843877)) (node (lf 3408159) (lf 134148203937834) (lf 3408159) (lf 3408159))) (node (node (lf 3959644179) (lf 7379562404179991855128) (lf 3959644179) (lf 3959644179)) (node (lf 1679561) (lf 891817739512496148) (lf 1679561) (lf 1679561)) (node (lf 16040943819) (lf 108857557303308) (lf 16040943819) (lf 16040943819)) (node (lf 3424599) (lf 115455969394770) (lf 3424599) (lf 3424599)))) (node (node (node (lf 872488965) (lf 1080953530968047640) (lf 872488965) (lf 872488965)) (node (lf 56628003282983) (lf 927851479636181032) (lf 56628003282983) (lf 56628003282983)) (node (lf 131405532717255) (lf 1004418177973239864) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577781975) (lf 9003056024455457079316) (lf 16577781975) (lf 16577781975))) (node (node (lf 9887797112474035109892) (lf 918839888039215168) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 133603213631667) (lf 8043681238323460374586) (lf 133603213631667) (lf 133603213631667)) (node (lf 5973286937) (lf 747672307484622856) (lf 5973286937) (lf 5973286937)) (node (lf 8657969217) (lf 91265371029542) (lf 8657969217) (lf 8657969217))) (node (node (lf 6641530511650192507012) (lf 9298077826646756917264) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115288719513) (lf 1004403881100640264) (lf 106115288719513) (lf 106115288719513)) (node (lf 1892515) (lf 828743699054886924) (lf 1892515) (lf 1892515)) (node (lf 3326251) (lf 945853785531105330) (lf 3326251) (lf 3326251))) (node (node (lf 51129237020685) (lf 7896134288639582126104) (lf 51129237020685) (lf 51129237020685)) (node (lf 98530627489893313900199942) (lf 105015306240036) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449927727) (lf 1098999263142838284) (lf 7449927727) (lf 7449927727)) (lf 3228003))) (node (node (node (lf 10134560903) (lf 98966985670696) (lf 10134560903) (lf 10134560903)) (node (lf 22542605918217) (lf 6715425586424339398702) (lf 22542605918217) (lf 22542605918217)) (node (lf 925773) (lf 122609103208522) (lf 925773) (lf 925773)) (node (lf 2056315) (lf 111055640805412) (lf 2056315) (lf 2056315))) (node (node (lf 7600842263877932630150) (lf 963882481382768716) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64324987297813) (lf 8855365002464456196160) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956933029675210) (lf 8560036922513145774088) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3416479) (lf 909818391442309158) (lf 3416479) (lf 3416479))) (node (node (lf 14429642887) (lf 810731499300388888) (lf 14429642887) (lf 14429642887)) (node (lf 1126004372998078618) (lf 105013292728332) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7047274535) (lf 120952453365772) (lf 7047274535) (lf 7047274535)) (node (lf 3359035) (lf 909828285704781880) (lf 3359035) (lf 3359035))) (node (node (lf 188431) (lf 7527055294175667142684) (lf 188431) (lf 188431)) (node (lf 1646665) (lf 14966161444) (lf 1646665) (lf 1646665)) (node (lf 16175194345) (lf 747678904822841364) (lf 16175194345) (lf 16175194345)) (lf 3482023))) (node (node (node (lf 79790579942186610048679940) (lf 900815587818102830) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10994736881380117200906) (lf 7527136372163099492404) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16309248211) (lf 134153237332056) (lf 16309248211) (lf 16309248211)) (node (lf 70926889558125) (lf 1044936275599491108) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 82814444134824463330082835) (lf 8855139796094808195088) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1499191) (lf 8855419050058031251528) (lf 1499191) (lf 1499191)) (node (lf 14832853149) (lf 8560090965708674318344) (lf 14832853149) (lf 14832853149)) (node (lf 3326221) (lf 909828284765110314) (lf 3326221) (lf 3326221))) (node (node (lf 101715094462613) (lf 7084360455804573614104) (lf 101715094462613) (lf 101715094462613)) (node (lf 1581247) (lf 122610311200780) (lf 1581247) (lf 1581247)) (node (lf 13282160193960349040680) (lf 127550328487948) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3342663) (lf 1098979471933669432) (lf 3342663) (lf 3342663))) (node (node (lf 8191210140627507527822) (lf 7896107269240841109532) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127556839325832) (lf 1004423674323501094) (lf 127556839325832) (lf 127556839325832)) (node (lf 16846315699) (lf 7305712375291212873748) (lf 16846315699) (lf 16846315699)) (lf 3359103)))) (node (node (node (node (lf 1106053) (lf 1134996725959720976) (lf 1106053) (lf 1106053)) (node (lf 417827) (lf 864791188308672552) (lf 417827) (lf 417827)) (node (lf 59929625469003) (lf 909832140035276850) (lf 59929625469003) (lf 59929625469003)) (node (lf 2007221) (lf 909808494495481876) (lf 2007221) (lf 2007221))) (node (node (lf 5033271307) (lf 918834390481076278) (lf 5033271307) (lf 5033271307)) (node (lf 32439150206995) (lf 7600959378354602573878) (lf 32439150206995) (lf 32439150206995)) (node (lf 12618104419557713788950) (lf 666607514057605128) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056383) (lf 127550328864804) (lf 2056383) (lf 2056383))) (node (node (lf 86321931657363) (lf 7600923328666862616592) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772813353) (lf 105012487356424) (lf 31339772813353) (lf 31339772813353)) (node (lf 942183) (lf 74774039166984) (lf 942183) (lf 942183)) (node (lf 3195173) (lf 8117396152626348228658) (lf 3195173) (lf 3195173))) (node (node (lf 14698127515) (lf 8855301930079440338968) (lf 14698127515) (lf 14698127515)) (node (lf 1876173) (lf 1004418175557320724) (lf 1876173) (lf 1876173)) (node (lf 68727060930661) (lf 111056580591628) (lf 68727060930661) (lf 68727060930661)) (node (lf 3391835) (lf 127550597431384) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483134469) (lf 810737553593761820) (lf 2483134469) (lf 2483134469)) (node (lf 56628003266567) (lf 1135017065582231592) (lf 56628003266567) (lf 56628003266567)) (node (lf 999912930287337614) (lf 1004423675531460664) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577896633) (lf 828753594659684388) (lf 16577896633) (lf 16577896633))) (node (node (lf 3154239499) (lf 1080969474624847936) (lf 3154239499) (lf 3154239499)) (node (lf 8929061900174174208146) (lf 9298077849736501100602) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 67626072694859) (lf 891787497707962376) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105585) (lf 7748434242956652068902) (lf 2105585) (lf 2105585))) (node (node (lf 5838675991) (lf 9298086833846011674640) (lf 5838675991) (lf 5838675991)) (node (lf 12416622745) (lf 945860934235734024) (lf 12416622745) (lf 12416622745)) (node (lf 1876069) (lf 81369766199308) (lf 1876069) (lf 1876069)) (node (lf 3506479) (lf 1098976173398622258) (lf 3506479) (lf 3506479))) (node (node (lf 10478164980977407000588) (lf 9298122867041077215256) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 127007486189767) (lf 108864469516324) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175194319) (lf 747678904554389524) (lf 16175194319) (lf 16175194319)) (lf 3178857))) (node (node (node (lf 13355835527) (lf 109962102112296) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241161) (lf 8855337970971087274030) (lf 57727112241161) (lf 57727112241161)) (node (lf 925713) (lf 115461539430482) (lf 925713) (lf 925713)) (node (lf 16980599027) (lf 134148203560996) (lf 16980599027) (lf 16980599027))) (node (node (lf 1140957193) (lf 981902377450422358) (lf 1140957193) (lf 1140957193)) (node (lf 11363716797751741415444) (lf 7600977402648716738632) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 9224371956382669815962) (lf 828737101985300488) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3490055) (lf 91266713583654) (lf 3490055) (lf 3490055))) (node (node (lf 48929945346069) (lf 918817891967893528) (lf 48929945346069) (lf 48929945346069)) (node (lf 2072763) (lf 122606686879756) (lf 2072763) (lf 2072763)) (node (lf 16577798375) (lf 801731996492808204) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 8117513249515194957880) (lf 3350935) (lf 3350935))) (node (node (lf 1319055) (lf 7527082315773431414812) (lf 1319055) (lf 1319055)) (node (lf 57730333745223) (lf 122606686912550) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986913395) (lf 747678907909849108) (lf 7986913395) (lf 7986913395)) (lf 3277173))) (node (node (node (lf 79791760605869320014209028) (lf 981880387217866798) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 11142328850567594852366) (lf 8043681235024925491252) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1810643) (lf 122610311331932) (lf 1810643) (lf 1810643)) (node (lf 16980599029) (lf 945864778902454308) (lf 16980599029) (lf 16980599029))) (node (node (lf 14161191059) (lf 927820693310341136) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 8043708269816829296716) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980353229) (lf 7748461248061741924360) (lf 16980353229) (lf 16980353229)) (node (lf 3195157) (lf 1044936275599491114) (lf 3195157) (lf 3195157))) (node (node (lf 101715094446217) (lf 8043591147639215128600) (lf 101715094446217) (lf 101715094446217)) (node (lf 1581121) (lf 134153237331980) (lf 1581121) (lf 1581121)) (node (lf 13282160193960214593576) (lf 97862440861708) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3244363) (lf 1044943972181147718) (lf 3244363) (lf 3244363))) (node (node (lf 270365) (lf 7600977378459460927516) (lf 270365) (lf 270365)) (node (lf 120410416455883) (lf 1098983323579875366) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727329415221) (lf 8560090972305744085012) (lf 68727329415221) (lf 68727329415221)) (lf 3539327)))) (node (node (node (node (lf 1138823) (lf 810737553325326360) (lf 1138823) (lf 1138823)) (node (lf 55528894308389) (lf 1080963973643681832) (lf 55528894308389) (lf 55528894308389)) (node (lf 6241755149) (lf 122607492595762) (lf 6241755149) (lf 6241755149)) (node (lf 7986667575) (lf 9002956945263654748180) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624369291) (lf 1080963977066709046) (lf 13624369291) (lf 13624369291)) (node (lf 92487031301390908245950482) (lf 8855355989767643299894) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1108007568553951430) (lf 6789068426640514777096) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1958111) (lf 120953527566372) (lf 1958111) (lf 1958111))) (node (node (lf 86321931657349) (lf 7896107262643771342864) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772715033) (lf 122604673597448) (lf 31339772715033) (lf 31339772715033)) (node (lf 942115) (lf 9003001974662858768392) (lf 942115) (lf 942115)) (node (lf 3326245) (lf 7453376416366379712562) (lf 3326245) (lf 3326245))) (node (node (lf 14698111115) (lf 8043681219631762702360) (lf 14698111115) (lf 14698111115)) (node (lf 1630279) (lf 1044940126843371540) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314408012) (lf 1044950569250865164) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3318163) (lf 1099005860212736104) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1220741) (lf 900805692213190684) (lf 1220741) (lf 1220741)) (node (lf 100617059360903) (lf 1080976068271767592) (lf 100617059360903) (lf 100617059360903)) (node (lf 647245) (lf 1004413780866187334) (lf 647245) (lf 647245)) (node (lf 16443580601) (lf 91265370996772) (lf 16443580601) (lf 16443580601))) (node (node (lf 9731956871) (lf 963880282359513160) (lf 9731956871) (lf 9731956871)) (node (lf 31339638579221) (lf 8043681241621995257920) (lf 31339638579221) (lf 31339638579221)) (node (lf 12765696388745191309338) (lf 1044909887320260616) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3219847) (lf 9002812839971183280166) (lf 3219847) (lf 3219847))) (node (node (lf 5838921751) (lf 6715317487938654404632) (lf 5838921751) (lf 5838921751)) (node (lf 32439015923739) (lf 990896930509520904) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852630117) (lf 1098959680723648524) (lf 7852630117) (lf 7852630117)) (node (lf 3326259) (lf 1044932977333436466) (lf 3326259) (lf 3326259))) (node (node (lf 10805813397) (lf 900805692213231644) (lf 10805813397) (lf 10805813397)) (node (lf 127008023109831) (lf 115461539381284) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911055) (lf 891794094777729044) (lf 16040911055) (lf 16040911055)) (lf 3342697))) (node (node (node (lf 7305658333200028598407) (lf 119857706909736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728185999369) (lf 6863008549512073887796) (lf 57728185999369) (lf 57728185999369)) (node (lf 50033618214931) (lf 122609640243282) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315739) (lf 97862440861732) (lf 16846315739) (lf 16846315739))) (node (node (lf 10805715081) (lf 7379382255796850196496) (lf 10805715081) (lf 10805715081)) (node (lf 12148170901) (lf 9298077857433082495048) (lf 12148170901) (lf 12148170901)) (node (lf 6241869853) (lf 990866690986557448) (lf 6241869853) (lf 6241869853)) (node (lf 3260681) (lf 9003001991155533185062) (lf 3260681) (lf 3260681))) (node (node (lf 48932092846101) (lf 1080947480969150488) (lf 48932092846101) (lf 48932092846101)) (node (lf 1482909) (lf 122607894986764) (lf 1482909) (lf 1482909)) (node (lf 16040911015) (lf 91265370996748) (lf 16040911015) (lf 16040911015)) (node (lf 3506497) (lf 1044936275599753272) (lf 3506497) (lf 3506497))) (node (node (lf 1269903) (lf 7527091322972686172188) (lf 1269903) (lf 1269903)) (node (lf 5973286921) (lf 1004403883113906214) (lf 5973286921) (lf 5973286921)) (node (lf 8255332435) (lf 801722100888190996) (lf 8255332435) (lf 8255332435)) (lf 3277175))) (node (node (node (lf 84122371432581) (lf 837768497676632116) (lf 84122371432581) (lf 84122371432581)) (node (lf 1071961176664227982) (lf 7896125296833490157620) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728661) (lf 666607512983797768) (lf 1728661) (lf 1728661)) (node (lf 16980549853) (lf 108858899480612) (lf 16980549853) (lf 16980549853))) (node (node (lf 14161240211) (lf 7600842263873569800208) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 8855401037858544992332) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827035) (lf 828737105475076104) (lf 1827035) (lf 1827035)) (node (lf 3408153) (lf 945866977925742634) (lf 3408153) (lf 3408153))) (node (node (lf 828746454143238280) (lf 7379517368183718068248) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1581241) (lf 860278798225293332) (lf 1581241) (lf 1581241)) (node (lf 15638241481) (lf 909828284765110284) (lf 15638241481) (lf 15638241481)) (node (lf 3211601) (lf 9003056051943247773766) (lf 3211601) (lf 3211601))) (node (node (lf 4362346513) (lf 9298077833243826683932) (lf 4362346513) (lf 4362346513)) (node (lf 120410282221707) (lf 122608834625578) (lf 120410282221707) (lf 120410282221707)) (node (lf 1675403390463279156) (lf 7748461254658811691028) (lf 1675403390463279156) (lf 1675403390463279156)) (lf 734170311808974864))))) (node (node (node (node (node (lf 90117) (lf 819744752043212816) (lf 90117) (lf 90117)) (node (lf 10805780625) (lf 9298239962830412316700) (lf 10805780625) (lf 10805780625)) (node (lf 981897982156300426) (lf 122610311200810) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16443662517) (lf 9002839851673342902292) (lf 16443662517) (lf 16443662517))) (node (node (lf 7379382255801213173892) (lf 927840490224205876) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16174669969) (lf 8855401024664405458996) (lf 16174669969) (lf 16174669969)) (node (lf 2007189) (lf 828737101985054728) (lf 2007189) (lf 2007189)) (node (lf 2105591) (lf 111057922768932) (lf 2105591) (lf 2105591))) (node (node (lf 29139004465171) (lf 7379517363785671557136) (lf 29139004465171) (lf 29139004465171)) (node (lf 7010591510958326464662) (lf 8043744299713359953998) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761889) (lf 8560181037701221892104) (lf 761889) (lf 761889)) (node (lf 3490077) (lf 1098989367538040874) (lf 3490077) (lf 3490077))) (node (node (lf 1946378251) (lf 7527109335172172431384) (lf 1946378251) (lf 1946378251)) (node (lf 581699) (lf 1004400583371014164) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 101162317971468) (lf 7315742763) (lf 7315742763)) (node (lf 3277139) (lf 1098989367538155594) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1335443) (lf 918823944382414872) (lf 1335443) (lf 1335443)) (node (lf 10773348927598900822020) (lf 927847081589604392) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1695823) (lf 122607492759602) (lf 1695823) (lf 1695823)) (node (lf 2023607) (lf 990873289130475540) (lf 2023607) (lf 2023607))) (node (node (lf 9887580933094851559428) (lf 981886984287633466) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133603213615283) (lf 8855301948771138011194) (lf 133603213615283) (lf 133603213615283)) (node (lf 5973401673) (lf 8559955857719852957704) (lf 5973401673) (lf 5973401673)) (node (lf 1056893) (lf 801731996492840998) (lf 1056893) (lf 1056893))) (node (node (lf 10537312389) (lf 7896125277042280857616) (lf 10537312389) (lf 10537312389)) (node (lf 11511025036863824265240) (lf 860285394489851912) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1876131) (lf 747678904554258444) (lf 1876131) (lf 1876131)) (node (lf 3244331) (lf 7748542335944778924082) (lf 3244331) (lf 3244331))) (node (node (lf 51129237069845) (lf 8043699234030272217112) (lf 51129237069845) (lf 51129237069845)) (node (lf 56630151012359) (lf 122606686879780) (lf 56630151012359) (lf 56630151012359)) (node (lf 7584211023) (lf 134148203937804) (lf 7584211023) (lf 7584211023)) (lf 3514795))) (node (node (node (lf 4765048839) (lf 981874339434151964) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981061849222) (lf 1080983764853276712) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7583948817) (lf 1098987173548294214) (lf 7583948817) (lf 7583948817)) (node (lf 135256306679992) (lf 97859890659364) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 11745222791) (lf 1135017068199903304) (lf 11745222791) (lf 11745222791)) (node (lf 31339638464533) (lf 8043699256020504772672) (lf 31339638464533) (lf 31339638464533)) (node (lf 120410684874907) (lf 6789149491433807593480) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293443) (lf 828753598149492774) (lf 3293443) (lf 3293443))) (node (node (lf 12282159251) (lf 7895909108658213191704) (lf 12282159251) (lf 12282159251)) (node (lf 12550824091) (lf 1098953083654234120) (lf 12550824091) (lf 12550824091)) (node (lf 2007269) (lf 108856349065228) (lf 2007269) (lf 2007269)) (node (lf 3506487) (lf 8560181064089500958776) (lf 3506487) (lf 3506487))) (node (node (lf 270359) (lf 1134992876326158364) (lf 270359) (lf 270359)) (node (lf 1035941177416278150) (lf 122610311200804) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7584211053) (lf 1044916484390027284) (lf 7584211053) (lf 7584211053)) (lf 3309933))) (node (node (node (lf 40133852274697) (lf 837765199141748782) (lf 40133852274697) (lf 40133852274697)) (node (lf 32438747488267) (lf 7379535397975390371892) (lf 32438747488267) (lf 32438747488267)) (node (lf 14698602707) (lf 127558314950744) (lf 14698602707) (lf 14698602707)) (node (lf 9298289549712696230074) (lf 891813885987192868) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5570224147) (lf 7526974222785304559632) (lf 5570224147) (lf 5570224147)) (node (lf 134702591025301) (lf 8043744296414825070664) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725718491165) (lf 7748434226463977652232) (lf 68725718491165) (lf 68725718491165)) (node (lf 3244301) (lf 909824986230177834) (lf 3244301) (lf 3244301))) (node (node (lf 84628054252200188107210760) (lf 8855220865286147522584) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516155) (lf 12818513932) (lf 516155) (lf 516155)) (node (lf 1908841) (lf 101158828195852) (lf 1908841) (lf 1908841)) (node (lf 3227975) (lf 9003002001051137835064) (lf 3227975) (lf 3227975))) (node (node (lf 1826967) (lf 8855301932278463594524) (lf 1826967) (lf 1826967)) (node (lf 13490512009) (lf 105014501244966) (lf 13490512009) (lf 13490512009)) (node (lf 16577880275) (lf 81371108556820) (lf 16577880275) (lf 16577880275)) (lf 3391869)))) (node (node (node (node (lf 155659) (lf 927831143100301328) (lf 155659) (lf 155659)) (node (lf 303139) (lf 900818886352863272) (lf 303139) (lf 303139)) (node (lf 1679437) (lf 1004403883919212594) (lf 1679437) (lf 1679437)) (node (lf 16980549813) (lf 891794097328144404) (lf 16980549813) (lf 16980549813))) (node (node (lf 900803498022609028) (lf 837769597188259894) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 131954281660560) (lf 7600923349557583544374) (lf 131954281660560) (lf 131954281660560)) (node (lf 65426915254355) (lf 1044909887320064008) (lf 65426915254355) (lf 65426915254355)) (node (lf 2056439) (lf 115455969345572) (lf 2056439) (lf 2056439))) (node (node (lf 10182728842672787832836) (lf 7379535378184181071888) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653868811560468630) (lf 9298239994716249522262) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876645) (lf 9002956938666584981512) (lf 876645) (lf 876645)) (node (lf 3490079) (lf 134148204101674) (lf 3490079) (lf 3490079))) (node (node (lf 6107389979) (lf 7527136356769936703512) (lf 6107389979) (lf 6107389979)) (node (lf 15369609417) (lf 1004411578487455764) (lf 15369609417) (lf 15369609417)) (node (lf 16846250187) (lf 1044943972181000204) (lf 16846250187) (lf 16846250187)) (node (lf 3178841) (lf 1098993765584830546) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1409359877) (lf 1134996726496591896) (lf 1409359877) (lf 1409359877)) (node (lf 30239321546759) (lf 963880277192015912) (lf 30239321546759) (lf 30239321546759)) (node (lf 113813078204559) (lf 101160975851576) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577781943) (lf 1098959680724369428) (lf 16577781943) (lf 16577781943))) (node (node (lf 9887797112474236461060) (lf 927847087293972544) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 6863008549520194945170) (lf 8855337977568157040698) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1549287205854838808) (lf 74769609555976) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1056833) (lf 1044926379994726438) (lf 1056833) (lf 1056833))) (node (node (lf 1237015) (lf 7896134284241535614992) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 1004411577682149384) (lf 12953526455) (lf 12953526455)) (node (lf 1990891) (lf 891794094777597964) (lf 1990891) (lf 1990891)) (node (lf 3359023) (lf 9002956961756329164850) (lf 3359023) (lf 3359023))) (node (node (lf 10477894764999764770828) (lf 8855364980474223640600) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 98531217785703672605851654) (lf 122607492284452) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449731119) (lf 127550597431308) (lf 7449731119) (lf 7449731119)) (lf 3260771))) (node (node (node (lf 11208302727) (lf 100066497314856) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241189) (lf 7379535394676855488558) (lf 57727112241189) (lf 57727112241189)) (node (lf 630801) (lf 1004423676739420234) (lf 630801) (lf 630801)) (node (lf 8389615707) (lf 5905924132) (lf 8389615707) (lf 8389615707))) (node (node (lf 1187857) (lf 1080976071694614604) (lf 1187857) (lf 1187857)) (node (lf 11363446580124630417428) (lf 9298086860234290741312) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 8191345281055680184474) (lf 747672312182259720) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3383707) (lf 9002920926362240368678) (lf 3383707) (lf 3383707))) (node (node (lf 14429905047) (lf 819738698689347608) (lf 14429905047) (lf 14429905047)) (node (lf 1581243) (lf 122605478772748) (lf 1581243) (lf 1581243)) (node (lf 7986798663) (lf 127550328438796) (lf 7986798663) (lf 7986798663)) (node (lf 3391803) (lf 8117477220718175928376) (lf 3391803) (lf 3391803))) (node (node (lf 10551816850932691550222) (lf 6715425576528734748700) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 5973286983) (lf 134153237332004) (lf 5973286983) (lf 5973286983)) (node (lf 17248952553) (lf 6567788569145960087572) (lf 17248952553) (lf 17248952553)) (lf 3539313))) (node (node (node (lf 79791760533807327459983364) (lf 918829992434565166) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90068884532267569981440010) (lf 7527172400960118521908) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698569875) (lf 134155384815704) (lf 14698569875) (lf 14698569875)) (node (lf 68727329366109) (lf 101162317971492) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10134659219) (lf 9297861653864642740240) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 9298140907827865796680) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103053766861) (lf 801715507710803976) (lf 139103053766861) (lf 139103053766861)) (node (lf 3490065) (lf 945857082320945194) (lf 3490065) (lf 3490065))) (node (node (lf 101715094462601) (lf 7379508360984463310872) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564859) (lf 127556167467020) (lf 1564859) (lf 1564859)) (node (lf 108807456308923179341512744) (lf 134148203560972) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424585) (lf 909835983628353606) (lf 3424585) (lf 3424585))) (node (node (lf 2214830105) (lf 8043681221830785957916) (lf 2214830105) (lf 2214830105)) (node (lf 1663051) (lf 1044940128051331110) (lf 1663051) (lf 1663051)) (node (lf 16309182643) (lf 7453286327881157722132) (lf 16309182643) (lf 16309182643)) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 734172511369134104) (lf 1138821) (lf 1138821)) (node (lf 1368227) (lf 900819985864507432) (lf 1368227) (lf 1368227)) (node (lf 51132458688525) (lf 945860937054306354) (lf 51132458688525) (lf 51132458688525)) (node (lf 16980549861) (lf 909808495837659156) (lf 16980549861) (lf 16980549861))) (node (node (lf 2885902347) (lf 927841589735833654) (lf 2885902347) (lf 2885902347)) (node (lf 63225878454323) (lf 7896107283534492270646) (lf 63225878454323) (lf 63225878454323)) (node (lf 12618104419557713690646) (lf 6124985639985762959368) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2023663) (lf 7248478244) (lf 2023663) (lf 2023663))) (node (node (lf 10268876947) (lf 8855301925681393827856) (lf 10268876947) (lf 10268876947)) (node (lf 31339772813337) (lf 860268901815189512) (lf 31339772813337) (lf 31339772813337)) (node (lf 843843) (lf 1098953083654438920) (lf 843843) (lf 843843)) (node (lf 3227941) (lf 8560118010396182773810) (lf 3227941) (lf 3227941))) (node (node (lf 12550627475) (lf 7527172385566955733016) (lf 12550627475) (lf 12550627475)) (node (lf 1679493) (lf 105013293285396) (lf 1679493) (lf 1679493)) (node (lf 68727060930637) (lf 990902974870536204) (lf 68727060930637) (lf 68727060930637)) (node (lf 3440987) (lf 1099005860212703320) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483200005) (lf 819744752848519196) (lf 2483200005) (lf 2483200005)) (node (lf 56628540137479) (lf 927853678659469352) (lf 56628540137479) (lf 56628540137479)) (node (lf 1071978770998050958) (lf 1044940129259290680) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577798329) (lf 891803990382395428) (lf 16577798329) (lf 16577798329))) (node (node (lf 3154239495) (lf 1135012670153392192) (lf 3154239495) (lf 3154239495)) (node (lf 8929061901273685835922) (lf 7527172407557188288576) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12765696388745191374922) (lf 909801896485879816) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2105537) (lf 8117369124431514189862) (lf 2105537) (lf 2105537))) (node (node (lf 5838659603) (lf 8855401004873196158992) (lf 5838659603) (lf 5838659603)) (node (lf 12953526425) (lf 1004418174752014344) (lf 12953526425) (lf 12953526425)) (node (lf 7315726437) (lf 990873288056143884) (lf 7315726437) (lf 7315726437)) (node (lf 3162419) (lf 8560280139982768406578) (lf 3162419) (lf 3162419))) (node (node (lf 10478164982626875768844) (lf 9298140881439586730008) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 113812943986823) (lf 122608834625572) (lf 113812943986823) (lf 113812943986823)) (node (lf 16175194287) (lf 81366679322644) (lf 16175194287) (lf 16175194287)) (lf 3211625))) (node (node (node (lf 11208417415) (lf 112161125400616) (lf 11208417415) (lf 11208417415)) (node (lf 31338833158153) (lf 9298059828740921819182) (lf 31338833158153) (lf 31338833158153)) (node (lf 12396716463577138528272) (lf 122609640079442) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16980599019) (lf 828760191729549348) (lf 16980599019) (lf 16980599019))) (node (node (lf 2214731789) (lf 1080981569252753494) (lf 2214731789) (lf 2214731789)) (node (lf 12416622771) (lf 7896125307828606435400) (lf 12416622771) (lf 12416622771)) (node (lf 1810525) (lf 891787497708011528) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 1098969576328855590) (lf 3178761) (lf 3178761))) (node (node (lf 48932092846103) (lf 927825091356852248) (lf 48932092846103) (lf 48932092846103)) (node (lf 1581237) (lf 12818137100) (lf 1581237) (lf 1581237)) (node (lf 15638257863) (lf 828753594659684364) (lf 15638257863) (lf 15638257863)) (node (lf 3375425) (lf 8560235107285029503032) (lf 3375425) (lf 3375425))) (node (node (lf 1564833) (lf 7600869292068403839004) (lf 1564833) (lf 1564833)) (node (lf 48933166964745) (lf 860285396503117862) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852679251) (lf 8560036929110215540756) (lf 7852679251) (lf 7852679251)) (lf 3309941))) (node (node (node (lf 84122371432583) (lf 1080959579020197934) (lf 84122371432583) (lf 84122371432583)) (node (lf 11142328850567594819598) (lf 8855337974269622157364) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443482323) (lf 1099000919389798492) (lf 16443482323) (lf 16443482323)) (node (lf 16980599005) (lf 108857557303332) (lf 16980599005) (lf 16980599005))) (node (node (lf 12013723795) (lf 1080943082922639376) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 8855365009061525962828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832738461) (lf 828737104132898824) (lf 14832738461) (lf 14832738461)) (node (lf 3277077) (lf 101162317971498) (lf 3277077) (lf 3277077))) (node (node (lf 101715631349897) (lf 8855247886883911794712) (lf 101715631349897) (lf 101715631349897)) (node (lf 1441187619047669792) (lf 134155384815628) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16175145191) (lf 990889780730806284) (lf 16175145191) (lf 16175145191)) (node (lf 3260747) (lf 108858899628102) (lf 3260747) (lf 3260747))) (node (node (lf 2214797329) (lf 7896125283639350624284) (lf 2214797329) (lf 2214797329)) (node (lf 129206509478091) (lf 1099000915765919782) (lf 129206509478091) (lf 129206509478091)) (node (lf 1675407238955417700) (lf 801722104780570644) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 95668450910254)))) (node (node (node (node (lf 1204359) (lf 819744752580083736) (lf 1204359) (lf 1204359)) (node (lf 10773132748219717271556) (lf 900822184887795752) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7315496973) (lf 990896933328093234) (lf 7315496973) (lf 7315496973)) (node (lf 13798700558169410289718) (lf 990873288056700948) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 111061010333835) (lf 1135007172595253302) (lf 111061010333835) (lf 111061010333835)) (node (lf 92487031319405306755432466) (lf 9298077847537477845046) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 999917328870719638) (lf 7305577260705321746440) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1958079) (lf 1098999263142838308) (lf 1958079) (lf 1958079))) (node (node (lf 99516339658901) (lf 8043681215233716191248) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737953542185) (lf 860278797419986952) (lf 35737953542185) (lf 35737953542185)) (node (lf 106994141370981130044981282) (lf 1044909887589253128) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162407) (lf 891810588660383794) (lf 3162407) (lf 3162407))) (node (node (lf 14698373275) (lf 8855337958876459368472) (lf 14698373275) (lf 14698373275)) (node (lf 47834058006599) (lf 105013293449236) (lf 47834058006599) (lf 47834058006599)) (node (lf 13429788191944845590604) (lf 115455969345548) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3375457))) (node (node (node (lf 1105927) (lf 900809546141335580) (lf 1105927) (lf 1105927)) (node (lf 127005875364007) (lf 1135019264605519912) (lf 127005875364007) (lf 127005875364007)) (node (lf 647241) (lf 1004418178912763974) (lf 647241) (lf 647241)) (node (lf 17248886969) (lf 990883183660941348) (lf 17248886969) (lf 17248886969))) (node (node (lf 11745239183) (lf 981894680869027912) (lf 11745239183) (lf 11745239183)) (node (lf 64325255864371) (lf 8855337980866691924032) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510733439179) (lf 74774038741000) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227907) (lf 7305739406784581795878) (lf 3227907) (lf 3227907))) (node (node (lf 10268893331) (lf 7084252369413516525592) (lf 10268893331) (lf 10268893331)) (node (lf 67623924949035) (lf 1004423672310235144) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315693605) (lf 91262015537164) (lf 7315693605) (lf 7315693605)) (node (lf 3424565) (lf 9003056040948131495986) (lf 3424565) (lf 3424565))) (node (node (lf 14832378013) (lf 918820090991149084) (lf 14832378013) (lf 14832378013)) (node (lf 118211393151111) (lf 122609640030244) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911023) (lf 909808493555646484) (lf 16040911023) (lf 16040911023)) (lf 3178861))) (node (node (node (lf 1122313) (lf 131952334995496) (lf 1122313) (lf 1122313)) (node (lf 10920724715757726105608) (lf 7084369478396991160372) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 63227757748243) (lf 1099000918718709842) (lf 63227757748243) (lf 63227757748243)) (node (lf 16846315707) (lf 990889780730806308) (lf 16846315707) (lf 16846315707))) (node (node (lf 87970662170760) (lf 7526956208386795044880) (lf 87970662170760) (lf 87970662170760)) (node (lf 16443154611) (lf 7896134315027861192776) (lf 16443154611) (lf 16443154611)) (node (lf 68725718605853) (lf 1044909887320309768) (lf 68725718605853) (lf 68725718605853)) (node (lf 3293449) (lf 1044926380263669798) (lf 3293449) (lf 3293449))) (node (node (lf 48932092846089) (lf 1134990677302902808) (lf 48932092846089) (lf 48932092846089)) (node (lf 2072757) (lf 122608834625548) (lf 2072757) (lf 2072757)) (node (lf 16577781959) (lf 990883183660941324) (lf 16577781959) (lf 16577781959)) (node (lf 3522881) (lf 101162318233656) (lf 3522881) (lf 3522881))) (node (node (lf 1564827) (lf 7379535384781250838556) (lf 1564827) (lf 1564827)) (node (lf 7047028745) (lf 1004411579695415334) (lf 7047028745) (lf 7047028745)) (node (lf 7718199347) (lf 828743699055067156) (lf 7718199347) (lf 7718199347)) (lf 3449251))) (node (node (node (lf 110510650499205) (lf 864790095440904244) (lf 110510650499205) (lf 110510650499205)) (node (lf 1581231) (lf 8043699249423435006004) (lf 1581231) (lf 1581231)) (node (lf 16443400341) (lf 74769206706184) (lf 16443400341) (lf 16443400341)) (node (lf 1153060609606975708) (lf 1098987168514752548) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14161436819) (lf 7379508356586416799760) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669491) (lf 9298122895628379537484) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827031) (lf 9002839845076273135624) (lf 1827031) (lf 1827031)) (node (lf 3424537) (lf 111056580591658) (lf 3424537) (lf 3424537))) (node (node (lf 828750302635278472) (lf 7527091320773662916632) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953526433) (lf 1004393986301149204) (lf 12953526433) (lf 12953526433)) (node (lf 16175145161) (lf 945857082320945164) (lf 16175145161) (lf 16175145161)) (node (lf 3244369) (lf 1098987168515063878) (lf 3244369) (lf 3244369))) (node (node (lf 270353) (lf 8855364982673246896156) (lf 270353) (lf 270353)) (node (lf 129206375243915) (lf 111063492804650) (lf 129206375243915) (lf 129206375243915)) (node (lf 13724936101522781798452) (lf 828743701202665492) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 734172510832263184))))) (node (node (node (node (node (lf 90119) (lf 837759150552727568) (lf 90119) (lf 90119)) (node (lf 12953329817) (lf 900815587817930792) (lf 12953329817) (lf 12953329817)) (node (lf 1053955576194228362) (lf 12818677802) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16980549875) (lf 7453376399873705295892) (lf 16980549875) (lf 16980549875))) (node (node (lf 900799099506311300) (lf 963869287243235380) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1581201) (lf 7379535399074901999670) (lf 1581201) (lf 1581201)) (node (lf 134155184259220) (lf 891787497707765768) (lf 134155184259220) (lf 134155184259220)) (node (lf 2105583) (lf 1098989367538040868) (lf 2105583) (lf 2105583))) (node (node (lf 15944596496389) (lf 7527091316375616405520) (lf 15944596496389) (lf 15944596496389)) (node (lf 9076653869361651925158) (lf 8855401038958056620110) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1056857) (lf 891787500258377736) (lf 1056857) (lf 1056857)) (node (lf 3522845) (lf 1098993765584617514) (lf 3522845) (lf 3522845))) (node (node (lf 3959660571) (lf 7600896311467144855576) (lf 3959660571) (lf 3959660571)) (node (lf 614467) (lf 828743699524943892) (lf 614467) (lf 614467)) (node (lf 8255266859) (lf 1098979471933243404) (lf 8255266859) (lf 8255266859)) (node (lf 3293523) (lf 990902975944425546) (lf 3293523) (lf 3293523)))) (node (node (node (lf 729663413244969092) (lf 927831143637172248) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1368103) (lf 1080969471201902632) (lf 1368103) (lf 1368103)) (node (lf 5302214727) (lf 1099000916571226162) (lf 5302214727) (lf 5302214727)) (node (lf 16577880279) (lf 9003001981259928535060) (lf 16577880279) (lf 16577880279))) (node (node (lf 9887797105876965343236) (lf 1135009371618508858) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 133602810945683) (lf 7600959380553625829434) (lf 133602810945683) (lf 133602810945683)) (node (lf 5973401625) (lf 666607518889443336) (lf 5973401625) (lf 5973401625)) (node (lf 8658067521) (lf 828753594659717158) (lf 8658067521) (lf 8658067521))) (node (node (lf 12147990677) (lf 8043699229632225706000) (lf 12147990677) (lf 12147990677)) (node (lf 101717107974297) (lf 1004400582565707784) (lf 101717107974297) (lf 101717107974297)) (node (lf 1925351) (lf 81366679191564) (lf 1925351) (lf 1925351)) (node (lf 3260715) (lf 909824987169898546) (lf 3260715) (lf 3260715))) (node (node (lf 51129237069837) (lf 8855355973274968883224) (lf 51129237069837) (lf 51129237069837)) (node (lf 56630687883271) (lf 12818137124) (lf 56630687883271) (lf 56630687883271)) (node (lf 7584210991) (lf 1044956066809085964) (lf 7584210991) (lf 7584210991)) (lf 3162467))) (node (node (node (lf 79187223900077411688054791) (lf 1134996726765027356) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 8486322024707295297670) (lf 1135026961187029032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 630857) (lf 1099000917913403462) (lf 630857) (lf 630857)) (node (lf 140753999036600) (lf 101158828195876) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 13892706439) (lf 1135017065582231619) (lf 13892706439) (lf 13892706439)) (node (lf 64325255864357) (lf 8855355995265201438784) (lf 64325255864357) (lf 64325255864357)) (node (lf 138003407855771) (lf 747672310840082440) (lf 138003407855771) (lf 138003407855771)) (node (lf 3318163) (lf 9002839861568947552294) (lf 3318163) (lf 3318163))) (node (node (lf 14429642899) (lf 8043483061248158040088) (lf 14429642899) (lf 14429642899)) (node (lf 16845856947) (lf 1098983321566609416) (lf 16845856947) (lf 16845856947)) (node (lf 1892455) (lf 115454224138252) (lf 1892455) (lf 1892455)) (node (lf 3522871) (lf 891813888537444408) (lf 3522871) (lf 3522871))) (node (node (lf 221207) (lf 6641611578635998052380) (lf 221207) (lf 221207)) (node (lf 1035945575462789254) (lf 127556167467044) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7584194665) (lf 81371108507668) (lf 7584194665) (lf 7584194665)) (lf 3342701))) (node (node (node (lf 40134926016521) (lf 864786796906020910) (lf 40134926016521) (lf 40134926016521)) (node (lf 58827831894059) (lf 7527109350565335220276) (lf 58827831894059) (lf 58827831894059)) (node (lf 16309215443) (lf 12818677848) (lf 16309215443) (lf 16309215443)) (node (lf 2072701) (lf 101160975794212) (lf 2072701) (lf 2072701))) (node (node (lf 5570256915) (lf 7600761199080276983824) (lf 5570256915) (lf 5570256915)) (node (lf 16443154581) (lf 8855401035659521736776) (lf 16443154581) (lf 16443154581)) (node (lf 14832853197) (lf 801715506368626696) (lf 14832853197) (lf 14832853197)) (node (lf 3260685) (lf 1098976173398310954) (lf 3260685) (lf 3260685))) (node (node (lf 84628054252200188107194376) (lf 9297942723055982067736) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516151) (lf 14965997580) (lf 516151) (lf 516151)) (node (lf 62129453998121) (lf 111055640805388) (lf 62129453998121) (lf 62129453998121)) (node (lf 3260743) (lf 1044936275868319800) (lf 3260743) (lf 3260743))) (node (node (lf 1564815) (lf 7527172387765978988572) (lf 1564815) (lf 1564815)) (node (lf 128106595147913) (lf 122606687289382) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577880243) (lf 1098959680723828756) (lf 16577880243) (lf 16577880243)) (lf 3416479)))) (node (node (node (node (lf 286739) (lf 963859940119330832) (lf 286739) (lf 286739)) (node (lf 319523) (lf 918833285130780712) (lf 319523) (lf 319523)) (node (lf 7315497035) (lf 891817741525762098) (lf 7315497035) (lf 7315497035)) (node (lf 2007269) (lf 9002902902068126203924) (lf 2007269) (lf 2007269))) (node (node (lf 1138699) (lf 864791194952532022) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 8855301946572114755638) (lf 1466419) (lf 1466419)) (node (lf 48934106587159) (lf 74774038544392) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056431) (lf 1098993765584617508) (lf 2056431) (lf 2056431))) (node (node (lf 10182836929063844724740) (lf 7379562399781945344016) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1515577) (lf 9298239996915272777818) (lf 1515577) (lf 1515577)) (node (lf 942181) (lf 990866690986934280) (lf 942181) (lf 942181)) (node (lf 3522847) (lf 7305739413381651562546) (lf 3522847) (lf 3522847))) (node (node (lf 10537361555) (lf 7600923333064909127704) (lf 10537361555) (lf 10537361555)) (node (lf 1876169) (lf 909832138022010900) (lf 1876169) (lf 1876169)) (node (lf 137454927306954) (lf 108858899480588) (lf 137454927306954) (lf 137454927306954)) (node (lf 3293529) (lf 1044956066809086040) (lf 3293529) (lf 3293529)))) (node (node (node (lf 2483101701) (lf 89620666974236) (lf 2483101701) (lf 2483101701)) (node (lf 56628540153895) (lf 981894675969933352) (lf 56628540153895) (lf 56628540153895)) (node (lf 131405532717199) (lf 105015709204536) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577650871) (lf 91262283989028) (lf 16577650871) (lf 16577650871))) (node (node (lf 1171471) (lf 963875884313002048) (lf 1171471) (lf 1171471)) (node (lf 8929061901273753084066) (lf 9298059835337991585850) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1794139) (lf 801715503818375176) (lf 1794139) (lf 1794139)) (node (lf 2105597) (lf 1098969576328478758) (lf 2105597) (lf 2105597))) (node (node (lf 1677910023) (lf 8043708236831480463376) (lf 1677910023) (lf 1677910023)) (node (lf 12416639129) (lf 909832137216704520) (lf 12416639129) (lf 12416639129)) (node (lf 1990819) (lf 909808493555515404) (lf 1990819) (lf 1990819)) (node (lf 3408175) (lf 990889780731117618) (lf 3408175) (lf 3408175))) (node (node (lf 10478164982626875818004) (lf 9298086838244058185752) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 98531217821732469624815622) (lf 105015708942372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175194347) (lf 1099005860212703244) (lf 16175194347) (lf 16175194347)) (lf 3309923))) (node (node (node (lf 13355786375) (lf 102265520603176) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174537) (lf 7379562416274619760686) (lf 31338833174537) (lf 31338833174537)) (node (lf 925769) (lf 1098989372571549770) (lf 925769) (lf 925769)) (node (lf 8389615675) (lf 127550328487972) (lf 8389615675) (lf 8389615675))) (node (node (lf 1140973581) (lf 963883580894396494) (lf 1140973581) (lf 1140973581)) (node (lf 11363716797751741530148) (lf 8855401031261475225664) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9224371956933029675162) (lf 9002758780282980319240) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3408135) (lf 9002956955159259398182) (lf 3408135) (lf 3408135))) (node (node (lf 7896026202252887867526) (lf 864774695634141208) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1532085) (lf 12818087948) (lf 1532085) (lf 1532085)) (node (lf 6912794663) (lf 7248052236) (lf 6912794663) (lf 6912794663)) (node (lf 3506491) (lf 909828287046959160) (lf 3506491) (lf 3506491))) (node (node (lf 1319067) (lf 7084360458003596869660) (lf 1319067) (lf 1319067)) (node (lf 7047028807) (lf 134155384815652) (lf 7047028807) (lf 7047028807)) (node (lf 140753663541480) (lf 6789149498030877360148) (lf 140753663541480) (lf 140753663541480)) (lf 3178869))) (node (node (node (lf 79791760605864921497911300) (lf 927837191689322542) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 7600959377255090946100) (lf 1433647) (lf 1433647)) (node (lf 133605361344659) (lf 1044957723861254236) (lf 133605361344659) (lf 133605361344659)) (node (lf 14020102025499227619420) (lf 1098979471933243428) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10403094675) (lf 900799095143464976) (lf 10403094675) (lf 10403094675)) (node (lf 65424633258007) (lf 9298239987019668127816) (lf 65424633258007) (lf 65424633258007)) (node (lf 121510733389981) (lf 9002812823478508863496) (lf 121510733389981) (lf 121510733389981)) (node (lf 3424531) (lf 101160975794218) (lf 3424531) (lf 3424531))) (node (node (lf 88520954912905) (lf 7527082313574408159256) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564855) (lf 12818677772) (lf 1564855) (lf 1564855)) (node (lf 13282128667113555558440) (lf 828760191729549324) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3162443) (lf 9002920943954426413126) (lf 3162443) (lf 3162443))) (node (node (lf 2214830097) (lf 8855337961075482624028) (lf 2214830097) (lf 2214830097)) (node (lf 99740291179273090748661770) (lf 105014501408806) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224480056519836713138) (lf 7748434233061047418900) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3408255)))) (node (node (node (node (lf 1204357) (lf 89620398538776) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 918834384642424872) (lf 1466531) (lf 1466531)) (node (lf 59928551710733) (lf 1004418177570586674) (lf 59928551710733) (lf 59928551710733)) (node (lf 2023543) (lf 9002920916466635718676) (lf 2023543) (lf 2023543))) (node (node (lf 5033517067) (lf 963870386754863158) (lf 5033517067) (lf 5033517067)) (node (lf 32439284424723) (lf 8855337975369133785142) (lf 32439284424723) (lf 32439284424723)) (node (lf 135804116164807) (lf 666607514460258312) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023647) (lf 134148203937828) (lf 2023647) (lf 2023647))) (node (node (lf 10537312403) (lf 7527172381168909221904) (lf 10537312403) (lf 10537312403)) (node (lf 35737953558569) (lf 1004384089891045384) (lf 35737953558569) (lf 35737953558569)) (node (lf 843811) (lf 8560280116893024223240) (lf 843811) (lf 843811)) (node (lf 3260709) (lf 828760195219259442) (lf 3260709) (lf 3260709))) (node (node (lf 14698111123) (lf 7600959361861928157208) (lf 14698111123) (lf 14698111123)) (node (lf 1876101) (lf 122605479329812) (lf 1876101) (lf 1876101)) (node (lf 13429788193594314408036) (lf 1044946171204288524) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3490139) (lf 134148204101720) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10000343173) (lf 837759151358033948) (lf 10000343173) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 963882476215304232) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1071978770998018190) (lf 122607895412792) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 17248985321) (lf 909818389160312868) (lf 17248985321) (lf 17248985321))) (node (node (lf 5301985295) (lf 918844286085726280) (lf 5301985295) (lf 5301985295)) (node (lf 1482805) (lf 7600959383852160712768) (lf 1482805) (lf 1482805)) (node (lf 12765561280206010400794) (lf 74772696563720) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3162371) (lf 8560090982201348735014) (lf 3162371) (lf 3162371))) (node (node (lf 3691175943) (lf 9298140877041540218896) (lf 3691175943) (lf 3691175943)) (node (lf 864792845495992472) (lf 105012487979016) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 7852597349) (lf 1044916484389896204) (lf 7852597349) (lf 7852597349)) (node (lf 3277107) (lf 990889781804892210) (lf 3277107) (lf 3277107))) (node (node (lf 10537361557) (lf 9298239960631389061144) (lf 10537361557) (lf 10537361557)) (node (lf 127008023060679) (lf 111063492804644) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943823) (lf 801722100888141844) (lf 16040943823) (lf 16040943823)) (lf 3228009))) (node (node (node (lf 13355901063) (lf 113260637044776) (lf 13355901063) (lf 13355901063)) (node (lf 57728185999397) (lf 8043699246124900122670) (lf 57728185999397) (lf 57728185999397)) (node (lf 1728595) (lf 1004423677276291154) (lf 1728595) (lf 1728595)) (node (lf 16980599003) (lf 891810587452260388) (lf 16980599003) (lf 16980599003))) (node (node (lf 10035172900632860393480) (lf 1135024764781297750) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 101716973740181) (lf 8043699260418551283784) (lf 101716973740181) (lf 101716973740181)) (node (lf 6241869901) (lf 909801896485928968) (lf 6241869901) (lf 6241869901)) (node (lf 3211529) (lf 8560280133385698639910) (lf 3211529) (lf 3211529))) (node (node (lf 31337759285257) (lf 963853888912687128) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581213) (lf 105015306240012) (lf 1581213) (lf 1581213)) (node (lf 15638257831) (lf 891803990382395404) (lf 15638257831) (lf 15638257831)) (node (lf 3408193) (lf 945857084065988664) (lf 3408193) (lf 3408193))) (node (node (lf 1826977) (lf 8855247889082935050268) (lf 1826977) (lf 1826977)) (node (lf 57729259986953) (lf 1004400584578973734) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852679219) (lf 747678909252026388) (lf 7852679219) (lf 7852679219)) (lf 3342709))) (node (node (node (lf 110510650499207) (lf 1135002774548742190) (lf 110510650499207) (lf 110510650499207)) (node (lf 11745419407) (lf 9298059832039456702516) (lf 11745419407) (lf 11745419407)) (node (lf 14832787605) (lf 134153237332076) (lf 14832787605) (lf 14832787605)) (node (lf 17249050869) (lf 990900775847247908) (lf 17249050869) (lf 17249050869))) (node (node (lf 14161207443) (lf 1134986279256391696) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 9298086866831360507980) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353181) (lf 8117396129536604045320) (lf 16980353181) (lf 16980353181)) (node (lf 3293461) (lf 909835981346619434) (lf 3293461) (lf 3293461))) (node (node (lf 720660063086346376) (lf 9297969744653746339864) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11806492703664705568800) (lf 105013292859412) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638257865) (lf 1098976173398310924) (lf 15638257865) (lf 15638257865)) (node (lf 3293515) (lf 1098987168514900038) (lf 3293515) (lf 3293515))) (node (node (lf 4362346521) (lf 8043699236229295472668) (lf 4362346521) (lf 4362346521)) (node (lf 113813212455051) (lf 105015708942378) (lf 113813212455051) (lf 113813212455051)) (node (lf 13724936101522781798452) (lf 9002812830075578630164) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 98966985793588)))) (node (node (node (node (lf 1335431) (lf 837759151089598488) (lf 1335431) (lf 1335431)) (node (lf 10773348927599102173218) (lf 927843783054671912) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 59929625468941) (lf 1004423675128807474) (lf 59929625468941) (lf 59929625468941)) (node (lf 2023667) (lf 81371108933652) (lf 2023667) (lf 2023667))) (node (node (lf 15944059559947) (lf 864793393975787578) (lf 15944059559947) (lf 15944059559947)) (node (lf 92487031319406406267060242) (lf 9298122883533751631926) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1108007568553951382) (lf 7453151213295266594824) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445859000902036996286) (lf 127550597431332) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537345173) (lf 8855337954478412857360) (lf 10537345173) (lf 10537345173)) (node (lf 35737953542169) (lf 1004393985495842824) (lf 35737953542169) (lf 35737953542169)) (node (lf 1892581) (lf 9003056017858387312648) (lf 1892581) (lf 1892581)) (node (lf 3424553) (lf 8117459203021131530290) (lf 3424553) (lf 3424553))) (node (node (lf 8043618171440365453450) (lf 9298059816646293913624) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 56630151028807) (lf 122605479493652) (lf 56630151028807) (lf 56630151028807)) (node (lf 13429788193594314358860) (lf 120952453791756) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3408225))) (node (node (node (lf 1006706695) (lf 900805692213452828) (lf 1006706695) (lf 1006706695)) (node (lf 819750800901554310) (lf 1080977167783411752) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7583948873) (lf 122608834773062) (lf 7583948873) (lf 7583948873)) (node (lf 140753999134952) (lf 1044926379994693668) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 13892722831) (lf 1080973869248479267) (lf 13892722831) (lf 13892722831)) (node (lf 29140480991253) (lf 9298059838636526469184) (lf 29140480991253) (lf 29140480991253)) (node (lf 138003542139083) (lf 1098953083654012936) (lf 138003542139083) (lf 138003542139083)) (node (lf 3252619) (lf 828753596807315494) (lf 3252619) (lf 3252619))) (node (node (lf 10268893319) (lf 7379400274593406222360) (lf 10268893319) (lf 10268893319)) (node (lf 11584834533905444192282) (lf 1044940126038065160) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7852564517) (lf 2818867212) (lf 7852564517) (lf 7852564517)) (node (lf 3408183) (lf 1098976173398786098) (lf 3408183) (lf 3408183))) (node (node (lf 14832345237) (lf 927827290380107804) (lf 14832345237) (lf 14832345237)) (node (lf 127007486173319) (lf 12818513956) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040714415) (lf 945837291111481364) (lf 16040714415) (lf 16040714415)) (lf 3195245))) (node (node (node (lf 22541129293831) (lf 138549404860456) (lf 22541129293831) (lf 22541129293831)) (node (lf 10920940896786378440740) (lf 7527091336166825705524) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 12470512453668972421186) (lf 120959097602136) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846250203) (lf 1044932977064558628) (lf 16846250203) (lf 16846250203))) (node (node (lf 1204243) (lf 8855121781696298680336) (lf 1204243) (lf 1204243)) (node (lf 134702322573461) (lf 8043708267617806041160) (lf 134702322573461) (lf 134702322573461)) (node (lf 8389369933) (lf 1098953083654062088) (lf 8389369933) (lf 8389369933)) (node (lf 3326217) (lf 9003056034351061729318) (lf 3326217) (lf 3326217))) (node (node (lf 84626873552489231146975240) (lf 6862972505321892069400) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 2072733) (lf 122609103093772) (lf 2072733) (lf 2072733)) (node (lf 16577781927) (lf 1044926379994693644) (lf 16577781927) (lf 16577781927)) (node (lf 3547567) (lf 1098979471933505592) (lf 3547567) (lf 3547567))) (node (node (lf 1826971) (lf 7379562406379015110684) (lf 1826971) (lf 1826971)) (node (lf 57730333745161) (lf 1004413778718703654) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577896691) (lf 891794094777778196) (lf 16577896691) (lf 16577896691)) (lf 3187075))) (node (node (node (lf 110511187370117) (lf 900818892459933748) (lf 110511187370117) (lf 110511187370117)) (node (lf 1433745) (lf 8855355988668131672116) (lf 1433745) (lf 1433745)) (node (lf 2007261) (lf 747672307484426248) (lf 2007261) (lf 2007261)) (node (lf 1007735) (lf 945866977925742628) (lf 1007735) (lf 1007735))) (node (node (lf 7748434236364146507923) (lf 7527082309176361648144) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 8855419052257054507084) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827023) (lf 7453376393276635529224) (lf 1827023) (lf 1827023)) (node (lf 3490073) (lf 990902974870536234) (lf 3490073) (lf 3490073))) (node (node (lf 828750302635262088) (lf 7600878297068635340824) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 17248559289) (lf 105013292908564) (lf 17248559289) (lf 17248559289)) (node (lf 1080992019110461640) (lf 101160975794188) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3162451) (lf 945866979670638666) (lf 3162451) (lf 3162451))) (node (node (lf 532513) (lf 8043744272225569259548) (lf 532513) (lf 532513)) (node (lf 129207314800843) (lf 122609640030250) (lf 129207314800843) (lf 129207314800843)) (node (lf 1675407238955302964) (lf 8117396136133673811988) (lf 1675407238955302964) (lf 1675407238955302964)) (lf 89619861667856))))) (node (node (node (node (node (lf 155655) (lf 864780748316999696) (lf 155655) (lf 155655)) (node (lf 864779649611399312) (lf 819754091852234792) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1053962173263995018) (lf 14966161450) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16980549861) (lf 7748524305053594992660) (lf 16980549861) (lf 16980549861))) (node (node (lf 900803497552822404) (lf 981883685752750132) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1974465) (lf 7379562420672666271798) (lf 1974465) (lf 1974465)) (node (lf 1761367) (lf 74772696367112) (lf 1761367) (lf 1761367)) (node (lf 2105567) (lf 115454627168292) (lf 2105567) (lf 2105567))) (node (node (lf 29139004497941) (lf 7600878292670588829712) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925142) (lf 8855419053356566134862) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585337443753328672) (lf 9002902895471056437256) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3359007) (lf 120952453791786) (lf 3359007) (lf 3359007))) (node (node (lf 6107144219) (lf 8855274908481676066840) (lf 6107144219) (lf 6107144219)) (node (lf 680003) (lf 1004403881905946644) (lf 680003) (lf 680003)) (node (lf 7181262891) (lf 945864778902454284) (lf 7181262891) (lf 7181262891)) (node (lf 3342675) (lf 1098989367538319434) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1089541) (lf 981874339165716504) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 918844280247222312) (lf 30239724216359) (lf 30239724216359)) (node (lf 5302181903) (lf 1004411580903374904) (lf 5302181903) (lf 5302181903)) (node (lf 16577880247) (lf 1044916484659019796) (lf 16577880247) (lf 16577880247))) (node (node (lf 9887797112474236461066) (lf 900825489529700416) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 102816619585683) (lf 7896107285733515526202) (lf 102816619585683) (lf 102816619585683)) (node (lf 48934106505241) (lf 9002677715489687502856) (lf 48934106505241) (lf 48934106505241)) (node (lf 1056881) (lf 909818389160345638) (lf 1056881) (lf 1056881))) (node (node (lf 12147925125) (lf 8855355968876922372112) (lf 12147925125) (lf 12147925125)) (node (lf 12416639157) (lf 860288693024784392) (lf 12416639157) (lf 12416639157)) (node (lf 1990887) (lf 801722100888010764) (lf 1990887) (lf 1990887)) (node (lf 3309867) (lf 9002920932959310135346) (lf 3309867) (lf 3309867))) (node (node (lf 18143888187405) (lf 9298077831044803428376) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821735768226848834) (lf 14965620772) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449960495) (lf 120953527566348) (lf 7449960495) (lf 7449960495)) (lf 3195235))) (node (node (node (lf 9597689991) (lf 95668450738216) (lf 9597689991) (lf 9597689991)) (node (lf 31338833174565) (lf 1135039055815114792) (lf 31338833174565) (lf 31338833174565)) (node (lf 7583932489) (lf 1004418179181199434) (lf 7583932489) (lf 7583932489)) (node (lf 140753864818872) (lf 108856349114404) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 13892968591) (lf 927853684363739212) (lf 13892968591) (lf 13892968591)) (node (lf 64325255864341) (lf 9298077853035035983936) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003407790235) (lf 8117315064743311228936) (lf 138003407790235) (lf 138003407790235)) (node (lf 3326211) (lf 891803992932794406) (lf 3326211) (lf 3326211))) (node (node (lf 12282159239) (lf 9297861658262689251352) (lf 12282159239) (lf 12282159239)) (node (lf 16845856923) (lf 1099000913752653832) (lf 16845856923) (lf 16845856923)) (node (lf 7047274567) (lf 5905874956) (lf 7047274567) (lf 7047274567)) (node (lf 3277113) (lf 9002902921859335503928) (lf 3277113) (lf 3277113))) (node (node (lf 221199) (lf 7379481341585722294300) (lf 221199) (lf 221199)) (node (lf 1035945575865442438) (lf 12818677796) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 13577380161132323242088) (lf 1098959680723779604) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3285391))) (node (node (node (lf 40134926082057) (lf 900815593925050414) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994736874783047434250) (lf 7379562419573154644020) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14430134419) (lf 14966161496) (lf 14430134419) (lf 14430134419)) (node (lf 68727732084845) (lf 990893079265738788) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5570453523) (lf 8043483056850111528976) (lf 5570453523) (lf 5570453523)) (node (lf 1098979476296319124) (lf 9298122893429356281928) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16980353243) (lf 8117369107938839773192) (lf 16980353243) (lf 16980353243)) (node (lf 3293453) (lf 891813885987192874) (lf 3293453) (lf 3293453))) (node (node (lf 84122774184073) (lf 6715425574329711493144) (lf 84122774184073) (lf 84122774184073)) (node (lf 516143) (lf 120959097602060) (lf 516143) (lf 516143)) (node (lf 13282160193960349040712) (lf 5905924108) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3293511) (lf 9003056044246666379320) (lf 3293511) (lf 3293511))) (node (node (lf 1826959) (lf 7600959364060951412764) (lf 1826959) (lf 1826959)) (node (lf 15638012041) (lf 990896932522786854) (lf 15638012041) (lf 15638012041)) (node (lf 16846315731) (lf 6789203541226405904404) (lf 16846315731) (lf 16846315731)) (lf 3539325)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080953530431176720) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 352291) (lf 1080962874132037672) (lf 352291) (lf 352291)) (node (lf 5167996941) (lf 1004411580500721714) (lf 5167996941) (lf 5167996941)) (node (lf 16443547829) (lf 7748542319452104507412) (lf 16443547829) (lf 16443547829))) (node (node (lf 2885787659) (lf 900819991971561526) (lf 2885787659) (lf 2885787659)) (node (lf 32439284441139) (lf 7527172402059630149686) (lf 32439284441139) (lf 32439284441139)) (node (lf 12617969311018801217558) (lf 1098953083653816328) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2056415) (lf 120952453791780) (lf 2056415) (lf 2056415))) (node (node (lf 10182836931262867980292) (lf 7527136352371890192400) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737953558581) (lf 122610311200831) (lf 35737953558581) (lf 35737953558581)) (node (lf 876647) (lf 1044909887320686600) (lf 876647) (lf 876647)) (node (lf 3178789) (lf 828760193877082162) (lf 3178789) (lf 3178789))) (node (node (lf 10537361547) (lf 7896071238244798824472) (lf 10537361547) (lf 10537361547)) (node (lf 1646725) (lf 1004413777510744084) (lf 1646725) (lf 1646725)) (node (lf 68727060930667) (lf 1098987168514752524) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359067) (lf 120953527566424) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1409392645) (lf 783715955829489692) (lf 1409392645) (lf 1409392645)) (node (lf 56627600613383) (lf 1080973869248479272) (lf 56627600613383) (lf 56627600613383)) (node (lf 1071978770998051014) (lf 122607895248952) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577896681) (lf 801731996492808228) (lf 16577896681) (lf 16577896681))) (node (node (lf 3154255887) (lf 981890282822516800) (lf 3154255887) (lf 3154255887)) (node (lf 8929043885775664726162) (lf 7896125300132025040954) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51133398278219) (lf 828737101985251336) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249050865) (lf 6789203551122010554406) (lf 17249050865) (lf 17249050865))) (node (node (lf 3691192343) (lf 8855364976076177129488) (lf 3691192343) (lf 3691192343)) (node (lf 12953526453) (lf 1004413776705437704) (lf 12953526453) (lf 12953526453)) (node (lf 1089999768121016482) (lf 945837291111350284) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3457327) (lf 1044932977064869938) (lf 3457327) (lf 3457327))) (node (node (lf 10478164982626875817996) (lf 8855401009271242670104) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 118211393167559) (lf 122607894986788) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175194343) (lf 134148204101644) (lf 16175194343) (lf 16175194343)) (lf 3342691))) (node (node (node (lf 11208351879) (lf 105564055535656) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999399) (lf 7600959373956556062766) (lf 57728185999399) (lf 57728185999399)) (node (lf 598033) (lf 1099000918181838922) (lf 598033) (lf 598033)) (node (lf 8255135803) (lf 7248101412) (lf 8255135803) (lf 8255135803))) (node (node (lf 18143082815497) (lf 1080977171206242382) (lf 18143082815497) (lf 18143082815497)) (node (lf 11363716797751741530132) (lf 9298239982621621616704) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9224371956933029609626) (lf 801715503818424328) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3457287) (lf 1044926379995103270) (lf 3457287) (lf 3457287))) (node (node (lf 1253401) (lf 900803493189976088) (lf 1253401) (lf 1253401)) (node (lf 1532061) (lf 105014500835340) (lf 1532061) (lf 1532061)) (node (lf 16040927463) (lf 134148203511820) (lf 16040927463) (lf 16040927463)) (node (lf 3522875) (lf 945857082723811384) (lf 3522875) (lf 3522875))) (node (node (lf 1319063) (lf 7379508363183486566428) (lf 1319063) (lf 1319063)) (node (lf 4899528713) (lf 105014500868134) (lf 4899528713) (lf 4899528713)) (node (lf 1990771) (lf 7748380189865518874644) (lf 1990771) (lf 1990771)) (lf 3228021))) (node (node (node (lf 79791760605869319544422404) (lf 963865988708352046) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11142328850567594852390) (lf 7896107282434980642868) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1089990970954113170) (lf 120959097733212) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 14020102025499227553884) (lf 909835981346619428) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 12013707411) (lf 918813493921382416) (lf 12013707411) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 7896134317226884448332) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 139103053766813) (lf 7305739390291907379208) (lf 139103053766813) (lf 139103053766813)) (node (lf 3178773) (lf 990893079265738794) (lf 3178773) (lf 3178773))) (node (node (lf 101715631349909) (lf 7600869289869380583448) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564847) (lf 14966161420) (lf 1564847) (lf 1564847)) (node (lf 13282160193960348811304) (lf 891810587452260364) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3195211) (lf 945864780647383110) (lf 3195211) (lf 3195211))) (node (node (lf 4362346525) (lf 9298059818845317169180) (lf 4362346525) (lf 4362346525)) (node (lf 99740291233316286277107722) (lf 122606687453222) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 2007157) (lf 801722103438393364) (lf 2007157) (lf 2007157)) (lf 3473791)))) (node (node (node (node (lf 1335429) (lf 783715955561054232) (lf 1335429) (lf 1335429)) (node (lf 29139809902597) (lf 927841584031383592) (lf 29139809902597) (lf 29139809902597)) (node (lf 7315628109) (lf 105015306551346) (lf 7315628109) (lf 7315628109)) (node (lf 7986798647) (lf 945837292856688660) (lf 7986798647) (lf 7986798647))) (node (node (lf 13624270987) (lf 981884785264377910) (lf 13624270987) (lf 13624270987)) (node (lf 63225878470707) (lf 9298059833138968330294) (lf 63225878470707) (lf 63225878470707)) (node (lf 118211661586583) (lf 6567707497755597504520) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023615) (lf 1044956066809085988) (lf 2023615) (lf 2023615))) (node (node (lf 12147925139) (lf 7600959357463881646096) (lf 12147925139) (lf 12147925139)) (node (lf 35737953558553) (lf 105012487553032) (lf 35737953558553) (lf 35737953558553)) (node (lf 942187) (lf 990866692060708872) (lf 942187) (lf 942187)) (node (lf 3309861) (lf 9002839868166017318962) (lf 3309861) (lf 3309861))) (node (node (lf 12550627467) (lf 7896107267041817853976) (lf 12550627467) (lf 12550627467)) (node (lf 125358017413252) (lf 1004423673115541524) (lf 125358017413252) (lf 125358017413252)) (node (lf 13429734148749317144652) (lf 115454627168268) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3539291) (lf 1098999263142969436) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1122437) (lf 864780749122306076) (lf 1122437) (lf 1122437)) (node (lf 88859811120682653817520134) (lf 981896874993221672) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8781650092016033906830) (lf 1099000916973879352) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248985273) (lf 945847186716147748) (lf 17248985273) (lf 17248985273))) (node (node (lf 9731956875) (lf 927851485340483656) (lf 9731956875) (lf 9731956875)) (node (lf 31339638579237) (lf 7896107289032050409536) (lf 31339638579237) (lf 31339638579237)) (node (lf 12765696388745191374874) (lf 990866690986508296) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3187075) (lf 801732000385220646) (lf 3187075) (lf 3187075))) (node (node (lf 5838659591) (lf 6420169582758764707864) (lf 5838659591) (lf 5838659591)) (node (lf 1531963) (lf 122604674023432) (lf 1531963) (lf 1531963)) (node (lf 7047258149) (lf 81371108376588) (lf 7047258149) (lf 7047258149)) (node (lf 3309875) (lf 9003001997752602951730) (lf 3309875) (lf 3309875))) (node (node (lf 14832345243) (lf 810733698323644444) (lf 14832345243) (lf 14832345243)) (node (lf 118210990497927) (lf 122609103093796) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943791) (lf 828743699055018004) (lf 16040943791) (lf 16040943791)) (lf 3309929))) (node (node (node (lf 13356032135) (lf 117658683621416) (lf 13356032135) (lf 13356032135)) (node (lf 57727112224777) (lf 9298077843139431333934) (lf 57727112224777) (lf 57727112224777)) (node (lf 63228026216531) (lf 115461539594322) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980598971) (lf 945853783786012708) (lf 16980598971) (lf 16980598971))) (node (node (lf 9731956873) (lf 7084234350616960499728) (lf 9731956873) (lf 9731956873)) (node (lf 134702591025331) (lf 8855355999663247949896) (lf 134702591025331) (lf 134702591025331)) (node (lf 8389369947) (lf 74772696612872) (lf 8389369947) (lf 8389369947)) (node (lf 3227913) (lf 990883184735125542) (lf 3227913) (lf 3227913))) (node (node (lf 48929945329673) (lf 981868287690604568) (lf 48929945329673) (lf 48929945329673)) (node (lf 2072769) (lf 105015708942348) (lf 2072769) (lf 2072769)) (node (lf 16040911047) (lf 945847186716147724) (lf 16040911047) (lf 16040911047)) (node (lf 3440961) (lf 990893079266000952) (lf 3440961) (lf 3440961))) (node (node (lf 1269911) (lf 7379517370382741323804) (lf 1269911) (lf 1269911)) (node (lf 7047159881) (lf 860288695038050342) (lf 7047159881) (lf 7047159881)) (node (lf 7986896979) (lf 9002758786880050085908) (lf 7986896979) (lf 7986896979)) (lf 3252619))) (node (node (node (lf 110511187370119) (lf 819754099167117364) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040452263) (lf 7600977391653600460852) (lf 16040452263) (lf 16040452263)) (node (lf 2007251) (lf 134155384815724) (lf 2007251) (lf 2007251)) (node (lf 17249050845) (lf 1044943972181000228) (lf 17249050845) (lf 17249050845))) (node (node (lf 12013756563) (lf 7379481334988652527632) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 8043744298613848326220) (lf 101717107957927) (lf 101717107957927)) (node (lf 1135028616763637916) (lf 8560117987306438590472) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3326229) (lf 1098987168514752554) (lf 3326229) (lf 3326229))) (node (node (lf 828750302635278484) (lf 7084369463003828371480) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1441222253865320480) (lf 122605478903828) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16175145189) (lf 891813885987192844) (lf 16175145189) (lf 16175145189)) (node (lf 3342667) (lf 9003002008747719229510) (lf 3342667) (lf 3342667))) (node (node (lf 270361) (lf 8855355975473992138780) (lf 270361) (lf 270361)) (node (lf 129207314784459) (lf 122607894986794) (lf 129207314784459) (lf 129207314784459)) (node (lf 1675407238955417652) (lf 7305739396888977145876) (lf 1675407238955417652) (lf 1675407238955417652)) (lf 100066497421366)))) (node (node (node (node (lf 1204363) (lf 864780748853870616) (lf 1204363) (lf 1204363)) (node (lf 10773348921001831055364) (lf 900825483422728232) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14832738507) (lf 1044940128856637490) (lf 14832738507) (lf 14832738507)) (node (lf 2023655) (lf 1098959680724205588) (lf 2023655) (lf 2023655))) (node (node (lf 15944059559941) (lf 900822190994817082) (lf 15944059559941) (lf 15944059559941)) (node (lf 102816619602099) (lf 7379562422871689527354) (lf 102816619602099) (lf 102816619602099)) (node (lf 1108007568553853078) (lf 666607517547266056) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105473) (lf 1099005860212703268) (lf 2105473) (lf 2105473))) (node (node (lf 10268876933) (lf 9298059812248247402512) (lf 10268876933) (lf 10268876933)) (node (lf 31339638497305) (lf 105012487602184) (lf 31339638497305) (lf 31339638497305)) (node (lf 1925349) (lf 1098953083654602760) (lf 1925349) (lf 1925349)) (node (lf 3506473) (lf 8560181060790966075442) (lf 3506473) (lf 3506473))) (node (node (lf 1286173) (lf 7600977376260437671960) (lf 1286173) (lf 1286173)) (node (lf 43435608825863) (lf 1099000914557960212) (lf 43435608825863) (lf 43435608825863)) (node (lf 1957999) (lf 127550328864780) (lf 1957999) (lf 1957999)) (lf 3440993))) (node (node (node (lf 2617319431) (lf 918823944650850332) (lf 2617319431) (lf 2617319431)) (node (lf 1035927981531652258) (lf 1135020364117164072) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 925775) (lf 1004423676470984774) (lf 925775) (lf 925775)) (node (lf 1153056760913526968) (lf 91266713174052) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 11745222795) (lf 1080973872671359048) (lf 11745222795) (lf 11745222795)) (node (lf 64324987412517) (lf 7600977398250670227520) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510733373595) (lf 747672307753074696) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260675) (lf 8117396146029278461990) (lf 3260675) (lf 3260675))) (node (node (lf 12282175639) (lf 7526974227183351070744) (lf 12282175639) (lf 12282175639)) (node (lf 11585104751532957909018) (lf 105012488142856) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16443580645) (lf 97859890610188) (lf 16443580645) (lf 16443580645)) (node (lf 3424567) (lf 891813887195267128) (lf 3424567) (lf 3424567))) (node (node (lf 990879889489084564) (lf 981870486713860124) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1035945575865450695) (lf 14965997604) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 8855513644349823500462) (lf 81369766330388) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3244397))) (node (node (node (lf 22541666164743) (lf 810743601377476654) (lf 22541666164743) (lf 22541666164743)) (node (lf 10920940896786378440712) (lf 7600878312461798129716) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12470512451469747699730) (lf 122610311200856) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846250171) (lf 97863783039012) (lf 16846250171) (lf 16846250171))) (node (node (lf 3422724115) (lf 702640709391581200) (lf 3422724115) (lf 3422724115)) (node (lf 12416622741) (lf 8855365006862502707272) (lf 12416622741) (lf 12416622741)) (node (lf 6241755165) (lf 6789203534629336137736) (lf 6241755165) (lf 6241755165)) (node (lf 3178765) (lf 1098969576329019430) (lf 3178765) (lf 3178765))) (node (node (lf 84628054252200188107210772) (lf 7084333434206809341976) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1135012671697354908) (lf 115461539381260) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 15503777959) (lf 91266713174028) (lf 15503777959) (lf 15503777959)) (node (lf 3162439) (lf 8560280143281303289912) (lf 3162439) (lf 3162439))) (node (node (lf 1237135) (lf 7527136358968959959068) (lf 1237135) (lf 1237135)) (node (lf 12101532535098123534344) (lf 945860936248999974) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16846332147) (lf 909808493555695636) (lf 16846332147) (lf 16846332147)) (lf 3219847))) (node (node (node (lf 110511187435657) (lf 918833290969448500) (lf 110511187435657) (lf 110511187435657)) (node (lf 1974447) (lf 9298077846437966217268) (lf 1974447) (lf 1974447)) (node (lf 1810581) (lf 74769609359368) (lf 1810581) (lf 1810581)) (node (lf 14093889000144529899582) (lf 111056580591652) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 1220629) (lf 7600869285471334072336) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 9298140910026889052236) (lf 135802102669479) (lf 135802102669479)) (node (lf 761945) (lf 891787498916200456) (lf 761945) (lf 761945)) (node (lf 3375389) (lf 1044946171204288554) (lf 3375389) (lf 3375389))) (node (node (lf 1269787) (lf 8855256894083166552088) (lf 1269787) (lf 1269787)) (node (lf 2105537) (lf 122605478952980) (lf 2105537) (lf 2105537)) (node (lf 1925227) (lf 990893079265738764) (lf 1925227) (lf 1925227)) (node (lf 3195219) (lf 9002956974950468698186) (lf 3195219) (lf 3195219))) (node (node (lf 10805813401) (lf 8855419025868775440412) (lf 10805813401) (lf 10805813401)) (node (lf 120410416439435) (lf 12818513962) (lf 120410416439435) (lf 120410416439435)) (node (lf 16980549875) (lf 8560117993903508357140) (lf 16980549875) (lf 16980549875)) (lf 783715955024183312))))))
set_option maxRecDepth 524288 in
private def p29533 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a941ba5025811e1b2a811c53b0b06083c0478ff504ce3f1438750218baa037c0868299203f4054377501da00a1ab434e501b89fa13ec1e350198c6618ec34e501782ae043280ac7dd0e65404e101817d817a036a0bcc179039e05f2808c0fb08dd0bce1b282f29f370d847cd42418426015c13b8240a01f06440c78402a01b114421f89209fef0d843538ff71ffa402e3a9872b8fd61caa804c1d303ca036a803c79d0e031f9438050058ca6194429750038b1216fa800c21304813ec61098fb09fff061c25c4ffd8b4a089c139443389fa031c2194ffb8cb211a42664ff98eb21e863d187a09fef0d9418a8f9a83930d9411385a504e6072417a4fe9827e0814194817a9fbb193c0c5833e9e9f0dac32f8f498b5a1a72615c4f906d6198434e488180720e5a3efc5750c791efe2f580fb055d1e0e28d88810b351db6190831915111bce29b82208dab153402183ac8d83064c01246bd84921ae67d486b780da195e388803d8fbe1b52004c0090a823d62004c00919e61e0c35c8f491eb614c473282571f521c4c35e87bf0b0200f42e28594807b00246798e6504ae1e0c2988f5b1f521c5436086f30e1e1adc3be86b50d723d242a18f5d1afa02442c0820b070a30ac3358f5708e211fc7a78dfb0ba603847ee876d059200f40c384608c8f195c34e46438c8e1a0c3214783805a39923bcc6af0cf51ae63c1800919e6150c7ae85310a3e39947ad82571fee10146be842304ae3ea438886b90ef20f6c20d8fe89fef102c20f8f570cd617147d4850b1fd73fb43894fe981a217142294fdf84ae3ea23c1c00919e635f4014808d0a6239947ad82571f521c8638986bd0dc61b2a38dc66b083a166a365c0290836087e06880a48013150c7ae85230a421474616821f0032007c04680090a22145c28c85d30baa3d3c7878e651eb63bb46be80311fd21c3c35b871b0e4209a43c183371d7a0acc12582e9046e010c79f83e3078a125c24a830880133d6c732821f0a62082c00483850b021b2c1f18f3f081a17142a385971f4b146c440c7bb0fba1e92365c581081a1b2a004c5431eba14c47a48d7d0062002475e87830e421adc3878fe91fea0afc7874783843e3bb42c1820b011a0064291851d04ce09b41204009843e35f40188eed0b06150c105808d003e00647ae85310a46148428e854904963ea438786b70e361c843d282690a360cdc0048383070e08dc79f8f4f05d20f8c1e182b307ea3c3c15f847908360b9c440421f8a863d7429885230a3e3fac732820b1f4a00dc7ad80251fbe37ec0198ff71ff23af42a4821f0e1e1c5435b86c10f4a1f447f98f570f060e142c0851a9ff3150c7ae8feb0a4639947d28037004a3fdc7ef8dfb00663d6c10585310a3e14741208eed04da160c111870f0e2a1adc36087210fa2099c7f980951eae1e0e7a4841f0f053fde2e985d51e9e03ec7874ff38cd617ea3c1c783080d3f7e2a18f5d1fd639947d28523006e00940778f0f0baa14c47ad8fdf1fe60876105821c9fbf39947f585230a3a30b4617824b1d7a090413a8fde9feb082c01882229fe71c5436087d10bf619ac23f8f569fe316042cb4fa58a460b2415f8dfb1e1e00d47d24fef8b06165a7f5cfeb1cca00c46be4feb9fd6012c10f8ebc9fdb1f5c3df421f841a14c4732824b043d3fae732801b0076013479f8f5b0e1e1adc3d287210e36012c75e820d0a8e0e0c2a18f5d0a62148c290824b046e0ba477685830a36175478782b3066e09a40478d7c9fbf148c01a802501d605b406c80808f071e0c3e88fdf0bf619ac7ab4fe98a823d6410585310a46148428e8c2d185e3f8c7d482231bf6095c12582b5007203bc6798ebd05620abc025830104820d0c01280bf03d206e40b681288df318b40a583068d973d6c2a08f590a62147404683850b8a1b2c2cb877507d91b2e00c8423084a0f0c79f46c982da059c0f4403d821e043400781eb025a06bc37f87010d961b2438386f9039600f40b14fe78bd219841584fe581c2043a7f1c53d0592088a7f0c62d029612727efc4ad09763d3c1c385d301c211827eec20b08fa11c47ae8f4f059203841118fdb821e3f6638a8fd58f8e1bca3b6c53b0062082c1c284151faa3d7416482230e1e1c4c35b86bd0eda1b8c3df83ed1faf029422185969fab0e1423b847d1e9e3d5c25781a908260fbc0548fd38eda1f7436f4fd18c5e18d434e459d83521074055408b8caa1332044c08b002202222ccc55505fa014c121450b8b3a142c2cc4fcf9f9e05bc0944fcf81d607a40b4812888231604208859a9f9b14bc2df85df0d393f2e287856a81d703b407581e8886716f42194fab842a0b747d54fc989fa10ca3b3c7990ecd3f1e3ee876c8ebf1adc3af4fc58fba1c823b7c7610edd3f0e0a081e89f831b043c147b38d721eca39ac6c10e691d8635c87609f7f0fb436287268eeb1db43ee87ba8d8b1b143ba4fbd8fba1c6a391c7d70e453eee0a2814900493ee60a3814300493ede27c80bd0172009423584cd0996162c2024fb5827a04ec0124fb38caa06442664fb180ae090a7d7c4f907e210ca1bbc36106ed3eb616a80ef055d3eae07785e1055d3ea6105821e9f4f084c29382a904893e9607780249f47114448a4fa1889624727cfcf9d1f3e00a40168d209f3f3e74648803118f13e76015802f006631ea7cdc1fd06e9) (ReplayFast.packedGroup 6 0x43be2e7870aa1db00d480b8024a12f195484b50eb8ea2061c32581cb091a12da874c701035d439e8288fb107d1439609f8176a1c70ddc0d790e18e061d6286fc5c1051543763278ffe8d7f1cd435f50db831a063c012430186020aba86cc11d02ed435e2cd90d58dd21f12869c5e50d3943462b690cf8f661c42866c6b50e1e088a865c185035d43263498278a18f061432683409f8713ec7e1461b8c36146a862c6a521870ddc860c66f02331ebc3aa41118232044401244938f12124a85fc191212d42f609181bea1771ecc3de50b98cc213420c0c181035942de30c8139092542d609f8306a1671e3c37f50b18e0a1f9a302c6050cf542be0c584b8a15b07440ef8174a15704fc18450a980964002853c555200142960988162a1471a941bb50a18322133a84fc55f078942760ec80daa137061c26d90998c9612e284bc3f1099d404e03f9012a12b14ec849cffb21233fac2cd508f83fe04740df508d87ea026a845c3f12113066c33084cea10f0ebc21a8693093d42160f790838d520dda375c6eb0eb141b635583768f971d6c3e546fd8dfa1d6282fd0170109414e14280888b5716ac139504f8aaa416a818c64b096d409e0ef817aa0431ca43835017808e01240f44ff3822a00927f1c6c30dd93efe2d884349f6f00640404f4983fe41f23f8c5b10b991fbe1d7849e8fdb052c3168fe108ca0c2c07d82b08fd71a8c27085068fd303ec2f582b08fcb19b429c866e8fc702dc7db47df841e417a3eec36d20a51f6e10890208d7b00b435e47d98056405a2cec02f0b391f5e29c8ff28e3714e438d47d189f241b2329c6531e911f2604a8fbe8f8f0d9c82747a386c2409a3ccc20b20611e560198fe28de7082c379475d8c3e1f7a10dc20b043509c61b3827084d3083c134426b841e09aa133c20f04cd0e9e1c183a6875b0e0c1d642f586ca0bd211bc20d046d08d6106823484e70d9c13943ed870a0fb2178c36505e10bbe1b282ee84df0d9c137422184160882111c20b04450a76108829c8537084414d437586c20dd21b9c36106e5117e1c3845e87530e0c1d443ab87060eaa22ec38708b91b463ae86d08eb71d743ad474f8eba1d3a3a2c75d0e89072e3d181ca808b1e8c02247038f461c0a3a8c7a30f291bae3d186ea8dfb1e8c37e400f8ea2003a38cc7510e311ba63a886e88dbb1d4436e47398ea21ce2361c7990d851e363cc878c8dcf1e6437347858f321e12363c7c90d8d1cbe3e4872e81d31f6c074473b8fb61cea3c4c7db0f111dae3ed876a8f5f1f943f147918fca1e423a5c7e50e951e9e3f587a68d9f1fac367478f8fd61e3a3a4c7eb0e91186e3e3861a8f5b1f1c3e847478f8e1d1a3bdc7d70ef51dc63eb87708dc71f5c371470b8fba1c2a35ac7dd0d691df63ee877c8cff1fbc33f47ab8fe219fa3d4c7ed0cfd1e9e3f4867e8c371f6430d451b8f56146a3d2c7a90a351c363d3851a8e171e9428d47078f5e146a376c7ad0a35072e38581ca8da31c340e546cf8e0e072a074c6ed01d1011636880448d9b1b3402246c78d9e0112007c6c7001d1b0e361800e8d7f1afc00746bb8d76003a35ac6b5001d0cf61b1833c867f0d8c19f434186c60d021f7c38507dd11861c38460a0e707f4839408b89f2022a82dc21320b540de27d9036a1031aac7cd50338b0e40ca808c5eb20213fee29d8ff49fcf08547f34fdd86c63f7236ac3830da93ece27c8ffa89df13bc7d9427986de09e221bc4fd086d132627c84c89f5b08547d6443189fa10c2217c4fd085d10d627e8434860b0db4182430986da0c22185c36d06150d261b583488487084c121423f842608fa122c21304890aae10a82aa855f0854157423d842608f2250c4fb0941127e27d849e893b13ec24e430386da0c0a183c36d060d0ace10a82b2855b085415642b1842a0ac224cc4fb0931126e27d849a89a313e426844cd89f21332265c4f90995133e27c84cea0eb0cb483a4fe189f63f823dfc2150f7d1be61b686f88b33084c2cc507f82be1e7c37dc7db0df541f608e81748483157c12047098e12072a399c2990e661f7483dc7cd0bf141e63ab825b0e3b1f6c38e473f8fb61cfa83bc6f50fa5030e02b855f078d02fe06180bf004941d61b68623027e0c1a839c6ab0a0d4036224900ca0af41a42e64a13a0e6415c4a783171425415e190905692730c8418a8938a0e726245438319143d41c60f7906f830a06b2836c199016e07a2835c1ad0e0b1d74382506183fa4182834c5af0b5a14ba833c36d027e0c0a832c04b006a0202831c6830d1619ea830c6ab0a0e3fe41bb505f8b06023c28d82670f5e1ca63a88728a0bb006c040505b8096090a82cc55d0ab21a7214cc21105313d263578f48a0af25e418a8988a0ab15b403787b78f6e1b6e3cc86daa0a70c2409f8147010d41461098555047d413e0578272a09b023c2c180a3209740fc82250498b7616dc2975047891212aa822c20f011e09a2821d04302b6055c69450439afa055469850418b06083c047902504d240fe7e286dea07b1a2c3408644a0772bf426b8b00a0731a843365037828212727dfc3850b0e3efc8195035839a075c0ba5033841e0254134503181c200cc1648fe3205f3f6408646f58f321bd2816c5cb0b921a7237bc7510ded40ae29285270cc53ec62af8fb0a0531a44346868b04760c2c0ef8278a04f)) (q (ReplayFast.packedGroup 6 0xda41258249066a05c431c8b3ca3970a64116d0150e1d08ae106822b045a3f8a871c1ef21c5472607385db08c10c8e1758322a38f055c03751c586da0da419a51c38f5a1f028e0c29b0e721c1a8dfc4af08c146f635a86eea37717e483b810ea3731c643ca51b786d60db42f082d7055946d601f815500d146ce144857ca363160c38d51af895e0fba7f5cfeb0b2d46ae2a385c5235546b61b78369051546ae1e6856a8e43023c39051a98dce1b2a8d3c5470ad546468c887c2a34b14cc2a383cd0b8a15ac85d8596a3231b9c8cb476f8ede0fb2131c2632322456434d868923470dbc1b490090b9a0a2a8d0c7270dce45aa8cfc0b51fed40ce070810ca043037c0708ba917da2ee23b3c7670dd9281e2c3902120651e662ea879892932524503519d808201ba8cdc03302aa094c8a24569a19e15a28ccc2ad0556149c00d8244a32f023c0525195881a165a8c9d0cf0ad546465f18262a31f00441cb518d8b0e0fb28c5c0df058246243ecd0770fb1462629a82c122f1461e22f91859f821d92379c53721a21bca8c1c0b503954586037915f807a1c447d450918c2218f27ebc0df057a45825f8c7850e2d2f8e1b6836f20a12f7e01982c302aa45825ebc57b0c792f4e38787170e263f1c3738fed1fae0fb25d0d0e103592d3e068806c8beb01341e243398e2a1eb42fa42639742457c5a78bf11742098c15a83390066088c38b86f517be043413182e117ae05645f14b4f969e2e8413182b5067200cc11187150f5a42425a7c5d5169e2f4a848c263056a17e25efc0e101be2f7c5e98bed86d60db45f3c0fb0bd60aca5e7c3e716f300dc1cb4b4f86d60db42e785d3056603ec5ef4339969e2de41318bed23062e841728bf10a7a0b645e982b51ff62f9c84887130cd63fb42cb8bcf1ff61c5c373870f1f8a00c48119045011e45ac19c85a5014a07b43e381ad0e061cc2848d1831742098c15a8ffb17ce42428c1c583179d16567f68594a303086c8bfd16501492f9e20e847f17cd45f608690770bf145b62f082aca2d7023c05451678b0641128b2c6e30e2528262ea8a08a2c304347ec86f2a2bb0f542a3804107592fae241864096371a2434b864494b3154c1e24a498bb6039c22f497582b204324b8c97109ae25d2504c26504411e663d685f884c70dac1b6836914122e841318bd3055a1efc884915d0bc22f7c5bc8a5b140e2fc43cc814f064245b2131c6890d2e098c320836d14120da45d0826317e20afc2ea9165066a053c524817116f200cc3ed4a49963600b48b942658bf21eb438a4263974245941b6836904c60af415b916716f22f5c19a814f02e218e458d8beb005a45847d4836f06d245aa131c36d14120dbc524836b14b22e848b28b4f17da2f3c0188ffb04ca098c38b87130dce3fb48be841d08fa2f9a8bec36b06d2166c054866522ef067c1af516d866a2f5a8b2cba122bf14ec5f64a09974228248b285370a7a457a8b2c36d06d2282419a916d02e22de48bb8ba10066053c8b2917b821a3f5438a8222a2f317542fc517786d60db406e80df05562f4a8b6c36d06d2282419a8ba122ca07841b581d3163605d4016910917a645b45f5863917e245d629e85d522e717e48b8c7d522df1c64111516d974200b45f1836d06d2282419a814f22ca0dbc29b83dd04ae1bcc8b5c7170e221b6c3d980710ae2437e06590de94131a2434b864114122f8c27f848117cd28268b2836917ae25240f081d302ed25264a48315063225a24a4c949062e28228b4c6890d2e18f28b3d15d17a60db41b482b7057a0afc5eb8b7917e20cd40b8863917c62c6c1ee8beaa2cb45745e9836b06da0da45d082b7057a0afc5eb8b7917e20cd408e91638c120d7a8aec36b06da45728b0c257057e457e5f5863917e1457615691090bc22de45f882c91741456e198812102ed45661b6836f22af012c11e515586c619343d35153a2a6114421f8916a2a724742208adea2a3113c21d892aa1a717a4869514f8c9a19ba8a6c0330435452e7e0851aa29305040ba5147805a094c29e82c5228b01bc32b8220a287066c33084cca2831ab43048640a27f02dc05c8024831b063c0c6913d80f201cc01246eb8dd60dd289dc1850c9a0cfa89cc61902720bd289bc4e1035d44d6226843b13f544ce21f89eca2632bac2268b0ca25f052c250494789ae251a896c1f702c544ae07c80f503d1280626e84df09aa2802894c4630931440e88184dd09c224fa881c9a709be251a83ec1f50d4a0c741ba474f8c961aac0c584b90f2e1e3c3ad874f0fc23e6c7ee82bb0cd93e9e0ff910320f90c067d38300a21f13cc85ed0bd221e0092249c1390c32124c3ab51278b7a031c21a508d81824232880c13922010d061a091258e961d52836c1fd20d9448e32790aea24310e42258445122d1d0e09c861903961d0c179511f8226047c012511d88c61272889d113032a0aaa889c7bf22260ab288dc1c502b9446608381eb0359445e325866ea1f343e40d6511585623f9c2f584cca22717a4266511182860c0a887c18d022a06fa886c1c7067d442e1478fdca21303bc15551078296127a882c141093d1d163a287aaa20713cc0eb908ea203186417950ff803604a287ec4cf03b23f2287dd0b1035d43e6381874ca1ef0d0425c87510e9943d60ec84cea1e7118c7f050f18d861c9a0c0c1030301) (ReplayFast.packedGroup 6 0x9962a283a323e5091629a85f8846b00dc01c8c9101c2117c1cf84890abe32c2072c1a10a7a0394118c2c904160912117c043046903960d0853d0ba600dc01c802701ca175c8b940e5834214f42e980370072009c0728c99058a45ca072c013007200dc0d380e5034214f42e98393071e0e540138017002a00441178fa90e1e3f143be845f090e327c2448c9b078a149c118422f962a2c4c132852f0bd2475c1178c9284cb14f42e983870a4e09942038c9d05a61514293820b05620cdc5038c9484cb174c25684610f0e1ca411840e5834214f410581a70ba60e4c1c78395006e00e40138015002600441c3800b01ce03840728c9704ca1b7c38787bb04463ea415a82c519320e7420284071fce32941f785270a8a476c39187a50b0632521f7cb1516260fbc651824b23ae324a1f7c57d0b6240621cec53d04460b1464c82b51f5232741ce8ca4874b15548eb439d962a2c4c2c0841523ba1c6c2cb80a903da17040d685a30e02328c1bc87550aca42145594265802600e401b81a701c2039c64b800b034214f410585d307260e3c00a8011070e11547e28fc70efa09941628c99194a476c29385e5074a101c64e8581082a47441f7870b084611641e18c9b09320e7456943a58ba60e3c01b8039002212b422e8487078a326c2448c9e84cb174c29e802722e508c68ed8ca4834f06842e9838f072a00dc01c8027002a15fc29581a701ce038464b8c910a7a08c438787151f8a1eb42fc82b505620cdc8228c94846314f458a8b130a56149411182b5058a0ac41578c99068a0bdc6498fa9045f092c651857d0b9240620d3c1a1034e14ac2bf85d3071e00dc01c8027002a00441c3823119223274105853d012209943878223056a175c16282b1055e326419b82f7192a324c8228fa9140e1c9c11786c284cb14942bf83870efa1c2c35a845f090e0e948f742318342069c292857f0ba60e3c01b8011046232cc048839f0f021dc420791f507d908c60d0853d04620b0410882458ba609943ca4231806e08c412286cd23721b3429e82c90ba61f542fc46cd806e08c465d45d98122104c8d7439f871e00dc008845f073e32d2122c20b197508c601b8231048a082c65542458a7215fc2e983870bb2091438545d9846200dc3878795195509161188027034e14942e9838f006e00441c3877d08be121c1e282450d6a0e946588cfd082a14e45e98794848b024466a4231804e14e42bf85d3070e083c12282310e150916047820f004e14e4295857f0ba60e3c01b801500221c3c3ca8cad0bb2411419b82b1056a0b4c3668cae8463023c1078fc5208a08c413341a78a5615fc2e9838f006e00e4013801500220e1c0d38245051a1b446488cbb1956038429c820f011e17648228267066e0ac41698caf0d9a08c438546cd806e00e464880270dde04340ac8cb484630e1c3be86b508c2117c09b80b304620e947ee874b0d991e363d4874b067d091612286d18a7a004400a8027007200dc1c781a70ba645ca122c011002a009c01c8037071e069c292857f0ba60e1c6488cbb195632b40708539041e023c2ec826704da32d41cf845f0f0e3f0439c800f0a360a6411882e9048a32a21cfc48709120e7a2ecc5250afe0e1c39387230f0a1b0c3d2845f090e0e941cf41a7834e175e2eb82bf058232422ebcc97059232b20d3c2b50a5614942e9838705620abc19b836b034e324465d8cab01c20b1c107808f22ce32bc39382f70f0a1b0c654845f0086121c1cfc3c51961069e2c585890afe082c164853d058a2c546528c951932459c17b872319261e942a49019194506861c9838f072a00dc01c8027002a004c0088ca7197a2d1c5a2839f1a12347c0d0870f1ff6474c15a82bd058634746768cfb0b46069c2c4858b2031069e5a28b47080a101c2d88fe72031068601b8039194e038465e8d1f073e34241c9801500263f143be81a1056a0af467681a7080e12b423085cf23f5069e29591fa83431df47e28037004e00e465380e1197a347c1cf820b16860e1c8fc902f034e06840d48d1302a23374047916720461ad405981cb0da21d343cb85d721ba11821cfc037073e347a2ebc5d90bb60cfa1cfc0370072329c65e838f072a009c00a80110a76344c258839f1ff512c620a8bd2873f024420a853b01c212c40548107058633ec15e8ced056a16041058b45168e0e1c8e98d1d0b4617042cb87bb0f863f1c35a878d23a2108c2eb83c31a0e0e7c82345d78aaa154c66680431a0d168e2be85270a9e0ac41a29018896310542c0853b0122082c5a183870dbe1ba43738fc70f8a1c5c8e883ef0b2e166c8e984af0962170435085a3207234742be87e10a8a1e9c2eb86ec97a702442c08bd2a3f70ac419b91faa3fb154c1e151fba2ce33728fccfdb1ff547de1e08cb0a3eb108c21291f3878632c28f8c68d099147be1e28c9aa3db1e1439b51eb8d6218f48f4c6930b99479e7d291dea3a714dc1118fa9057a0b0c1258ced19f6333417b91d30a4e090a8f2c5f30b26159a8f1c533235647868678fa8a3bf106c2e28596a3bb024420a80a4a32b16042e29194a3a302442c091d0a3b70b4c158833722ce32528ecc33722ce32aa8ebc2f7048547562a383d50ad9474e15a82c3055e0bdc67d51d1882a0fb28e7c2f7055d40be8178ffaa25f18b489751cd845a088a59ec26306da))) (q (q (ReplayFast.packedGroup 6 0x13f41df901b079200ec03751af89f613f459580c3163946962f786870d2a158c31e515f89f613f461380c317b10fbe27d84fd07dd45161258257163944d627d84fd22690e8e27d84fd0745419636e8768a08b00fc8a24c3989062d2e16e8b4a986b2e448088b8298631ec42b34c07855e0d225fec31d17ef057c586c6fd06e9280e5868a0288af039c2ed91c085bb0b745bb845705ba318c5d3847f178611e45dd8bf709062f325fbc5330ba646c48e18b4e8b1f163c2b34b7f8a92151c84f4b4f8cd617ca285c5832349115e16e8bc88823174c2fc42dd8822318c22b850b173a1dcc16e847918b11dce27d84fd0a92151c8af42dd8ee600c416e8b41235e095c7ef87170db62d3a16ec4f909fa082c29b8b7f05ba15fc200840b0ee600c45fb8fa90e2e1c4437387b3232e15ac06585c10712454a5fbc255049630d49008bee96ff023c018853709f213f436f870f1f5234247ef825504960ad45a08c3517de00d40b890650196465c051840b033e100c57dc01f02510b761c38fc50e1641142ed85d3066e308c16e8c768ee70f243ea8c4107a2319a285c45718c6142c3b98afb17211af601f86bc95f70e1c61c8583006214dc10591df23ce1eec3e285cf0bb6174c7e2871917062e7c8b38fa905b60cdc12a824b055a2e1c17b8b7a8ee7142c22b8583011e10440188c630a6e1a643438afb0816477c2e687bb0f861f147e286e70e32099c8cb8fa904da032c12a87730515142e22b841116fe13e427e84010a4a100c00f80190026318c20d85830a6e2fdc285871297ef160c01885371f523fec7ef825504960ad48ef808f0f761f0c7e286e704ce45ac136819f200204a458e817117b12dfe20584570b0600c4631853716fe45ac37487c523bd2dfe2088457083e102c2c1808f0062318c29b86990d0e13e42e685c523be1eec3e187c51f8a1b9c38c8267232e3ea413680cb04aa0a2c1ab837918621384586c4d916192c861bc828a8a173fb48ef445788222dfc6038c6323fe14dc10584f909fa142c57d840308022ff400c857f0a4a406c5fc8547070e301c63186990d0e13ec27c85cd0b8a479c57c845715f9142e0188c0718c647fc23f8c0323f614dc2e284e10a161f1438c8fa91fbe09541258b2117ee2f44900c389213947fe20e847f180547ee018853709f213f48ff80310a6e3ea412a91fb17ed47fe38b87130dce3fb4054808d081215fc8ef51fb806214dc27d84fd1f523f7c1258b2117a200d40b880c3009642740408bf90792032c2a380ab0dc2171439451f782e204a28fad1931f5147ce0778128a3df039c14d51db884a33f28cad19523b310943dd8fc723a1474e5a18bb2a39343543654fdf8a6e3f7a8dcc5371f5146be27d84fd008200fc8afcc4101862fba8a8c171010144d62a4854722672e8c0618bb29ff307f435583751ff241ca86ec4711721104620886870d2a11f431e4c3989f613f42a4854716f6030c5c54b2f965e2d0c61c50c389fe31221d0c45907421ad284fc4fb09fa2f940618c3ca13b00d40b8907f8096021a83bc4fb09fa2fcc0618c4488c313ec27c8460a03f03bc1584411882232ca7fac4fb09fa15242a38fe797d2030c61f441183aa07742418b97171e06fc2088b9c9a1314dc7fa477386f22e1a394c7b30acd10462088477172110462c084af0bb21ddc3b98fc70e523f043dd91c917062dfc2f08c630a661a1c34a916708220cdc33282db055a0d7c195864485bb178407782dd056131b627d843f15c9318e6598c6308fa31b267ec0430a9a0eaa636c4ff18d932ce34386950c7932761c489208ee31aec3b891d0992f04c40fb84a50d4641fc2834bd3809a406a5a1c4fb09fa01341f183c095f713ec27c84fd0806100400f8af78a5611ba503c6e51faa042a4d9c5e10561267e2e6837c92e3107c27b4947887210fc4d24945933e11244d5493389f225c2495c4fb09f240423eac4fb09f213f41df83c10a4a006420447a7a0ee17ea3d2c43f12e50dee1bd84d909c226ca3c0c4fb09f22bdc26b8afa8ddf13ec27e89a9087e26ba368c4fd09f6454448c844115b51b3637186d68c8f11fc0ba45e58bca13ec27e8b050c8e1104499464789fa13ec58281e703aa10ec06d807f15c917960f384fb03aa13f421f8451089a2b6c495807f01b5168e3548f9a8a3707f4355864b09ae1e8c08cc1190cd901c68af807088c303c4237445d85ee0cd2216c2c904410fbe5ad80c316a10e8e02683c0873f1a9432590c2873b0b047ee439580ae427a1bed1352266279a1bdc947128909963588644846b1abc32341a781be1754160810d203e0a6a0d0c1cd2139039601b80e5196a039401b8039192206840d38395058e32bc2eb82b501c22c5c58c85d3072600540098455090a08d46598405080e12b425f84e9097a139c23087870e5209948ec8cba84cb0aac1af82fb05f20dec1be81e9085a1a7211ac0370072324407085d3071e009c0088387012208d43c387811f821dc465d85390b024744132820f19550996211800f04ca146a11ac037007232441ca85d7056a03842e98015070e117c11a839f091232a42938545196208341588553066e32e46558535140d0e5601b8039192203842e98393071e004c0088cbb072a1e14362846108be12b42438407196632d48e88489084647da1cac037197614e42e987d30bf1) (ReplayFast.packedGroup 6 0x28624d7c33301110e6e4d7839b1355490e1608db29cab39ec6dc82c11ca949063f4830aa47f282c4a78107137113ae275867aa47b2b1421c8ac8a477066c1a4523980ae400291bc43b159148d62eb8cbc925f24bc21c8926a4670d0c158523180260064043522f80960124185522d9b6248ae1608e2ea453487481f9196a44f03bc15740ab81d604a2053d12b08dd000e0558003014d48961f2804d23f946f68de810ea44703cc157429b8baa037c14d522181be104a3f1c1d90fc5115e1c38456a3f300c48fc502f806240ba909c4a92425480e0fc9202a43f00c48f14b4f8a722d3a8dac24d2369477e29991de9faf00cc7eb430180a60c0289bc1f1226d1f6e16087daa40b113c902514b83e2452a4cfc4d9133d2cf60188fa8960700cc581423586d608d2171c2e3167946ae29991aaa3070d9c8c14ffd86ce3ff2851c1ef2145425e2759096a17f13b485f479584161e52277c4f909dd21f6441843b10f94876047858304cd441e3169106a437153c2a8869c8647091c15b8322979f15045e7521989d2118c90b492d925a246c2208adca2a748348a9521783221332496c44f087624b290ac2c3058e32f2909c067063244b2908c1d7039e06fa907c58908114836227844d087624ba905c5570785482602881e892431114227843b1241481e227844d088a249a902c44b08a22b5a901c37320161f1a900c201017207a28ffc3cf1ced37a66f482bf057a38326f4cde905923c828fdd1fb1e760b246f851fb857e0af471451e784c6092c1238c32a39b434c15851bf89fa02f40f4519b83ea057a8cac2130abe40128a5c4d90a0d44d614782cea26716d429750778d1a3f22832c099097e101a7fac6850d1a19ea7efc6ad0c793f6e100817c98bf1844321499f830e267a4fec1f10359267e0f881ae8827175414c43a189f227ac2708aea85030b241608baa84d70fbc1c181d503ba13e427e856308ee09ac5b28c5305ba00bc07f847d037e317c0d4828113fa104c624840318020234633820f083a02a44fa89f107421b7a209c4af082627d2140c56305ba317c0d48563133d09ae23b84ff04d611f462a426b8906158c1f784891696038423e856316960fbc1e884ff1fb60a045b48fdf009600dc5e1826b1fea053c1c480869feb00bc8178c709fbf078c27d81d502ea2cec0ab8389132d3f6e23e8fdb09f613f457786990d0e10fc2e68af89fb72fbc5b44fd9a0ca01aa5f7c41b18e127f627d84f913e613544fe4be189ae269a5efc0e1237d2f762448a4897b70b5c1574bd1888201aa5a8c0331fb60882581c2c304410a061408be4933f1a6434384fd0712267a362c9f10712279a2ecc43f15b50a061f783830a26158c5e8820f16a20b745818bef0a66160c23e847117e62f8407084890ba6452c22f426b8d0e1a542b1863d04d61a1c34a85630c8a0af415a847d0d8a11f42ec80371606012c17b8081047a0a0419a4b0389fe2fa2362c4ff1839176623e847707de0f442ec82f717c212245f78be901fe13ec0ea81dd037e2d440d4841d13d20e244f945d98bc211f401b803309f213f415782ad003e006c19b85d9080610241c48525010a475c0658be917a22d445f781a92099176623e847707de13ec27c84fd0bb22f845f48bdd091212bc2128b028bb31784157801b08ee08f413f8bdb09121792135c2bd05860ad427c84fd185e2f9460c804b1256178417b91d7047a314c15782ad0a4a09b400f8337081230046248587012a09ac39386c508fa317c2ec8b6497b714dc5b08c47232a31621f7c3ef12e92f4e1bc845c92eb13ec27e913287df158c90183ef213d1dce0168fde87df0fbc8d783dd12ea1dcc8af4b7f9fb248124bac2570a6e0b0c5ef800723351dce1f791af02ae095c2b180ff03aa078c0ba830d06f21a1c34a84f912ae253431e85ef0c12146c4ad43ef87de2d0c5ed8bb30a6e012c2b182dd18822fe4047858323be1eec3e28fc50e32099c684826d057a0b0c11e920105ee457a39bc0e112e9145621d8a3c8a27158c2a285490a8e1cdc28991af17a61dcc5a5913516fe14549004b7f8ac615142a485470a2646bc5e98773169647fc8af92071fe91dce2a485470a2646bc39b854517b644d415e82c3240247348af45138a26095c89a4515857e3fd2289c5490a8e144c90087370ac644d415e82bf1fea2d2a289c6870d2a158c32286870d2a158c31e85e10a92151c49591fb0ee603845bf815700561cdc15a85130a2a151427d84fd20ee030c80d91e700761b4c1f786b5011e2f4283bcbdb05ee0abc00d91d68ee7151c2a4856316961dcc7fac48320ed1dce2b19135005a1dcc5a585090a223ea438a87ad169e3fd2900c4fb09fa4802903c737058a44d239bc5470a921cdc84f51a58036090a39bc5470a921cdc8d29076a3ff2d0c5ed91cd8096475a39bc5470a921cdc23b91fa8e6f47fc2a385490a1214442a285630e6e44d461c80e10066055c8d78b4317b6416c17482f7181e473414c47378e6e481c89a46f1807a1bc2903c5490a8e46bc1ee85090ac600b412b82210e2e1bd436d806f000e481a39bd1ff0a8e152428885450ac62d0c5ed905b0096475c1748c0f226a039c14c87370dea481e61c920580660432901c2dd07dd3fd623f8ff4a403303c0618bd4a3ff1a542b186870c8947ee27d84fd17c2030c61d51e789f6)) (q (ReplayFast.packedGroup 6 0x14a49435347810a011c0268434a68b0f140288fc8a687013404253418b1610020e2c7570ea61cfc3a481c505e54906340868b0c81052e0a591071fc2482c920533f8c123f7a93dc5770ae640127c9c26b18c53dd67c983d51ee946d601591b4860303cc18052778c4a49ea92ac65924ed48e63169254a417157c91c51c1842247022acc55924154cf67ac8e6504963af299dcae909b227b299cd33904aa093c71c53399d22091c7674d79883610346bc53378062092c8c05335849e095471d53339d7e3d7c1258e66a663005400d8086a65f153c2a0857ca65b1c743ab532b8b121002939d2731fc14ca6226844508762bca993c017003a021a992c43f117d4b4e9698f06a6470ebc883532180964bf2989c1d7099928ce04c84c30339070e0e1844914654c1e989930704ae092476a531f8ab208fa566c4a515992b064c584a515812a365468319132128564a88a21062e285298ed31f1cd64c7465d531fa63e4c741238ccaa63f33e41248ec2a63b094c1268e3ea637343c662824b196940be06f902e99af408c66b53199a223b441248e928387070c51e4a33887e28ca6c8c41b081a364281fd025207e4872980d3011db63a741248d1aa6034c0465d824b19954c0612b9300a62f33cc1ed8f5882c7019c0b153159e66266a967d2cf15ad463604a918ca627331c65b824b1a294c466a582491ab94c3e12982491d894c361268e409fc7010c7f1530b98fa092c64553099a96094469d53079d2e094471d5305894a2c1251aca35094a2542469c829094a234a981c815094a215a980ce3f04a23a7297fc7ad0e49195e016806b0cae088a97cc5371f31332697f8cc9197232a41278cae99934be412a824719914be697c8cf6a5ff4bfc12c824d04a638f297fd2ff1c62094473452ff84ae092476052fd8ab2400297dc55904ee400297cc24b19854bde2a4824b0de5338e2e985d519c54bd69108eac8d6f092435b52f38baa17ea978ccdb049632fa977c5d30bf54bb66798e6504923af2975c445089a232a974ca2f25cf10fc5144adf88722b7a972ca27089228ba971d2e304a2095c71652e39c9a092475546b7807e1ada970cdbf02aa399235bc02d0d6e0882214c42920054b7e020803f1aa946060479180a5bb14ec11052db8b06023c86b80a4a59b4b34224844d15654b660c290e29e9b360c2078f4ca5af14ec88b52d5830e13644fe4ab5a46e2ad455d5237889a48da969c537222d4b4626c88baa59f10fc5684ab5887e2ad2966cac5088a2aea2e3c6a90b8d182e3058640a1071aa42e387cb21054b2e0e781df01b542c6326818521614b26325818709b612da858d0b10cdd4ac60ca92b0a58f075c0ef809b1f6907160e2833ea58b139c33d52c38322423a960c8ff087623ea95fc44115694af63a5913aa25f1fa48974237808608da95dc593229d06ce08381b2a573244c224890ea56f44844908914a4bf0d3492f528f88a2112c562405987760162498c43b1261499e34992672265367e65a83cf1ce536266c483d51b3d47be2ea91ee8c0b1a343428604a4d736fc0188d30a46700c49354f33889a4a3a34cc69b0d321a4c18581e924661a6c34c80f324b138867108e97057a3cca95ac6a906e90bbe09782eea567155c1e352b188d61342957cdc50582397a956c5e1055d4aae15f8df2a55302e402c46b9805a1ae2953c02d0d6e086a952c46709393dc658084e113ed33fe7b883db079a33fa7b8cd0f079e3dc249dc1fd03e207dc49d52a394ea135c53852a18aae0efa91ec51d25412a4e098812f152501c629d807083674a1487081b2957f48f421f8449157d4a8628f85be8c27184c7fa41ab83de4a1487081aaa53f0d241af529d8b12101294dc01100260322478c43b11e14a6607b834305554a5e02883c2a52b0a3c8805273829649cc1855293842a22bc91d889ca523137426b8a7a9bd313846f49136a51f10fc4ca527789d249da946c22722714a2e342869317ad4a262a7857ca50f00741e1528583de0dd2941c5270a5616fa940c307060a051c800527f89c21e7a93ec68d0d260aa4264c4c9061549ee232849ca4f3075c04544578422115a264c1d7069111a623483f109914936109821506091e7e0f585070f3e1e7437d8701249a057a87cd13b030a43e2933c3af24cd44ce2dc913297ef0c745fb527788d2485a5fbc1f5020e2fda93ac49d093205241e15273842a17ac29752719fc20cd2937c2c11cb149b602a830aa4d714ec7d452699f76127a933c465093149960c881bea42704bc90952638c96061c33690b1a16206b2930c14b0615124609c8490a3f71a14349863ca00f0afc6934de9a00e141a3a2d1fb1bd21d1474f5235838248d292fc2b305cd1d1616082c91cb90d961b286190e8a44e292eccb9057e33a292dc201237d39562708ff89bd347ec6e14b0d9bd23952038c02d00e105860fa8107161a058292cc0f703d1495e016877307aa010435b525582960c222cac5950e2508be2a6822ea4a7372c15f8dd6a4a303dc919524f83de1e8a3c8c7910ea9445e0189117232d000e0188003222f45947d445d7830e43ec88b41c3887228e20e0c5d7194e0af467641b1836207040d9416580663ea20b0c16503860582926c1c50359482e91c80570b7a482a925ca8108822402924c8f3087e23c2923c053048549164ac8a25062e) (ReplayFast.packedGroup 6 0x1be2171c25724ad08765b18c6517fe023c5de821d00620b8c38b86e7083602a2171cbbd18ca098c0f081e503a6076c172923318d2091c9ac8639185908766328b63177a14ec3488b35043a0da41b5819f06be1a2433d8c5118ba19940f081e503a6076c1b6841d0352424c2cd8b930f8a442438c8c1724660adc1718c2c85cb0b947fd4c518b062ffa59ac19f16c608741b4836b06be19e46348c650a7219945de803105ca088c38a87ad08e24bbc62842e5843a0dac1b68c9c843b087460b8bed05ca0b6c16c848485cb087460b86890d2e11f41698640843b2ef413181d303b607840f28b3505be30b412382eb05ca31a429e82b5043a1c3c80a841301ce11e46284b3596c62ef45c98033056a0dbc1b48c651ff614ec38b87130dce3fb45ff808f166a102c7f790df01492cd65de82b516c63fec3898fed0e2e1b9c2c18b3523be318259acbcf204a2cd27ebc2b50cca0d7a6c8d015041a175406f870b0d6a08cc2094c9d85920afc5c99109182d31ce86982b298e3174c070917c98ab065423584ca989709d48004947817a4b2c84340f1806a03c24a2c947128930fe0e981e102e93076352818709b6438a1a0d085030a0d02601c6a125752fbe19586230c892da629d8b6897d3149429582b125012f0e41180248533039c14c4b978d264c841844a8993162a241898a6896d300c49d24b3b9b2236842078f80961f3f847d8479386da050c92c83078c460c1a3c6c24b1fad1c8629d8feb246516a62a4856a8973160c2cd409381262f0a22dd0d522d51166107808f0d6904ce1068fe281d313ec27e83e12789024e0498b3b16d200c42d493d5179e10840498b3b16d200c42d493d5179e102c1f3803709fa489461f8383041613e41f58c0318e2023c29d85830e423fec22d85c11fde1eec3e18fc50dce09a405280a9019606143688085125a00ec32786b509723074148813308b203a43c9445b980631c42c1853b16d2023c0498b3b006216a49ea8bcf081615041f384fd244a30fc1c1820b09f613e42be91530a4a149c2a28555019610245f480a5003e48c402186df08de179435a870b08b63152390c08f09fa1c5c38986e71fda02947f780cb0b82454a2d4c09316762da45a18c3f18e248cc38887b30b522f3c8d58c628b532da463892330e263fb460185830a76102c2cb8451222d0b7621283cb09122b6a049cb6917de31cc29e82dd1896024c0188fa90e2e1b9c601902518e1087e06891168127300c04793d30a7a3f9c018820b161e13ec27e93d504922fa40618c3f070603445cb840b043e029463886df0b064b6c3909041207e024c38586690cce3fec14885a90a961e325cbc555180613e427e840318e20064800826d207d0b765f78c730a7a2da427d84fd05ba09245f480c3187e0fac02d8b6903ce075427e80d1172e036c207842519392e5e0f381d509fa036c21092b685bb02441c28fe70062082c7d4870f0e2e1ad436d86e7183a2e5c16e854101a201b405283c9081622025f7cbef1fcf13ec27e803f00823f9a5f7cb6917de4f5a8aec48922b94f5e5b48c03011e11dc62a8387043e30749eb421f8062082c35d86e3043d4f5e2418b96983b038406f8c1ca7ab318c1258f9318e64f4c9ea82c922e54f5616e8b68a7a717542e98c1d983a24ac62a53d1832a03f2867c53704ae1dcc86791d4a79f25644e08107141d4f363108498a7971834300852ea7930dbc2dd869ca78f320464782bf18f54f162a983bea76f13340ccc199276d4f0e0ff8174a1f743ec33644a1894210d29e0d3a30a5e0ff426753bf8fce1d6c1bb41b3863a06ca9dec5530be91fbe31087eea77714fc2e6536d8d0a1a0c9b653b986660a2a9dbc19500494ed61988178a0ef16c494444d183ae077c83b84d0a767005c1cb53b1893612640ef8693086943068608374a75f43841ba535ba6b614ba9d6c5b124f61a729d5c38f00494ea61f9852e8943077c25053a783b2134287ac42f08621a3487a53a589623fea85cc19b21714e8e32c865d0a5d4e862d88fc8a73f02f421a539d8aa21894297539b84fa482a9ccc0c500494e5e04c80248017002c05153958d6217329c9c6b126e14e462d89346a71f01341f1808698631d7c6185297806e0f8c9a1442b88564a5a9c6c77d0f154e2e01b938987ce0212581c255160503c60788024a70f188481b40939f8a024c13481890d690a662ed829895a34adc890844115a14e161b686230d394dfe02b937ea70715dc2b9852ea703352415f8d72a6ff157c1e1449f8c52127a9bec3d316194dee86982aca2e714f48b953799372018449e4743851e1d0a2f1c5e70bc61a72080c069020245329bbc55504854dd64c9891500c2289a2eec5df0bba1a72234c65908d130be2bd85cc8b57045409180be816b02d42d54c2d985e30b40f453738c3e1874297512d864244b2855c32d21554dc6310863ca6df18849b6c3af0fde077c21a536b8af609929b4d1dd1fa647429b3c757210144b603086fda25a1bf484053658dfa4ad29b0c57526c14d8e1ff8436a6c315e4802535f8d5a19ea9aecd21058234fa921d2431c854d6e0108406a6b3098c5de824b18c1125e24b805507894d5e310849e88db11b42685355863a05829a9d035037d4d461098278a69f005c00e8084a1934324185534d80a20f029a5c1f906ed4d268b2916aa50f)))) (q (q (q (ReplayFast.packedGroup 6 0x21d42f786a91176218c32684e126111f9e3f3875b2145185626d92a485e72c3c432887510be17bc10a8023042607f4426882f069e218c3268ba10eae1d5437d873b0e7e1ebc81c84d309ae21c40c8908f102e0c7417988610f0e4984311886f21be0d8c07f921085e72c3c4328191211e205c18e812f051e44d494a82f301fe21bc30a921122392e865878865042a084c3d1907d061a0c3c40b906710c12136587886503fa21d442f86a909c2114422487ff10d6213443188bb10e2146c423c31b108d21360cf8b0f10ca21d419b81850c9a213487d41f383e601840ae4b0f850a0a1c3ff845110e521e627086a30fce085485187590e0621e407f82e70bde4a9433688710c9a218c45dc19b27ad21e627081f120de4b544fe886310e205fc9eb484d8816218c41780cb10f221d485187590ea61c0c3a49071005e213243cc863105e061483687590e0621e244fc43f089a21b44339013102e041c1ad885e90f30a241ad887310be10fc226911910da219c8098816909b07bc32690c72452431241dd08510651d362db82788a0f49ec81641eb83d644ec270874d21f21e840ac850690230a9c1a448058342016c12f47438c121a2c9b08fde8ca7094412b8e388ca31ac42bd905686c712949ac41a58a9214dc125856c823f187c2b04111817a031406081e503be076427e86b10b6206941b1852d0bc6434c08880fd004a077c08f87011e910d8e1b186510ca51c0601b808482331a9408c8f9a8ca716c435885cd0b6203140f284fd203215ec2b98577078a10bc2c593b3270519461b181a50b621ac405e81df0b9a15ec2b993ad07e619449c14363834a02f40ef87ef06c619469a78f4886c71ac42d881a5017a031406081d10b9a04449c59148834b02f40ef81d1034a18849c387ef06c64d3c23c914886c71ac427e81e50b621a7419983310b9a08d4587835e846b196c32f9382834b4d942d886b1018e0cb4062823d06660cc418680bd018207940ef81d1015a13f440885cd0c66406431c857b0ae62c3c11a86530c9219441e28023269e10bc237817507d6101c07f84f110f222ec41d93d5100a0d8c3808185034a4b4403288030e8620320d2c185109e1aac0d281aa900b21344028065113d20ee3fd882d00ca20ea380d3d5030a06b437f87010f1e1d548578373115d21e6418887910f6200487593d5030a1aac5d048bb842a4d3c67193c7117632dc9ed8ce6917722ec0d287fb089e20ea0d2c36327aa069426c88970e86234245dc83509b2228a408c5b10d6217349ec840b26ca16c42e080c7065a031411e8333066202f40f280ad09fa406431c857b0ae64eb41e283f306be0cdc32d9383004608549a7846f117643ac7c7881119c7338c67685db1a15204628b88110be24f849ee8f06a7c336bc6a78d0d1ac13e3e9a784ff1f1d4f7e2a68132a7bb0f64404c0d11011204642e881100ca230a9edc031057e333468f8cdd1a0e342c2c1853b011e0e0c2a680e7026543ae41884d9110d3e3e10a8f07190e32d46898ce500620afc8b94f07a1d63c1c7688da11f1e3a4a875cea91c96359c7c7c24901a21ff2783c5832082351c6ac8d0d8492495a45dd34f083e22ec7838d0d1b3a41047c748bb917634061ec83cb1a0122ee40488a71076230c45c88bb03da43aa9ecd3650b62031406081e509fa4f6480c857b0ae60f14217858b080d4f662d89394a7af08543308348a7ab07bc0f68806a7a70cc41af53ad8b621ac4062842f185e0f129b2c5b10d62079427e9365203217329b2c33306621954330835ea33707d49b2919a97af1ac45eb53a58c460c22283c6a30a0d1b36366806aa71b07d495a5381820e4b526eccdb31bb20afc6f253598262466a988c73505394c2608c90a2a51b0c44946526389b207c43519262a5df075c0bb5047a08e122407385db271a117a95dd11921c241f25d0cba1269543ae1b090eb0eb2428a95bc6230c814ac60f7818703594a9632586a50cd9377677382c31bb94496892913aa4e70a0c042526583ba1a72930c6230609433610580310122433292ccf0f057e3d7292bc02d0a763fac7d44de98d4637a2305c6ad0c1508de2a682369d374c2412b93109cb73a6c72d82bb1ccd47969c08da89f2f050424d4f358b6210ba14fc29f060d388e7118f3505823e5a872c32d21c946ae2548e54a34307fc932519d9376395451d462d8ab618b42fa517d832e026a897c55b0c4217d2508c31d0626284286fc33513660c2a855c62d24e537be70f8dbf057e37ba849c62322813f9e35686449fc713647fc4acd959a264264ec441147931a631092a498cb1a4c34286448bff17fc303852e98c3112c4804bef8d662fba62ec6230615314695884f6982f0b7c8fb4bff812202925dec0bd016e10125c9c5b125652d8e310849c961f1ab49d647b7a7964dc23c3c62d24c11dfe8d091668ec3197c1a4470d82b6467237bcb0f0185163e3db856c8a3312f49a0400d8912151c1c185d30a32003400383ad0eca1d7c3b087ad0f621c342c785f28a33174c2a385390912117c3bf877d0f661f348f2451182ae03841c3802f00820f4c24487870a3214441d687690dee1b74007810b013a01aa3c3c15701c200bc020848908be1e1c37b86dd02160284035411f83be074403e811f02e92cd631190aa8baf136c2eb46f98b620eec21a42e5a25e) (ReplayFast.packedGroup 6 0x223c19e87f9089a226219ec21306623322099c67f02be089c109932719921fcc186835b06b204cc447881b111a226c8d5883282674c9c33f821319920b7c7cf8e9b067a023c980858305c21fcc2918017072e0ad40af8229042a00742948787078a22e414484e30266092c29991df197a32b46588c910f760e0c6c844e389c62022099c21519d232e468e8ca31a0614ec2ea80df070604ca45cc01d0a52084c10a8787078a160c205815f04da0a2c06592cb232e0c2c37486e70d261f1438b939f23be3fec45b886ba3fe32e2410c86105122082430c21504260c9c930482182be089c447844f10051fe600e80170512021233fc67f06f21fe44108289116211344538289071221aa410c67f06f21fe40af826d0516201c3588861089e1fc42bd88a68ff3084c10a8f8f0f0e19fc18688c910422004406906d0d561d5c3ac86fb0f4242bc3fc8ad1026212941b18bf720e603fc3fdc7fb09a64842410c37902be09b41458213089e110459a8213042a1e1c568812b117244b441048b99042129445c87a31199208641088250f4716c43d148c99f1e19fc186910115a22324414c12b0512007400b92cb00b6021c37e882908920e2441148c9a2023e3c5688289042608543c3801d002e234c9658087042608543c384490712232289ac34f0251022e045835e9193008c00e8021002e2f0c25288c8a2033e3c857c213166922de99288b69f1f19fc0af822719c63e3c1448899089a3174809888e9f1f19fc1bc815f044e09b4145880320de113c2d887a3111d19fe857815f044e3e3c109867f1992224600b801d010a200c2258890a1bf200c43b8215003a005c40d808100c2337c65782bf057a33ec2418c988cff057c113880321be2234143867ea1bf057c1138803089e223c0af826d06e215ec1454f8f82be089c85785230a520a2444c8f8f1036437c8d9901318b9437e1098cc900fe21c27c7d0af02be089c142888d10ee0c6c1448899003a084c00b814f1f1e3324043844911230e244484f8f829e0a14446828911321aa462e90c5112a3e3c09886fd17ee016c7ed8832a18b148c29491b307ce251a857c2150426498283ec21504260c94833506f90061104449505781be17548e05039a072206c18f8876a0730c6418888189f1f206c25288949d37084c6f4d2e325e232aa685c1310df9338e1bc833498bb224c21f8898985f225440d84a520c1300e03f8b78853b176c14e4ba184c62f141278bac961f354c1258d809607076c9324ad1842a084c62e492183e237a2463c6552589227e4908ad09023064c408429f864e0a7a37cc0c50df111b629b8b02832b0654236446989ca11a205fc26d02be02fa43cc031230106ce0fa81b290eb3b5c1248d1690e7135c4574871889a223a437c449087e231a436c0bd1f9121ae458844911511cbe10a8213025e04c4425878710ad19fe228889885db1cc439781cb05da19fa433c4d91ffd21960188863857e45d2430c807088222aa417c4e1105d217e26d9118909b1924325864d25251f9e44d884d0fce20ca426c8331116185445d8896908f07f40fb881e905f135c421481783de4312407c7fd08a2216a405d33926791ffe1268e388fe7084c1bc8cc88fbf05049ab47cb8c12190a119c855087e216a0afc15f04fe08ca3d1c6b1185d1c9e35785cc8d87207c25288ac84671b0c0af82330e4e057c119880f0882233a393c451087e202a361c27d02bd19be7618f650c2f092c73545c78b8e1f2c2d145859d7a092c7ac44e380ca019c3fc433d84260bd674d930b18f50bce6a98d410492320a14bc1df04f108ce06385bd26a106ae304867a82bf057c0d582890ffd06ae358844f0882219c436857b0fe1057e0af81ab06ba20ba0d5c15f06b6057c43981ab08a2227c3ff41ab961e219442f81ef10e61aa442383750ea61d243ac87030eae1cec0af835110c60614838823303560cfc165833d0b0a00c404782670e4e137c3738451232d08ce587886510be07bc43986a9108e0dd43ac870320e20a3c430821504261e1c43784d3161e21940f788730d52211c1ba87570df6057c1798363102e04fc831830a82bf2c3c43a884d105e057c42f823310e222ec1af4233961e21940f78ba10eaa1ebc3ac87510e061d5c39f88470426061c26d864b0c2a4aec0d684b7102e0b0422a8b35270e2184880886e82bf21d4426882f18060bcc439834d10c621e416f815f0662205a0afc15f064e21820afcb0f10ca07bc3d187530e92431c89d864d030a1d543d787590e061d5c39f86a90fe6082414a8297025e057c08284e1035e19bc3f2808f243a1f7c39386170d8608cc17a415f961e21940f787a30eb21c0c3ab86fb20e2057c26984e309b621ac438848508c60e2443784a710cd21e6587886503de1e8c3ad887898070bcc5878865042a084c18682e70242205c18b8ce2909b2134423835910bd211e587884710c92136439884d08a21ffa426c84d0eaa1ebc3ab86fb10e621d41ac834f10c60bcc685886b09ba300a685c20110be2c3c43284f30e9e21c40c88d0b211e205a3a7c4d70e9e3c1e1f584209a17053c5878865042a084c0c881bf01fe0d8c437878724320cd4920484d961e21942d1887285e721cc30482f3109a0d644174ce3a4c22182426c60910ea17bc5878865109a21c43f38614909b2c3c43288730c12)) (q (ReplayFast.packedGroup 6 0x224c4488289202622642b2888e82bb22341af83370fcd039e069863900420cb4109817102d212049838f490c1220cc270889a8143034c0108331065a21dc0998215042638fc75b82bd057e375476f81710c724c02010c0d30266085410980a119c61e1c568812b004238fc75b80e71baa0af4442881906820bb2073c1330426357c71f8031042a3adc43185d08043084c10a80d3026602840118017004234ec6a880e71a4604a41ae81bd1ab6120c6b0866b057e2222073c133042608546a88d3b01a602846718ad102561e1c07f82bd03da22141a088188043034c09980a119c62b4410982150f0e0de4114802102ba0a741ce8213042a1e1c29680230c120d7c19b88bb08de12ec6e58dc91b9e459c07385db26221c9225dc031042a084c15e841b1d461dfc0d4847d1d650a7610a82131c5e36c406f839d22c6084c10a8e2f1c5a14b401183371176459c23787251c6e1cd414e439d88fa48420aec4830043034c6718ad103ae0de4186813302be08540118213002e057440f81f30c3604a41ae81bd108e20ac1b987530e5602d441280210cd63acc15f8e3a804307cc30d8023003a008410980171db2146c20e882717860fc423c84ca83e7085410981f31c820af475c41f3842a084c164922a82bb034c6718ad106f204cc0ae81f30c36041c41b921109e6106c45441f386f2084c10a8ce30f0e22b41868023002e03fc094835d0d8622cc64b866b1da505760698ce315a2073c0958213042a1e1c186813302be07d41b987570ea61bec39580b5097623341ce80ff02ba07cc02d817d10190e760fa83730ea61d2430d810710820d3c1ae921109d2228446a84d3073a234225dc13301a6338c56884bb0c36041c069830d025612948968ff910521fea1cec64d073a046230dc2150426494c6d844bb81a60c340fa83730eae1bec25d422981a604cc0508ce315a204ac10982150f0e0de4186887b110a20640fa83730eae1bec1a08229097703fc1b143418266034c1bc887b061a084c31c84a50dfa194c76742298266034c050815f06f221ec186881903ea0dcc3a9872b016a220c3ab871d0426085467187870fea0d040188ffb0e1e40547e391d104520a648ba852d0046084c7668ecb08de12ec1f88ed9083a21fa114cffb0e2e1b9c018815f042a084c20d8ea30452465c2d292028683034c1868133042a08241098e2d1c5e36c4720825b011e00bc06f805f0d7e104a050c21504260ad443082df05c20bb40f680a1068238ba2e8cedf09023b4427f8ed6868336c472080df0baa14e439941ed842a084c69d8d511a4607b46b042ed842a084c71f8eb71baa3b7c0f6c0df03da1e52114c215042614ec7fd870f0e2640547f68fef1d464bd46e441ed8baa472a069c13302be09b410a801d0426005c93080d305da08a40f6825304aa186c1a08d5118fa17446ae461b82be09b410a801d0426005c75b8ccb1db6174615b808510ee15ec1a9828a845304cc0af8289050a2264446831b064221dc40d835910761d4c39580b51126404c43841ed8266057c1368213100607b4446828b06360c8443b881b04521fe44478065195107b60af80af042608540998e2f06ce0a1c1a9834b06aa226443b9039111620cc2d282b9057606140f687c71b623904398847b03964e1c71b8e39091a22521a0c133042a084c05082c505860adc75c84831b95028629d803110ee3fec1ad835906a60d3438b8713113620cc446888b0dce3fb485187530e92431c05080cb0512465c2c988988143057c136880301420a2a176c0d304260854930813302be09b47188ea51aa63b0c29d82ed01960d0443b8ffb06b20d4c389883305163fb4050c0a10b823fba1a0c1330426085493080d305da032c7578e31056a0af415f90df1b9a3b1408e8609090220cc44d84e11d7d0bb61098d531d4a023c71880311d86085475787f702be08244018289050a174444c888d0dbe1b9c37185a50b463f1438b875322ce3fec395829104e602cc35d40d38266085410980d305da38c47578ea51aa63b0c018834109c71b7c3738fc50e2e138a2e8c2131c6200c475283418836465a176c0d306220c6418a82ed05120a14458881f089a10fc453901311550bb64008353100d034e1a080cb02660074109801701a634ec129825518fa4e246ae40d382be02bc06580d101a60c44099801d0426005c2e882ed1c7e332c12a808507ce3b6a2e8c01d0426005c7168cbf04aa02141f38eaa85db106c099815f003a084c00b858305da32a404283e307ce0f247198e3d0b8a14cc2e842ed8b060d9c018853b1ff6425438787170e263f143738fed22ce45ac2cb864d030a16943508ffd0e5a0bb495e4341819604cc00e8213002e38c47528d531d86160c29d8341010a0f241f183e71d763b042e285d18a8e477c2c8d0bb0acd138e8b3828f1ff50d0609982131aa60344661433d805e4da2114d07d0f4641ba099c229026619fc2bd86b10b9a184494542298cfe057c113822906b60d641a9834d067a0c340af820910c20cc43fb888d113620cc4458899103641b435584e11caa19342d284a50ea6205c08c834122aa160c2c885d10c350cf60af826d0cfe0d4c145835906b604cc113833d10c2223444d883309c2317480990c5185d0cf662f867e826719fc2918529026620842be41338cfe057c113813320fa) (ReplayFast.packedGroup 6 0x1fec2fe4809a2de1f123fdc2c9006645c2069c03301fe31643fd892b0baa034a403c46f003e102421047fd8796476a3fdc4fb09f2308c8088c5888c3173c2e9846117751fe626984848feb24ac5d547d991d6135c47347818a9a1e0a39ec4a509522b9a1d1c3a3187918560ab815916510a3e112914504a22c62141cc6b177e306429e803301be17548dd41c583ea18520d5c73d09f213f40d58af1088210fc492828915f906ae40481ab06ba1f6439e81e303aa13e40e2830d100e43643fa41c589ae06ac1ae873d09f20d543fd878110121f640fe86ab069e2ac432781c51536203481d818b09fa2bd41ba87590ea61d247ee828d20ea1fd43fc84a5026244b48c1892905061ff20e2c619061e0a3c0e28374901b06ac1ae873d09ae13f43f9c43f15e906ae269868f0d0e06ac3f9480986b60d643f947f78fee31aa403c73d09f20c7c3fc4803989212bc62948019252135c49247fd94ae135c52a47fb9586135c56347f99476135c51b47f7857e30623facbe113451fce39e84f90fcf1f9c4fc84d713e91f9e26c84e115fd1f6639e84f90f8f4a4453f47b198b60b245dd477f85022e7c5bb82bf17050a061408c25057a2f323b3c1e303aa13f407f815702ea25121f7c03f00820fba3a0c5350a6e2f3239ec41708322dba39ac6930d0a16e42da860f0c811cce8f38ba0892318642484731a55e0b24955472d80fe1c9609093b48e3f07dc08384e122364462307c60f0c0614ba38dcadb094a2652363c3e124ee4a82361c0c1018a447a14ec29d028a126a35fc2c91bcd13ae32a84ea8cff1b7c8b546258c42190230dd0d10ee518560988bfc8bf7192c26d81188bb7061c42f42f189b60bc22b8c5710042203a2b8c0210ae21ac43f8857b0ffa113c42845718bb611042b845db80421ff22e8c0211091167601088528ae3008442a456f9f6a05d2276c4ed03220e9a2b2c0552411145e2bc85750a5d138e87681be89770804279841da1b606fa1d3c201037d0d06231911d09ce49e219dc18720620bc43cb815920d50bc60c390310f22493a176d20b08664dfa14ec499220e1894157425d8a8e0f5c2b387b10ebe10e41d342458002001c08642298ece0eaa104c34706bd07ce3c287c283db1a4c342863e82d315c4284856e829700ac8e341338c46052a073d35d1a9d034e8b9886305922e0a050c59d0cd61b9437487ad0f8a17ec28b871a808b00cc8bd4021842a084c09980d3061a0de401082e9008a17bc1708ce3014218240f981ed023a37546d88dcb1a4637240b484e300620a3c19d80e722d6222420e811883e717bc0cf835f117607cc4599263115d028607f80a102d218240cf82e10bde0c341af88bb03e622cc45784db045221ec89c8209115a11cc9c34229909a1cf43d786a30cd908261098d5b1c7612ec76b41f38bde07bc1b987570eaa1cfc3d79139041218540f988d4841323440f9c477270d05a617085ef061a05a40f6834f113a229428d88a309d246820f6c35f106e211445d851b108505a61a8835d1069028607f82e10142039c304833701fe053c17085ef061a0d7c0b4828f1112193408c84d309ae46844434169842a084c6a88eb708363a8c017916b0dca3f5423b810b01c23ac2073c2e1042a084c43d8837051e0d746a88eb7083622cc45484f3234221cc75940a1866e067c8b1404580420ba40698133042601140cf835919c6053c08e80e70142375a073c21301ce17540b48e2d1a7638fc6d8802f0a72069c0f98c711c7611c471b416990c605740188d2281cf08541098d511d6e38bc20d8ea31b9600bc9a48794808b034c09982150426011407381691aa23adc7518dcb08f211fc7588eb30ba6069a0b4c2130baa05a47168d3b1c7e36c40d3847f1c75069e8d891c3169d05a60118213002e218c018802d1a46305c63e40e78042034c09982150046084c00b8e411d72358476f8ead1bae138c16f812902e2409466640458042034c186813302be0854104821303e6039c1ad834d066201147208eb91ac23b7c75680a100663fec06f808f025e1c3c8fc877d03523b642388ecd1da60e1c52481570d6a44e424480b30d8e1d02022c133042a084c0b480451aa23adc717841b1d4600bc2c1909522e619ac2e98eb308e23ac2022c021025e034c186813302be082410980df0baa05747168d3b1c7e023c01785390bf21f343e7877d1fda46c471d84711c7238dc0ab83871492096c35a84890e3e02cc022416981a60de418681330426207c40e882b1026428c3ab87530e3a1d2489d80df0baa057471c825d04b61f6412240e783e60ba41bc830d042a084c671887b1062053c0f783730eae1d6439f8751227222143108141270e447422a88870142039c69d8d5102bb00cc43140e7830e00bc0d484b70cfa193c0d382f0814307cc10a82131c823ae46b0902f1dbd00860698379061a04cc010832d066221dc05080e703e6186c446811d106607bc1b987590e06057435688c725aa225a0aec833111a226c0ae835f0cd622ec958889681cf034c0108331065a0de409982130bde18e407381ed1c7a18240ae81ff073a05a40ba41ed81a618e40108331065a21dc0998215042608a415e8eb504ae07b4660422981ce034c31c81330426374c12b8c9303db18240b4c0d306f20084196888d061a04cc0af889b0d4a3e6c3a9872b016a))) (q (q (ReplayFast.packedGroup 6 0x30c04983a507a611fc34743a58f62204c3b28769074a0f1a347c47b168e0b2458a43c788f6030c0498c6322ba2d1c164847f16290e96061809308fe1da440987f90f821ec43b2848908f60f1c3bf83a5084a0ea401d80410ff50e961e380c3012613e427e868f05922dec5c7881707491a3e23d80c3012613e427e868f189e205e00c841f08051fee1d287fa8d1f11ec1e3868f184a2d1c5f9915d074a318a3b4c0d30ed21b7440984890eca205c3d8847b09f613f43bf8821173e2d1c0ab802b00820f4c5e889a890430f1c15a82c90a7a2c544108bd316f5208601687690e3209247d4476590261f0423d80c301262f343eb8bbb091220843b28fc108be038423f8b769043204c3d88b1907a61f045dd868f1756205c1e382b50ff22f4c5d148178f62030c04981e303aa191a409c81701a62e523d8c3c70d1e0ad406180930f62204c60c8b9501de06f401a91f690271ec423d83c709fa034c3bf8785173e2ddc5a583870ba6082c29e922510262e2c5bd80430a9a13f45a592251716030c0498bcf083e2e745c785810796109411447b1902e207427e922508f61f043d884fb07ce208424483cb15b61b441448c6c904311ec62282c923a5207623d8cb2902f11ec63582c9177d0fbe1478b1907de052a409c04b074901be016803f049201ba3fbc0d316ed1f06061809308aa11cc23a8784878f0f1c5d783c708f630dc16487838186024c23f8b8688c30f4c230478187a21182347c28d0186024c069847d0efd17ce00890fe88f7030c23e8092878f034c061809308fa0f1c5e682c716ed0f1e16182c5173d06ae7e2916681a7030c23f80928187034c06186870d2a1912069c1ab0712034a1d0c4fb09fa0bae2a983c681a7030c0f381e303aa07741d182eb185a309c1e58695018607740ea80d32282134c40b40d381860e8c1758c2703ba079c0f181d5185a034c5ec869506121a1c1d0864108f63eac6148c0b08c312243fc918514910e8606183a305d6309c0ee81e703c607541e58c2c85d717cc17583a30186134c0ea81dd0d2a4504230868f037e0e82230c695018607540f181772282134c0ee84f9037e0dea175c0d3074630f45f28461177e319c5ca82c30066091c27d84f90a764b743878fbd046e0bac60c901118a603845a881a916c9118607f80d3074630f45df848308c11bb630886408d1f30f40ac8b8a84d709ac18f831b131109ae4a7831d143d034e2aa85410afa089434786ed04d6034a376c04b215200dc939468f8d2a030c34386410c2245040f381e303aa077427c92a30be613fc6168bbf05862e522f9c0c30d0e1a545f5426b87960f3c59b40d389fe427a061c81304d613ec27e80d301862074622853d09f23104335868f0f821eb42f987810ba6303c8088c3a8d1f09ac27d84fd01a6030c40e8c450f063102135c1ab071209aa141c33306bd0a0613e90a884d7034c3438695103a18f4069881d04d6427414184f90d1e1bb495183cf05011bb6069881d04d6427440987f7166e20841e586ec8fef1fdc1e786ed89fa13e406982f704d63eb4295855523ae006420484790dd91fde069881d102613fc3fb4821968e0afc592481d844a18e47c9426b8506078c0ea881d02ea09ac63184d309f218e424284550f0a208434792a3095224ca347c4d30d1e1a1c33d48219026134c242892b18d62e540ae8c1884d7034c11286870d2a158c135863c903b0a0c06982250356134c347868703aa13e440e8f93090a208422a87850cf64a8a410c1d50356034c40e83cd18c52076827839321ca41fa141c1ab07120b7c40e866510420a0c5ca4821903a184406986870d2a18f4193904f1042134c0ea866503ba0f4c40b4821968e19ac5a043a187960e8240ec4d30d1e1a1c170867b1039207e2aa857c903b0b7c40e81ab0712078c27d81d522b60a0c1e5881b8e7a2672141c1ab05c20e4c1c482d3056a034c141819f10360e8240ec4ff1729206e1e583cf166e0cc483f481995ee1022409c4ff177d1bc61ee806f0de2042a401c2890e010e8e27d84fd2789034e1d18c630c72034a1d1c80310260f5c1ed83cd0745204e0698813100603fc26981d503ba182440bc1bf0741204e2b18c3901a50e8e1d18b36901f135c4df480d84f20a2a401c38903551fee59b8b1d16661fe624486d487430e8426c84d713dd1fd601891728fab05c4044478589f213ec3bf90110f622e42376c6ed084a430a376c4f909fa2b7427f8802850313fc59b40d399661bb406980e91889034e376828101a632cc29e80e91716310423c866b1876174c2f987cf1fda1e0e5fc91b116b51e0629e82bf25e51bb614080d308c3118427f8c6688c3082c29d846109fe31aa230c3830cd613fc5f28b950a9a11e462985d30356102c60085830f050a060698cb317462ddc5e68bc90cd6118429c81ab08161bb43fc820d0f01034e65981ab0816034c5e68ba3179214e4106866b0ff21f5c1408bb70f0a2ecc3c0c3830f011e160d583890fa90a065e687d7041a2f243c282808faf174c2ea87f517751e162a686ed81d22eca140c3850ff22f3429c86ed0e161e143e68bdf0fae2eec49582808ff3160c5d340d381a614ec29e8c7681a703fc06987f912561dfc4958c2501be00cc11187170dea043c0d48b728ff303fc3fc40d381fe134c06984550909034e16480d30cd6) (ReplayFast.packedGroup 6 0x7a20b3c037179e0f9c3808087106e14a421e8166900f13e433d87df86d60d7a21ec11d0975059e0b3843d024220dc2a8854f0a4e14941f38701006e021c1019225179e05c488284850c760ccc3ef835f06d630ac41d47df89d6201a1fccdef05920af47984167887a20dc2a885290a4e0f9c3808037010e48945e782030fbe4904320868907f2447c0b380b703d2026421043f9890a05dc07a846f03ae3ed41fc84ce887b048441b85550a9e14a429383e70e0200dc0438203019648945e7840b0bde120c23b847d09760a2459a86390c1205dc0eb81e102763ed42f282af011a192442f902b066e09f41a58855087a208455a8871109a085c10c84ff1afe3bbc7b0811925b510f64108845087a211c1e5884290ab21cc42a8877087b208455a8845062a298421e8a5e90e721cc43888779a82399c0d48db690e721c46a08e6b1c8a034c826487190420c6c55a485f87f2132a42ac9b7139a272c4ea89d3233e2712426c84d1ba2091c6fd484d857a0b0c7874847909a211c7a282471d8d21366aa82471aed211e1478031014a37740d586de908b29cc21f8a6c8243184409048439afa3d6c1478e6482430f9c3808037106e021c09085550a4e080c1988b3522b604ec92f484189c2135c4f546c1832e1b0241dc0d7014d20de1f387010a8246ca412c54107ce41dc01b8824906b113c478483389e22f3a3f1c4e90fc520c689f80da90570db409f81e89053080c05d81e8904f097c9969080904b4e7c9a3482190421134476939f25cd208651788f308764e7c51e443787fa19749d38436903b118c2729142902f05040bb4813817e09e23fdc053009e07a23fbc27d04791f9e01b80868faf03ec2f591ce8fa700bc0d48fe48f830b0491047b1806a02aa3d2cfbb024648422b2c5650f4a056c0ab8db68f4b32bc0ac8c908acb4b8465a406f80de1592271c06f09c5141e03785068f2701bc9bd40ab80de02aa3c2c06f18e51e0e03793c88eff01bc3c9476980de47322f1c06f0bc5177603785dc8ecf01bc82f476580de4e12364c06f0d911d0603792008de701bc90d46ef80de40b2368c06f21a51a76037912a8d2b01bc876468f80de405a343c06f20b1191e03790188bf301bc80e45e580de3f42289c06f1e9d13f60378fce89f701bc7e640eb80de03aa27cc06f0d3907a603781e8890307bc9d7907088f707fc9088176814f01bc2f180a6878f00d48a843c3a6e619021e0c06f0aca0f0a1d0ca010fcd034e018802f1b6d030e2e28fee8127012c853406f8186024c240841f00de034c5df406f80de20741e084810186024c1f384f9083e0e8414486d087831204061809300de20741f384f9083e11ec34386950c820e842f286ef095231b41e343a188aa01bc5a183a109120f046208b5b16d22eca27cc0c3012611c406180930902107c1d08c59188e2d845b48bba890301bc5e7881c878301bc02d8b2f0912311a1d2d17f1a110e8e144889e851f3fec018917e83c70a2447d41dd8a4e14842be41d58a9a1c2a037c69500de0c34343847b0c81034e1d080d318cd01be0378b37177e00b41d080c3012613e427e81d516ca03440ee8c49083e100c633808d014a45947fd41dd87422da463341d596ca106c63340e98e221ecc8d340d396ca2da4624406f80de034c2f781d5163214f41d080c3012611fc2388b15166600cc2e980e103ba117c2448b2b235e03a46318513051e1bca0eec5d307421df483d41d58d0e1a541e4863d07460f2c59540d38186024c23e8b4680df01bc0ee83d907421a1c34a81d5064e078c2f780d30c7a14342e787d70baa174c2ba83a50902055c1e084fb05a6305227dc4fb09f224ac23791a517a9120627d84f918690e96061809308ea0b5460a41e38186024c0f1847f0749078e0ea84810af6078a240c6870d2a42421d2cb4b0c722e7a069c6950bde2f5c1d280d303c62dda1d2c3a1005a45ca0eac81d0c7215ec1d280e903aa034c5cf81e387121d9a0eac0c3012607542e980d308e20e243b38b9083ab14f401683d90742030c04981e303aa17e43e687d30ebe1bd436d80d302ea120486e83a102ae09144b9845100d512061d084810c2b055c6384481874213ec5c5804109120ea421f8a82874b1fdc1d081e303aa13f407f815702ea079e3d2896e83bb0f641d080c30126078c34381d50d2a077431e84810c2205d41d2896a83bb01bc1ec81e703b90fbe55b84a51311079e1d081e709f6075406880db123223ec252833111b1077603783d9078e0774061809303ce075427e842516ba036c20f889e878f0e8427d84fd14da0cc438d43a5874213ec2528a6e83bb0e8c1ec80c30126079c0f184fb03aa2d6c06d80d11232129432388d880df079c0f1868703aa077434a8b2900de0f2461683d30c8a0e8c613406f8f062ca45d7806f0c2a07740f381e303aa30b2037c02d074201bc36c8fd5074a40cc614406f805a01bc8af804100d603445ac43c1805a092482243a5818611c404943a188f61ec440983a501a60e8401d83c117662c644ba8b770056055c0748c630a261d0412883dd20a90f0606983a5103a03a423d83c68743034c1d288130f6211ec1e0881d07420f1e5c582c918890f0627d84fd17662c644ba8b7720360e841e0854518c60f243a082510b1e0fba1d2c47b0186024c1d2847f0f090e963b288130f62)) (q (ReplayFast.packedGroup 6 0x244a413c43b12211ff634586810c7d05360a681e88fbf07fc7e147dd82e605ac0f447cda1b607a23bec1870c9643ea3b5c38922a51d8e3b18d4d0a66352a3b1c5370a7636aa391d04b232d1b460ec81df01f91b2635686bba00a19ea34fd3a3098915465bf914c898f2f9c173442d8a7a00cc2164003835214ec00144579fda1d8a204c4091bf211c46fe440988fe11e47a8429b8a7614f4715422d80622ffa114c62124e905b69e583c28243026404b86c8821b128c252894e814f465c22c86de8143048402580490036006401d9225179e0f9c2a080a108fa20cc238847f09ca13cc20f9357014e067419b9225068608a40b6822d081204347b986bb1ed504360868d2b16d23812086c53b01c200cc111870f0e2e405437a810d029e02248d9854505363db48f78f18853714ec1c38581219a115c6b7422d9ce23dbc14d8e0682db0cdc1c1816d045a1f7c7458e371d1a39f472b854d0a72160482b422d845a0a6c7be8f8b1b363ca429e80df21990a6e019853b04461c3c3af9015098e3dfc14d8f22898f2da42638d96845b154470b416d881208b434f86d102da2da469846d188120b7434fce111c2634b46f58ffb17e22f72116c40901c200cc34f822d09121b4429d82230e1e1df45ee845f0ba63c9a116c3371e4a3e0c8f7822d0f291a7e204803301c20e0c19b82dd02da14ec11190cd0e1e368c6b8901523dd10263ef87230d3e1aec74942298ed62c3411482dd02da10244238dee8ed71c8c3b58e15057a0d0c793476b85920afc1a18dea84531f343b582290fbe0afc1a18dec8f9b386474682bd06863caa114c2b5059238dc2a682288ed7383c1648e7c8e47210c3ef46bb8d760b746c646d19c263b247c388371ed51aee1c382dd1ef6382c73c853d01c2433234fc385066e03844268e331a86083401780910d761c8c8b38e468aa334bc5b48e0e898f2da46c387fd1aad10261a183f882db38747ca8da11f023e2474980e1070a14f416490cc814f0484053816d0d1d069e36882ae82db0f9c090804b01b2022459a82050ac6016c43d9152814f4894090804901424d5c5e7841f09e611fc23e83e70a82158c02d836906de0db4413821d06d61a241b6869706d221c400d92250ac6016c06580731276190418691b30512149c15980a7189a2e34608815d1769029e1b48821156a0dcc3ab871d04c2029c1e584250e35029e5c48c4302ba3032050c16d05121024090816d01b2029c347836b06da032c2a083e700362f3c205857d0a4e0acc2638551056a0b7c0508b49169a2d540ae8b708143028463a8c091796023c14740a181422ea45d28bc7034e2f02050c0310a7a218c5c08c210142306a2a8c6890d2e1902263c16d01b20484053868f06da0da420486890d2e01cc19a8640881304840b680d9014e1a3c1b583690906184430481bf06bd029e090854107ce21c400e8019179e076c05385e50c021024210858b270510262be852510fe10821efc43b089a2c221cdc845087621142268a80814f15041f388870afa15442a285270a4a05b40539225024201249ab847901fe076c0bf8073019621c4025801b00322f3c2058563006e016c21084092286064426385f30de6191c15a869f0d661f7415983df1276032c2b18821156a0ddc3ab871d073609843b58f151ed221946c1439b956a284c190844d07351dae1c180cb0ac62014130820d0ed636146bf8d7b1ac6160c3e6476b9ff60a3c387808f0efa3bb47758bdd1dc10f7e1ef8a131dce3c347a08d7711123d121efc93b10422ad41bb87570eb21dac38183df09fe3d040d6893891133d1c0d3c5d5034d221e144816c814f15041f388710242012400d801d244a2f3c05393570c3a4dcc210848507ee11ba438c5c92511029e0908049003648941f38bcf0a82029c2e5857d26ae149c242846f09861082053c16d01b2029a262c58b0811029e0ed81210092011c9129357014e12120b6c1210092011c91283e7011221c42e585c902da1f540b99357110e1214319888903b6029e26280a691130f9c0448121009605b40b98b35135e158c01b805b0ece0dbc41344c5898a2c0a443c63902d922164858441154921fe263840882db21c41f380890242012c024856300b62cd40b68177040a21ee13f882790f620d4227843b11f2241c413891090f71b1443d887f104e220e4768441145121fe48184411521209e18a8227104d21ee47b8441149d1b1695f890c82db0f9c044812110e2172c00d801d00322f3c205854101fe120c08e816d0c821a5c83193730d2a05fc21083eb07ee24b4439887b09ae42643cb870525aa1b1422088e090f7192c227843b09ae23947ff90b313f921ce439844f126121ce48f844115c121c61f3915290bf0dac11a84f88f9b174c3e648558fd2422480847cd8a721c2c3e68b4e845308a442682dd1d25213616e88478b0203841c28e391a8e3a54048802f0ba614e49ef4229870a3a347438e8b1c6e109429c83cb0b020834021822914da17c457048439cfe39f47428e351cde20de1e5848901c2174c8c387f88fbf36ec6df8dbd05ba36e21a3c42526d1059e19986b30c81048601b8bcf07ce1c0404388370a5210f4090820302ce20cc23f84e5083e0d1c9638176868f021c0b585510a9e0ccc31d83470fbe13e21a3c203068e40aa41dc0d703d10d1e34880d7068e) (ReplayFast.packedGroup 6 0x1a74242835b09ed025606b80d903d20e243e8809506b613dc13084190836103c7c2426189ee0e842068da6812b02344aa80d7071224ec16f82d3056a10c41e4830d00b620941ad84f705122afc0e18373265a0a24065848508aa2cd41308095051e00c41d28b58812b2ecc04a880484c3096c13085c515ed1d36292905b0e992efe6a484ff1a8d02566c58d69012a36525c9cb930b992c1e426935b076229a2331c66310852b2658382f115912eee46d84a512452ede26482f985f20d0c0f44bb3849617146af4bafa3124bfc90e4b8b803e2e2c0f448f792da29e425288f6975716f49594ba7957e1bf44a244b5830e12d25d1c3b1275106ee0dd81b703d105864848160974310c49cf85b520c90586559828913ca058472a835b15b12e7e4d58b9d88922d7250ad245087e2852581c36d01e64442456c693115903ce0798b02972b3d9c15f8f129723188c31e494b92960c3c4a643a783220e9a5c7d2431ca12e361a181b706bd0e9e27483a6970f37fc73482bd1e25284618f8a1092632e1c4984b8b8616065c4d94a69909a1002498c96d064229a207bd2ad0bc203dc079893105592e26426840692ef485c1af4311863e0c6c1888976932316242c58646931b263421f8990970f0c7c18d898a909b16244264b838b1216e44324b81a5ca113451c49aba62a3ccc21d89aa82c3264c56b8a6b13ca1a9c0b04b7fa2664e7a579c5830e45249e806892708822bca5bdc44b089223ca5bbd329259d29de53b843f14f923fe9258451087e23fa5b9d3cb03d92ca60d2853723c12a0621c8a8094172554412426b941609ac5948a668a2b113428a4b6f8ce22d4244ac76511292d96917833496c3236c22889a491fb29f422888fc881b106c2068d9296bb10e498248a186da2282315c62b21512d6e292851f0af92d667138f9902ba3ce25a8c68b0d0218f259acb3513ed288e21a8a178d261a342f6913291e3175406f808f0b0623c250ac953142e0c5c51147cf8dc61f3a3b6c76d14292d3e9248c9d08a249225a5d13308692d1e51c845111dd2d0e4fb843f13e12d064fb8ac51caa2c0259bc01520b92cd65808ac505e22bf252fd26b005e351a42fc6b110bd030e29980c28e1b0f4c386400d87a2003225cc53b097117a62f48a5e8fd707c43f544378b6a10da412c825014120a62f08bda8cb30dbc41443e587ca4ef20a2c14518d1065632c819496670a242b84687844a1a1a006c53500192cbe0ff93529657004c7db4af79d0639e404a8e4e91a30a242b888d08edb1db457b4b29864225aa592c989020e277258ec197227926f60f589bc963310042018525162b00648004a0b84d6282a587c5e309392c0e07b81e895ff477486a8ff095ef262c18a897a95eb007c0cb8c0695b7138456c4ac383de2ac635290c095373eec24e48d1a0d223420fbc1f713152a4650f8a4d044e2a1a484c909094612a44d049099212264a541c28d227529fe93d864694c34dcc99f4a5f868a0ab252bc34505a61da252ac2271d79293e1d893c08237046c9da47cd8402035c03a807b0f99194e98d86531d9e09247484a498402036a515d1911fdd280e0c9913c913716b42d7889a8c2f185c7614a0184c628041268247162d28061318b2704922eb24ffce651eb2095c67949fd80620e922cac595044527e612982471989184e2d685af0c1e07b2302c6130c0927d6112823f0d0f098c34346058c0a41a24eac0b70172447a4e9d20b0aa649b41e249cd8d621724319885e93971a0434685cc915316bc45442a385460aa419a4841908227bc26c8aea938b4dc423b8b62937f400400c869e936f28c427089b8935f075c04d8fb893530db47dc802503d203dc185497599ea3d7c12b8e66915f22bc4c448c98402402496581a101b61d04464497383420e9a4b7c12f0df90536347814c92ab00dc9c748cd828a233249ccb0f1a8124ce8ce8a2092630dac0f4492f8c7a0b84632492b8c124d7a48cc6890d361732488c68323d11dbe1ed8cb08b0f0f341e78cb8876f0edc01240958b0e0254212876f23b5242e18b884a9213129456949079f6a00940758176917322e47b983d91a0922e61e588b89207367c1ec83cb196123e6440847f084123de7fc8a6891e30e0c9ef48e79af23d32472c94f094a28aa46bce9104b232d246ac99d131224f460e8998908f211c85a487f83be07440bb487b90fe21ea086c10d12a9234e423830a91a3163429748cd88ce126a32dc65f0cb6145a443c3490cb6221a464c0b7221d22ee50184e109ae27fa446c6930d0a190224fc553093d144e1b584f90a26223245cc3cf1a2122ce8f68a489163196c1a448ad8d1622b2457c43b131922b62c688469157198491d48a98b5a4f2c94548a787ea3f22452c06f0789228e0ab8cf88cef19cc33b48a1908e13e244ece6d1ca60b046db489ba3f63194307833491331ab43b24897864a42d244ac6870485224e17f84f8853b1efc14e4891a17213da447c0fd0049223632d852e87f337bc1fc926f1d29222e6c48c86911307dc46b48878cbe14ba43fd04318f2056464346778cee13e243dd0431905211e31586270a5d16ee80688468b6f09b40af85bb0b6e21969e591fa909b162c27c4847889624ba422c47d0c85210e318863709f120de1ee83d119091e9e2f48662821f1e9c08745618ac24012419c909062e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dda5edc6c31f912f66361843497af3dd46894bd5868616ea5e9c02110a11a3e0dc81b50d1d2f4601a817101052f365e081a916e92f2617d834509f12e2e5bd84349177113445d4901889a113c48048a7804a2dec453420986be0dac1044069805a01a2104c1e9041213e25bbcb8b08923e8256fcb7708922b7a5e1c2f72331249e218842f018a4bf22ddc5bb124d2ede68e82491db92ece12b824b19992e9e1258c9295c32bb421f8ae0928712a42518942973f113c22688f2971f23b42288a2e96f703049cc4b4796f62d1a5c5d20717152756965820301b627540ba4b8b9f462b5a450ce5d1c5e094465643398a7a0ce411142419f6209044504b6581a22c5a22ecfb906150b5616a845c855f3eb4157813b02e92d7665e8e9f04a239025acd05300452cd61978331004523ee539845111f52c7e8938fb1113523f647e844918c1096663d82591a952c3e12982591d2d2c2622089e695ef136489143c180de07a41e080c10049235e46b8b3e95e3178493048d791062c7a30fc61f11ad2bbe7e48343018a0f124bec61f12f9052635882890ae2217c3b4405982920162441c583144d01660628058906b20d444149af83be26ba4c7c46b242d203e270880e87df0fbc25484a3131d2b2613f920a953b1ac463285cc94b7025c0644a33a4c20c4224fc49f0a5e4e745874a278a763fac1114a1199f60b2464c49ff889e23ba4a4c1df16c501461e293c500a20fcc7e447fb88e21082188c3110ff625224fcd345278926a67228ea5049233424bec68b0c3a23424bbc1d1204d22962a988a492d3320c6c082571a8116fe27c86f30b7d259e9058ebc929710d406290a682d317140b445618ac24bb244dc5bd113524be51388f7889623b246bc62107891ffe4ff88d704aa1ffa472ccb507aa39ca44dc0c704f1043647284a9021920169409050849b093465b8247198d0936129824d1c7517f627f8dc08bef03cc159450d8bfa14342fb44b587d612d23ffc2531a1d1fee508894a86230c443fd8969062a259a3fdc3210632296a2b0c9f90ac11f9e9878e6c8f9b44cc43647c782864e923d8c7fb214d1e1e853801b17d11d7621f897c8e5f0e5424dcfe11f62126424d855d248d1a6667a82491d7d1a5635887648cc711dc7f0460399ea19ac67c45d98aa615f22b0c7ff19690e9607982b0834f069c3df80ef09090d0e899842e85f3449c145402380460db419a86110046282c8b442d79bb22e3c15e82c91dc906767968e1b057a3a3a0a6c6370bba198a024d14312ed008e01193310112035c06c8049029a18c43088335245e1f9a0b0d2110615053616b882905f226ca024c0230112036406b933124624c9c024814d0f6206d434a414d80920cd43118023011203649989231264e255441280371fbe0094347922f06861fa45c6848480930b7c1ad802324624cc4044832706b20a24993830d00b605344aa8825006e47ec012939f00924d5c1d2932901120a2402d8b9f02c1053601192312662022406c832706b2035c9938955006e0094024868f26ae0d340ce84e5090a053421044fb8892137457643a5956a26ac1be86fd1a1604bc72a8a9c84c326ac083837c8333438488c40bf8bb22b92011c023033202fa119c0370101066614485710c7218c431b80370a8602042e686511136178491740bf8046255431c8631017e01ec03a80d901ae0c341708335033209844d48b8b135e08cc5c1939e8467008c31b8631017e08cc1708335061a066403d80d701b2098403a89a9171626bc42689550c72150c27d811f0d1a2edc304847d090648441af426185c218dc03a80d901ae4bec44a82fd0ce21f3410481e8846709f405fc023051618c401b8543010202fc30185e116c902fe040804b166e02fc2b8904904f1008e011857104661ac42bd88a90b9908ce011895505162cdc4128037010202fc8fd804b04f1008e4aa8233066a441c0114193a6be3fd42b0402384660cd431183a5032608cc19a830d0332035c06c807500f6008c144826106be1f34095838912aa016c41291fb086a2e9a0c9c0d705120e244aa882523f610d40c9465d8f8e23da25fc24b1dbd0e961f38fde84c30be4130834910224e5a130c65b16a108ce1448955061a016c11983a50c424d5c095838904c22e9a1d2c955074a035c06c8023064e0d341ac814d071208cc1ad82df05120c3402d848509ee12fc0f4812b174d053634e8a33029908ce4aa82330c421974130d39f26da098232ec23306b20d6c1c48955279a1154310893b00460fac144830d157e0dcc3ac875109fe44a432e8b35087227ec5648b088cbb10fc22489f1096a2bc2119c95504660e969cf86930d0a09861f3892e84670a241c48193928a064c5ae8194832711240ca402381ae2554186843100460cd40cc862300f6036406b828904fa26bc0c98fdf01264d8432392830d31066602d8213042a008442788150f0e1cbc98186fc832701ec03a80d901ae26bc3e681e906be064c8be802480470d640114195894a025657c843f15dd008e06b8955086201ec144809503ae026c0118fbb004208ca011c09503ae0c9c16f80d701b2053434e8389090a0d6c01184f718a20654340865d071a1d74297409592aa4d5c193809504fa455a04ac0d700ea01ec06c81e907120b7c04a826116760664010930284c316740ccc199004a) (ReplayFast.packedGroup 6 0x20c2510c32b00451cd639a8434941b01cc144894506422afa182d24d060a178429745bf909a16fa498c9311442254418e8a0c94170de401142698b0609a2501c2e7253d27560398a0a939f01cc4cbc28500451bf618e86fc83fb449485141f783fa07da4bcc317063a29723dbd36d26de16e493385b50af21eda4bac02d22c1239600a801b0109032602380c8919701345e848bb83b2305a449c2ff047d21662ea833890af294c1138a9690a3118c1d04849807220ee2a08396905f273c5338fe314e120ae03982890892266a40cc44d13ed1f46222844d14f90986039828904c1155e21d8b048853155c214478b957627b45748c1d15d91ade6ac8c870d6e351a398c07305122b3209cca93132e04e44bc467b9902106c67544eb89d6131433d462b909a2ef2181c3030c5642d2396d2350e8a095c128922d16b914b629d852c88cb11945c045238a52148c2be469d8e623cf475082bd1c55196665282571b89176687092b08987026420244bb961e25d2255d30108df0bd45798de8887b09dc44942fb93da11244f242ad90de232a104c61124bd080e010859d0892216a0ebc53f111904ee144813a833b2c8c5a28863162d05f61ca827911364a8209dc17d131d03f607c80990986206203fcfb5223e05da039c07302760a2407e807f0412190a0c6c1d7266503f61018073259605ea045d143011501e625582fa80e7176403f807900e6067408e80fd042a0b4c25d8b790a420d3c19682ac81fb176403c8203033a0474039828900fe08240b5813b087a2de4291818d083a11c407e913f22d207a221ec11d087a0084428835908de21222ecc19d023a22ea29ac53d0d7114b628d8e9d0a723a7a28dc5370a6a14cc75044ed99d632ec15f8d1e895713b429683d30a350bee5eb82fb09563a4217dc2fb057e33941ea8f1a8ba329dc2248a80833b1744809819d071205c44ea802110de216a2e8c19d08f205c41018289270e27540be85290a460084943885710a215f42518cfe8a5b497468e451b9cee3de415f8f1e89db0f441ee82fb19c20afc68344ab857e3cba23dcf1d1cea0afc7bb4465888a4b921e0c38f1f690bee47283dd07a232c20cec8bb06620a2403f819d04131504104419d85f60de40ce807f02d604ec101916908ca0f047ef84f1225e11ec8df80bd174111ee144898e87830f041af446580fe0084424846f10a10f0623882030fa213dc06b841f03d245f450142fb833a01fc03c816b04060a241e0836d06520bec23284f10cee2de429092510cb246fc91e4465842a080c1af8b8d054e44fc41543c182d64a6409d820322d220ea0cec331033906ae22689b6833b05ac199832d0276121403f8079040606ac28e85230a8245a45a8935f06be06742339357163a0f020d5c13b00fe0a241048b5126be04ec144807f04122d448b48c03090a1efc1af81ab033a11942318467108211bc8758af5227911be5f283f8833b1efc0ce41ab86be47ec8b4848500fe01e4039814f05120674243846703560e6c2e888a683570d7c19b83f91c4247941eb84ab05ae388c0d5878a833b080c06b88ab0d3a07a423781970a5a44f209dc48308fa067423d813a83af3a5c1238ed482770a242a18483033a05e403f8209040605dc09f813b0c221824956903d050a075c94f42098bb220920cec47d09060674597819d0c121cb4186847d0906150c2f7820316f201cc03c84ed083a008442e88590666146c427419d9832150c3968a3716f205ac23e84770c02184431886370c720ccc304848304060d7c8a1882f033a0854104419d82d6080c51d819d1c4200841eb8850905f0d7c8a18209004220bc42e4c19946e05ac39686110c6218dc1998609040617442a18b790c02184423e847714770d7c8a1820986be0dac06b81e9041210840cb9133241d28de24188bb840642b406d47d184061f449e8913c8fef22ec420472d890601fc81a847d211e182423e84770fee450c39682828fef1824241807f07120c3423e85ef05120e8419986390fee30642248a371442146c51d4c199486289428d8a468fef42b41019035105605d409e87f7260d22260fe8888982f077c07e8b7a9537007c2338a9a853b441c14e488983f62222094c1b502513056008801b180d3046443835e981f32dc68c82bf19cd24a603b856e91d7138426f8928911f238c26e88ea8f0717fc9b987828dd7436c44740d583f21bac06a48019002137426a8934981b1a342674b0f961e345412a8cb698174dcc322857502d91b4613c86d110252b7e1d88b4a94af025c5a548339066237219dc4db0675263e9948ade881b105c20646298d02295a061c41b01850ed631483b489d313a44c748cf8ae20a2446748cb8ae20a2446548bf8ae20a2445f485b8ae20a2442d461b84a2186a4dfc213137d1df626d877c867707d419d4a578d1a295a4b7c31712dd30260688878980f0ecc5c54afb80262bea091c1231fe5300694792b897ff149c313928097fb1efc2424bf9807247ca24cce15081e34e2155c0f305550ed61da849897e709d41854bf1876216e42174be9831e026a480cfc9086216e41e248fb920223ea4f4d23526fa0fe2448c89106bd250e4a189e9094a24f2380c04b0e012f9e00f80fd08d6101a5f2c3d70e89249e219920b124d2f865bd91331f912f7e3f4848497bb055c6554b77a40e)) (q (ReplayFast.packedGroup 6 0xb6489a9108815701cc1428197042a099c06c80d700ea01ec4ea80cb07920db45819239004a023414080d305b202ac094835d069e06f41c491150cb90a067b28d8313fa39aa069c0d31b020a3c73440d38b8a034c1408d7681a7034c4fe80a515263912140c9391a822b3469442438486149c2fb426784ce149c140426784ce084c06b89d5051209f4854851d15be317c1c485d084cf09f415a826700f601d410980d901ae27548ab90a90efe14742938adf004a190c3e58389207a120c23b847d083a4edc58c917d06bd099e03a915913aa1acc0754197850a01cc133819684d301cc144898c84cf0c3410982150042205442792611215065e18689d518be0c344ea8643207a01cc06c807b00ea035c188877f004a099c23b93b709061074039830d13aa319406b8955086a40f4188889901b209f458d828906be065c1a481e907120c041d0818d0385099e18689d5108908de1508bfe846728340e1403b800a00ec133826d200108b634586830d0e224a110cedf04923a820b4c6b306564ada080c07308a2238a075d03d18ca2252074c881090902a6077821500e620c40dc91f2810f26bc456830880d3392414480691d4e03a466a80a9079229dc0438efe81d3273c07540a980d23a9c054939b1de902a605480eb00d23a9c12b80e88153010401680cb00da1b743dc80a91dfe14dc8ea40a981d601a40548ea681d7032c77480eb1bbe0b0c0808eff13aa3354129816907920f8477a8041254d05a60808eff00d23a9c1448a7682033ba40758ddf058600cc0348ea700e614dc12a846d0e2e1c4437a87b30442335408081691e050886025803712aa021477a83c90a8e15b20b4c4771df61cdc77c410188da05a438a40eb9dd204047748221007201a4753821300e62fec02580d901ae03ac0128be918be2bea110c9d50203040466a40e981523bfa034c0e919aa092401f82211dfe08b403482330c723c0a119c0cb0a6901a61108eff044a01a4781853f1dd200b401f80cb049208b403686d90e8e01cc1448efb02b620544ac83231dc610fc2f087cd12a508b61ec8efa84430924016803f0196152429b83db0b1e01b2074c07313aa3bfc4aa8ef51aca0f3401880e91e06282c77482c525ed03a623e8efb09fe3bf2054c6391e06275466a807304fa414417482f71dc63924074870f202a1f040548dde8203120c7818e49058a0884080853d1bbe1c5423c87ad08223be2110c1690e2a04020b4cefb1faa055416382451c920f648a3414b857e2162034cee904a6032c08087170db63a9c01f806902b63bea080c53d005a0b14129822081d314f401682230f2a0afc6ef8ee306f20b52054ce491aca00c41bc80a91d4e0b5477180e91dfe18e44318f0281d3282c66a8f011c92095c3b987110f663bec1ee81688153282c66a8e491aca00c4780853b04923ea43878fbd01523bfc2a480870c3502a65fd8e4901523b8c07786291416335412482df06f20cd417486230c761d9411b86ef1dea0f8499740a994163354016824901523bfc31c8f030a7a0afc50440a99416335404385490a6e186a043c3dd1df5000e0018f3b010e0f5c79840879cc2021c0188d74812701341f18082810f39840018f3b010e3ae412585490a6e47d400180e91e7500f62a983e10af9000e0018f3108fe13fc79b40039bea021c75c8e6100063c9c0498ced049200fc6ba80d1081e00f2049c0a90125000e049800319da02a64ea9296800702a42058df5010e3ae47308249083e35d479e8f3701a2000a054c0871d7239845e78ced049200fc6ba80d11e7a14ec54d86b8807b0e14019820b012208b436f86e10dce1ad401e87170201024e0498f21104a33b41e780871d72010c6fa8e611e62052c01e8711015214ec79e40a99cc205946fa4093810e3ae47308249104a33b2043cf3d012633b40438d748127024c0548f3b04fa413c1f390750111021e0548f3b01263b941368e610836408c15a808681533cf4049826d1dca35d490e8fc50f76030a049c0931e7602a4074c5c51e7902a60498f3b1cc202a467680e924163c82054c0931e7639840548f1704aa14dc85485451aea15a459e40a98152024c79d8e6124163c840748ced0096008c142823281d314dc12b877307aa03a2054ce6101263cec29b8213029e01cc9058f2112ea33b4854932122ae1474292855d108e225c38683291bea3cf414580330b823b946ba808f08363fbc3dd87c31f8a1b9c393826901520cdc8bb4acd8a6e03a40b249758a6e095c1ea804112e91c360b890b4812735d40498ced0e1a021c20d8f3c8e1b1c3479e4a37864e0c1a386c2b51cc23fec38b86e7012633b48128ee4810f39840168f3d146e482c0438f211e2e094c91987170db61c347984a379e7a09b481f8ee4810f021c7308f3d0a7628dc1bc828b1dca17048e48fee810f084c13e90a724163c8479883d3010e28de0478ee4810f006c01d801100e6032c730802d014a1b8401e8a3700d608040ab85f31be902160428073010d2a6e1ec8f3095271ba43e280c29503275494b882485cb48e490582e494fb10bc7e483e321590ede54d83b680c7018c4774a778a82207a0c6d333266a063252ec2df037d28ee3df91432225125614485710b9615041f085530bc614bc4268495078a01448c7410f8baa037c08741638262129c0b14a3793aa) (ReplayFast.packedGroup 6 0x163e6a584171b4a163c20b8da50b2217dc1188d348bef105c23f8da4812f025c5bd84048b3301041e983aa8b2311f46d6458f88e236622c3c2db136508c629d82308adb0a7442a4245848a195a208c7150f5a0b2420841298c9e04a22b5c1e50c55148600e85208ad300344a34093806e024a2adc04f1895155e06093628a9327543ea454593aa022229ad13315dd09063c390508427084c12040518aa60142290c011180d14562a989f88967192c26b84b281af232406b80bf1f5e1a3485f450f87e221b2285c5ff26bd12c629783f711a1078e536839b0882078a24cc40714ae10021edc86b0b0e1dba1e6c3cd1e860f3c67b43cd879a0f6c677446d80e60cd2219c43f1515107608381c487bf0a1c1ef441395b2135c56a43df850a2dda1eac3df15c102fe1ea800d00e64c9c91880bf006e3eec9ab43d580e6255205fc289001a01cc4d580bf050a2ad41908515017e0034142828900e626ac55a832125d10f46144851484c309841cd40bf801a01cc14489ab050a2ad40fa80bf00b642043ab86fb07a102fe05f844d0aad0f4625290a4877b07fc20e439d8c1a15e432142d589a610841d042918b720b5421783b9077a154c436843305222c821a3c8d908a2266a194c2f502190c8e0d489428603114455d42d58b7210bc2ad855310da10cc16a42d987b20f5c67b42d584ca1914359828a85231ac45c9426784ce1aa43528b0084cf2b143508ac6842f2e7c5c7403b8076099c5408ca7042e0f8470680411c3e371c14d81bd1a7100ee1338a81194e00ec14842938d9a409201dc03b04cd085e1338a81194e150410b8e1f07b2371c149857d265e154c5c780cb1041010e8c68fd300850ac67d993c08527099c5408ca70a82085c124881f1bad099e1338d3885030a043de42678562329c6e382931c2a0b541f18e0d04ce38aa16ace2b0526126470a8dc7006238a429b85c509622bfc8dc80cb05a90a4e71482171c56106c2e283011c4a107c14982d915ad0a4e71482b1194e38ac2e2841b1b8e14dc1494301883238a41588ca71b8e14dc01b85c50602092c6eb804b010a0a4e1e483e305260a0470643019c5217146e384190a6e48cc39087110a1e1ecc2b582d987ae387a16ac2b1194e371c714824b0e02375a158ce2b1c5234e46e3821984ae1dcc38887b307b60862155c41515fd08ae86a8fee842f379471585830456085c65385c11a72106c92b8dc68457085c653822b0523380c1298dc6845708ac01d8e288457085c65382571b8d085e6e38a811c5208ac0258dd7009a38342e08217049614dc2d487b90e322cf469c422b950238a46e385370b8208ac7068803079238ac69c841b05020a4a115cd390522371c5408e2910060f241154291950238a46e3824b1592375a01dc2ab1c562a046538dc71a72379429d829108360344812911700761b7a155cde51c5609b45408ca7207e34e2148ca812082329a01dcfc5066e023c5408ca70052160c124828f1bae0ad42aa8bc30006482c01d82911c1a0e0c22c42938f7a3fbc6f242818a8e1ca2133c58104ce329c5408e2923b2477a133c03101a20d1a115c537167a1c443d98e2b043314dc2e2841b1f961c8210bc3d11c3d084615b8002837b03441ec86b8834b113c960419783b207440df417d872a226c9a6817c83171ac43204129831643da08dc4711a9103ce03993b881db07fc039857100fa01dc0b581bb083903660ff817701b20e7432140d980e615c40ff80ed0c7205e4872863501b215e41aa828b0e9a302a076c0ed278605e42cc833300e60a2c0ff80d921ca0d3c61f811b055618cc2bc857124220a5c346904908e217b2076c0d903fe439482780ed111a0d54039880c81db01cc2b8807d00ee436c0ff816b235a07a206cc07310fe0ccc06c80c70515036603980ab871216ea054c0ed0251026667d82bf19bd01ee21c844913f501d616c80a8801b01cc4cb800c808700c48cb400d84ce065c4ea800d1d86360c7b283c900f639aa006c07312aa01d4133819713aa0f2400680431e263abc78680d31ca5010e006841b0422032c079838301b2023c0218ec11c621714299854713fa00c404c829315e5010e0478383008602ac7348031051e029c1488af28157171429980ab018503ce7a18ebb1cc6171429985490496464c91940d99d4a3bc472280d38496487a006c0d3082e35fc23e800c81a7360429985c51aa602ac7f78d62815715242c840998b063e947f7408d8b8a39a2043c5d5042208ac3838739082501d6039895500e901ee018824b165101d6133819713aa0f2403a807b0836105c4228d7e80f73d946c18e6b1d86185c29b8b3d0e221ecc0d2400d8836105c6c08d771afa36146bf800d08e235ea03ac197042a099c06c80d700ea01ec4ea80cb01560ad4142838901321ccc49c80f3004a023404381e90256034c0de8ef11d823d0c7348f65041e160c1c1854d0432085c39180a5066e1b7c87782b0837b171430b40d3856a01cc02d8289158a269437e829d094a2be204cc289019628e404c85c5037a360c01880d2837b3914735850b1cc5034e29b91171de6478c77340999de2360473492d71ec9021e10a92990132494429080868157032c4ea8073032e099c03d821500ea035c06c82d501e6009404683c90502034c05581bc85ab098c5d68c3316ae4cdc5fa41bd81de))) (q (q (ReplayFast.packedGroup 6 0x228a3ddc7d909c2136449a47b9889e112c20942b391d6223a0f1c2c3056506960d281e28f630074008854107c2154c01e883b0d622234312805102d909ce3958749221a09ca064d133019101ee03d8b428f272c24470478d8a7e10942be4787851215c4834478584da057c82446758cea19c41b54781917e112445a42bf9ec6399c15f8f108eff3d842e28f5e8ee70bdc4fa47718a7e13e4297476f8aa608a49e247698342026a3b3c35505150246047809100d11d1e96593a48e8301cc1448a8d00e60a24190831512fd1ce667c841b19051cde008801912511cce08e8b2e8e53077430e818a8e3301345c5433b88aa0cea383c99f22611bce1b586550c8d0f1e139900b078d1afe44e86bf00761bbe15e80028d7f0afc35f46e19b0a1b846a045e985ee17a2362c6c512711b6e36d824704aa3b6a362c6c5048e09546ae46db9d3a093c71f46c59a96093c69d403f807e1f72121c03f04851abe01f925a81db00fc076469b807e2642090c03f02411a3e01f868e892b00fc24a40eb807e03aa2dfc03f0b7d10f601f843c8d2f00fc5e44149807e052224fc03f093d053601f814c874b00fc1d241a7807e069a348c03f11491a2601f8b88837700fc0dd467f807e2c1a33bc03f1099191e01f8a688c5300fc53f460f807e241a2fcc03f0ced179601f88428bc700fc3ef406f807e01ba271c03f09c5141e01f85068bbb00fc3c94551807e1e12285c03f0ed113f601f85e289f300fc2ee4459807e1d9a216c03f0e81109601f86f2882300fc3774407807e191a1d1c03f0bf10dbe01f85e486db00fc27e436b807e13e20f4c03f03d1084e8ca821286d300fc35786550de50c8e88e846326250c3e18788270d890c3e22786c4856f0adc1618df085670b1401d4209a4164bf49cf4127802a049c1044233851208ca060c0c102450ac61d1898e8527353c64782491ac1098e01f85c9029109464b6830f12f508764bc8a888437188488e41e588b219fa0f0c1310d5612945fb41db806e18a20e9c5b1224e252a0dec041052500f62a0803c80871094021419d8c9a1a940ce830d156106768a790b10fc203fc3a48a8305cd028e2d885151e69028628783f123e100fe01f80a1163500fe0508263033a46dc0de8bc5175200fc01b84770c5208745dc8781176100fe2418b75204202845e28b17169a11f45e6826304a200fc051821c837b06740de81d3236e120c050826306d22c445b58b551692008c0a7878c83a7067423e81d30906076c0df869703c211dc24e81bd03ca074c10e870703c22c4c59c8175064507960508369004601cc48c91ac837b06741318249236e120c0508477043a07945cc8c1f02ae06f415e855083cb00b412483dd165106f606f80e1182506768b480a19502402454080a106de06740de8b11167e079420f8b2d0e322da20f2ca81037a2c440ce85410e0e0e5c23e847101ca2cc20dec19d150202841b78f9f04c609240f2853b037a2d242388b5f08fa3ea42088b70837b02840f2853b04c6092401f81bd0439079613180a1049206741b78b9b08fa11c463a8c570a7a1044216419d86de02842b885410e0e098c1b5869b03ca076c1b6819d072e2ddc44f8013002a170421a8fc90aa60ac4203857f0a560acc10d82490a1631bc6108b6d180a2e6c20c82bd1811142e285841b082e2d9a285cd0d04c5086e0ce87070a820e5c00981e50d36227c7e4857103b610d42a982b1080e15fc1b78a8116ee17040508f9f16222cfc38c841b144d06768d6836b0842170420581d306de076c0df8a8101423e7c2b887070d221a6c0f28369033a280441a843507e6154c285835f056a183c46b821b14061c5c5f686f50db61a244418c5718de2db43e98b9a8d13098c5a98b7d17ea03448da419d8d2218e43bc80a108421a4434d83690d2e074c1b781db037e1a2431c880705a62a047cf85710a821c1c13181e103ca1ca421a83f30aa614bc8ad9277033a0874124810c8e531c1c131883510e6092459f8b390cd62d121b7c69106d60dbc1b4848308fe1ca4145877905be0d7c08e91c48e531a2434b8bea814302845e34385870a02443b840a19502079434d80a11f9207840e98697169a2d9458b8ba50836409437487c50e5211fc238841f043a05d424e8bba8e532d3438381e103a6076c34b8bc123622f2c2418477037e2f3410e8175093a250a050cbc70e0e227c3488729083e24ac383889f0e52107c439870701422f043358bcb0c72280441a47298e0e227c8a985c1224202842a081e103a61a5c1b488f9084208740ba84d308e2139427984f1093a24b443983ef1286428c352864b183a1d543d78b6516ea3e745da87e515fd1c6658982c305922c9c31c8b448e1b0e240e147078d361a2438383e107c6468a383c70703ca1a6c21a83e90af64024055470783ca1a6c21a83e71232003405546fd886a0282378cbe30f611b8e2aa88048dc30ad416482bf1a52489c6b643c78d524a12085c04b213a00341e340ab8156454a051c02b02ae1bc2005c02907ba055c003c00b00d600140038a070145002e36c86d71faa1b8c005810a8dbb4dd4032806711b51b36144807312b11a1e20a8ff08cbb171481d408781be021a040c00d010118ae9bc88e08c5301341f1808483ab0e0c0ea461b80422052139c5a504e5185e19393a48bef418c7ef45918836) (ReplayFast.packedGroup 6 0x2d0236ec19520e51b2e5bb8f35113d1b1e35293bf25491ae6905931f086901f617b807c886310c45c1843488cf4ec49338467171518fe31f92c71f92240493b9132848702fc8a9407d80ee05cc11e8275007e01f4121434387e60d0a34cc32d144119a60398179039a1162333c039006e05e231fc6c310fd020604080848c7b3f244a485348243048488f45fb827e488a03ec07700fa1b022f8c44d089e20ca2c2d3a506210b8e039882b1325032618682111cb5030e2b890490191002673280dd1eb214dc7768d7d001233cc7ad85c50b06106c06187210f7a16143d9804b006e076c0428f3f0792151c2b340dd80122a04679400980123d6402d800480133d6c73282191af900167328cf30be200f479f8041070635f406880091eb6001415a85fa800b33cc732802d05c600142b0862f1dda106c068903f2082029c136833701ba26cc371400999e635f406880091cca17c44468f5d1eb617ec15a92590592014c77680ef207e4104136833705160dfc28545fb88360a3c0478eec8be335f47ad841b19e6034401485c11cca14ec5158eec85c733cc6be9317079e034479f803d1eb609fc20d920b1cca158429d91171dd9002613e8cf30012032c73285f10bf63d6498b82e30a6e3cfc35e89668bf70a24065881f007a4a242b088208be339946be83c90be200147ad45f1801a09f40d085f10ac21bc41008f5b1cca00341428cf31afa032c776853b083600a4047904125b60a3c19b8fd68be33d64732800d19e60f24065853705c61af479f939b1d790fee1fd85ba8133026465741b9836a06e40f445eb9316269c2fd89a28b43262c4d382f11345018e9ba86dd00c625422c3d02b0849154635688c6849b093434c88768947128c4d8454b851200f224fc15502ae3d5a248c73919ea320c0d48100891f0684266445b86d60d14285440f9246113c56943d3888a23da108c2c504210f160ab8944867f18cc9344299946a24ca140c42f1f9214540a28b7a843f22cc14c418988b63fba0b2c70f02c9034e1e987f880a734a46db81891bfe014c64c8e01006e076c6fb80d31b9a012c10f80848313014c5408c9880a738046db853b08360a046ff80d10052016c6ed8af3011e40fc88b8337051e09b41248dcd214e414400d8053060e161c0c44043881e010a140c2811c01087e700821f19320a04694421f8ac6087a140c2191b6d087e1f18e011bee34a46ff85c50a660f246ed82810185062601d853d051a32640c4821f083638020c4c08f007614f464c80d10062082c5c2824904ae37346ff83c51bee0e0c0208e010b06106c365904125b6029c36f86e90be2199c33481890f8a1c2c19f8fef0b42152c3a587a8878b2b2401e43bf8c5e19dc3b843b5876a078c50843b5995e4854648400581a214ec59e86b90e2e00148d442638b920a242b8885f0b9617743e3826287673ecc1d985790aea4f021d9c3e9071a293a1d8d0e90e11040624f83b1020224fc25289f30952279441f87b700f50ec61df88e3076201cc49f43b193760efc4718551093e27dc22689e5001a01ec41f83b50c6e18e41f483b30762194c8008fb1124e4f2c2c5843c876b127c2a8830d078a277c03d89f7089a27947fc83bf11c620fc24789f30c424c8c9b6863d08da0d6c2bc83b4891f0efc471849f0aa20c341e289df00f602f44fb938d0eae1e2437d844d13ca3fe4269883f02620d8c07f848508aa0e342478491073227645a583270bd60fe44e84551893e27dc31f84510aa2238a31fc101127e127c4fb844d13ca20fc25289f3073a01ec933936e876b134c1d0832308c60ed49d14551878a277c080893f0aa2276418b849f13ee11344f2800d13761ffc13e905114aa27222a8c551078b0f141dfc49f077d15464ef85510c46040449f849f13ee20fc03d845110320bec471800d13760c84004827d0ffe15d4940863f2416158231fc0bd273e2d2c2f0888c8aa3040449f849f094a12a44f989e5264601ea080c49f020227da24fc49f13e20a2447187a3089e279224fc2890882238a1e2c28511c50efe22889f6839b073497743298d0a1a4c37640918196024405242d5851215c4454411b8c7e1ff4028c62313e900461e48051093e18443588329002218943d88a5880230ca414480930d6215cc2bb8327078a0a242b8863310be004420393a30c5205142a883c506b20b7c7cf83bf092a11c416a811b1ae6218c6d443bf8faa25c42424011878a0efc52c80111076028c24a841f0cc70b7c24243298512024c194449f87920a24044805880a30f241448051093e02240a4449f80a20f241448093093e0ca69c983950651127e14483c9012601441438ac905ea043431082650cc60cd20a4c8371b160f4c645405187920a24044805100b30f641e58c8480a315cc35883c90292127c0288a590c421b1c33b87d508ee0162363c577078a1ac414485710c4215cc3b880598d8e1902028c577078a3ec414480890ae61ac42b8801100b220ec028816d0d8f0a1c19a449f8aee0f1414485730d6215c48fe83bf0022015431092751076127c2acc4710cee10821e2c2890ae241a42d891fd00aa1b1a0a4c5770ae60f240a485ad0b62156485592a082930f2413f8623051215c442f85730266274c1e2801b02911f5693a849d03be4e823e9c01300320484041468986d64e8c34447cb82b2)) (q (ReplayFast.packedGroup 6 0x6544c589a70202208c04c89a508a2236c4a2844d132615a44d0800d21461d5c39f827d12c2254449885a5251a25ec104819b076611f400e4209821207dc88181951316269c080906121461d6c1b08099134a1a844d185a10c96122c3d5401d84fa003445582a70552007410491cf111a305200ec8ab0552198431183370612007425584070b6a145a0fbc099128a02645b08201017a02644d2844d01b600344c941a78c420d02084c099134a04242268992832b0a1404c8b60821304241a88982824f0a8c458410986ba18242a889a306b604241ab898a821325b408081f10132269422890850ea61d24084910b12f50426084811786ba0402084c35b12da41b43ac870321261d443118099134a208c304933f0e8615442b18407134610fc2cf864f133e219c96a908302124da204cc823013222a435881170b990266144809911b5045e14488db0af60266227899280f7055c02940578c0a1c9a002c01701322f3c02b83e10af60e3c308859d00f6049c2428125022e0ca45c58195000a040407f93cd24820d6c2dd81a1050a0d342668267157e0e8424084091e8212245574127802e026402b86110b3a01ec1948bcf0e4a0e3c2bd83e108f20d6417380fb1716049c0cac16d050a02aa0b6c2330b75049e5e7800500a60f14248407b802e02641f08471279a015c308924106522f3c392838f06b615ec0b686830d66049c28b85ed054a0a845c5876d06b201ea093c16d0d66005c04c83e108e24f3402b8bcf0e4a0d6c2bd81270b760d64119807b83ee01ec4a2416d802e02641f08471279a134c02b861124820ca45e7872506b615d42bd854102da1d9409385bb050a07dc133876d000a2b041ba87590f421b744a24127886e0d6427b409998be015e04c80170c863194241939500ae00341f185710b7623f421881d903a221fc5b08127032a0c4c5f7890508a22a62093c47d0906014c08381bf0201015e04c8c65272a190c2418179024e015c5b0419591fa0c746004057824e15c404c8643090605e400b83e918ca4e5423b903d168e1ffc6648057093603ac35686b3177624c41c7847d00c24edc25d8cf90cba33da093c0990c86120c0bc801707d231949ca8127050a24c49cd800900a633243e581571472171467b41278132190c2418179002e0fa44a8939b1991026600b854107c215ec093807301322514411939f017a2d2c300888c8133005c5e78099024e01cc49880050af60f842a081a7090611e444693cd273e06520d3c0731262014c0ab859d034e1744252939f24ce29e20d3c053020e0ed4080847d12e5049e04c80170af60f8417c85ba8133005c2bd83e1050a16ec5a388fd024e2d8418f809900a6041c1aa81008133005c5e7857b050a2d1c47e83e10b76049c5b0831f000a15c435985410072120c23f8467111a05a40d38bbb00c20262093cbcf02f225dc241888d0869020e09382b0802f08742a080170d0a1ac41588b77273e154c8d94017843a20ec00b8541010611dc30082b10dd244cc06e858b077e4e0c2a98127a73e2dda06ed133052218f2041c3df043a2f3c424817910761904312861d0c46242406e8127010508763218543090611dc3088b79072e11f4009801707be190c30481790bde40f410e8683126205e4004805312122d8c19187a50742040467a849f0bd50876632903d0c8a1d943108083121200220b3c03701010486239889081f30b1c1628dc481eb113c55d40f1a0ce189c80f408395120874128404d8d5a19c4303878280670f843b7401d803a000423f8033003a000423f804d196a13fc65b404d800211fc0148bbe806700b40188c8709fe322200ec01d001a15c4000802700661a4c2d885bd0b6a16e414593cb02ce282c4464033801a15c460a808102422f6a00ec001004e00cc4ea80bd0106007402684308107009c04240338ae200cc06286c3010500ce2b88033009a232c04180f10242183431f40338ae210d421886850d1a16c43c6803281e3190c019c5710a9222347e484350fa6013489783e501e240dc0414001875600cc07c802f000203d4321847d177d03e600080f50c8611f401985fc81eb2a047cf40339f3e2a0401980310002190c23e84ff1a6500067cf8001150203d407c83c907c60eac12e8457006234bc69a8d2b1a6e1d8c24483ac88af000437686f10e121a542448533075b17142a38c31075909761d580f51f3e03e41f193cd0ca22a04019802f0dda1bc438486950ec612242e2825d07122be21d5d26b0066297a07cc0f50ca23e7c0138243150203e423e91fb139e4d1a07cc4850a8618041cb842107ea273c2b888e522661c6401240f59f3e076c3858f9f01ea4e7c05f40f588e21c847cf8b350e1611dc34c87bf0ca22a0400080270ae202ac211842f171610d407c846b01ea23940e881bf07920e245f388fd074215fc58687450d3a47948ef854708ae0eaa390cf9f150211dc5a8847112551c2e7cf8a8108ee47ea380c5430bc21e1a328cf9f15021c042d68651051215c443247099a9a00bc6e247019f3e1ac454085cc8de336f40178d448ddb370c0178d4a8d2b350c0178db88ca30a2428e85270b5e1a5414485710ca11a565408701252e047a2d9c5b30b5e16c458a929c857f22a434a40c981920afa374c60122660dba03dc07b157e099c1ba87590f421b7427f84e10fe6) (ReplayFast.packedGroup 6 0x92e67a84ff0011039623e8c8301ca107c1258cfb19f2150447c8053046232ba072c541072e0394125c47119e106b6144857124f60dba06fc64b0d4a07d40c384db0572307406280df035908f605b8768845f0b8433a835e840f0cb458f80f2818b0ae496484af073d030606280c1032d06ae40d873d0945068e4c481fd130105ae1c0820682cb01b40d5816516c604320b2cf8d1d1e4b4c6ce40a185f20282027c23d009e1ae2085c6b305f5041635983c281b3047406c406d80da0414479844b0215041603688f3089e28ba036c06d02c9037e08287e5055502e610081d9016e02e485e406d8d9a05ac0368009094a2904310914101bd05ae1b886cd00e60c3418e9245141e188c30580df81be291a0b2c285144903f631083b681bf037c07e82c702170e2451c40fd81be41842528a410ad21c3206fca2f0952002418e8a0f20c2135c0378a4280db037c0368a410712216c3db81c281bf28bc36684a9145e01b4520837100e6008c18686ab21021d6421d87a1147a3f6c4e087eb2296291c0d38a4280db01b418690810eae1bec1b8807300461b3406f84a506c63fe407f93cf09a625ca036c30d21021d5c37d87530d9a04c41b88073004607d41b080cb01fa12941b18ff9214a03fc01584d3058e010403686d712e61dec4e084530346109c36740fd861a42043ab86fb0d9a07d425383cf2149037e18686cd064e286484084a50925024e30e85ec8103482c0e9407d851215c4319885e80ef113c22688dc806b00d4040868f0be5011603b8ea1008a00dc54080851f32012c25f40779502190c01b804516b201cc10b93911069011675083e701263da403e81710076053c00685711f3201dc0228ede81270c341f3864280ef3a840b5817102e601dc01d8f95001a0f241f18a811ef63e64189824b02ca1d7c7de8cfd0daa476c3fc822f0846121c7c38f8b04da03f452d81e880fb2a047cc8ea100fa3b7c1258313001a0f246d7803123721c3c388875f0f6616a40498f7b087e33f203ec10b00763a845408f99001a15c418f814f008b01f4001869d01be042c022803a863f003415dc57105750c4e29d92f884b3096412a82531915011629b8044858b193408c41918c421844359832f0c81042635f8109058a0642181cbb716b90bee9b98644858f0b1c1ae84dd05f6112c47a42fb851213742248a4685f30a2423242c789be0be414482c685f311244e042c78896237a15dcb37165600dc02580248573428c3c8909a8567134c144828505661b34512906109520e2451742b3889a10fc27886a700e60a1449d80cb09a613941c48a31137228b450f818721c60e7c83687590e061d44958833d21350a9e1c48932854b256c4ab86c712990836106852e85470d7c98e89a9066e2bca133c0730ae21cda078c0f10611097614485710c264e520eac5d503a9083632f858c83ab08340ea42518c121542127c01b0a41064e8318192843b2ccc2584209805618520fbc6db0cdd07161868a3282930524445419b827e0c0a0cac39d1815064615d82c71b6904961f88926822f014c08b8255049e36c208bcdc3048e374a084c03b00060ae435f40a1925e0f4c4ff40998ae2454c1c883f118aa11a41c98be080df0d6c02b84d300de0fc428780a121ea1a342dc8463099e17d40d0406f8512134c05f83d509c20df4092897280af015c14484d30212026408b806f05f6137c14292cd05c6195428084ff06b629ac9aa8107038a016c569816388c6123a08bc0570512066c03784450202015c0398289089a269404c8109022e2a6418b936700ae0a24222844d021202640378101022e2a6403989a50df6484c2324117888a1134144811721e62be208bc44500e60a2422689a503c20d6c3e8409980de015c1448099089a11147b8409980de015c14482fb09f62b6a037c0570512045c15880bd0212134c0c881f707fe01bc9cf868d09d2026208bd2eb0f0101be08482b109a6015c05e81f707fe0644357806f0caa13bc27484970a520262037c2b109a6042402b80bd03ee08040c8806f07fe0a2408b92eb02c5045e26982b10212015c05e81f7022e06520fbcfc90d1a42820cac201032201bc15883ff02c7048c1d341179186137445a40998402138c7ed405782120ac42698b77013219542d890fd0ef20ff42b885ff06d2015a04cc2b116ee15c408485010a0613fc2698099089e112c56c84e10202045c207800502c60e64143830d15660dd43ab86fb0f1242dc547832d061a007403190a482c70ac42b88b77032216c421a855703a2031485e409981321374222891e813304241598b770ae20ac426981170132001208bc1910b621be4231921909961a2c34083ff0942048c1dc93a32776121204cc40f0a0614042698b77056604240c88287121e0c341ba87570df624544778163211e0262084c11702121ee41448800822f07dc1448195088a113408b8afc83ef0654222844f022e24920cac19515aa045e26c811683370a1496641958896112426a891b05122ba2084c109089213742228aec8213104c226903a805f163c6d5401d8132269408481f7220606544c589a7020211344c9894521461d543d787590e061d4c22888db0d4215a44d0801d130619340fe92d9229e41c433685c3005e1f6c30c9154803b02644d2845111b611344c9800d25960d344b6810903ee)))) (q (q (q (ReplayFast.packedGroup 6 0xcc039857116a247ec9af8093050601241949307168e2d3c1c58ba317e2083207bc0f7009a03641f083ac81ef01cc05540d9809a01cc06c40f3a65e47ea03fc073009a01fc06cc20722a501fe133807f006e01cc2b88033077a013406180f3071a00dc03981db15020ccc1989075006615c42db80d914c20d7c360803f110e09d408f40d9806e2a04292874d0ab60764368876108ee064c1af407f82ea099c8a4804d018641d4039857100fe18e41f48fb101e62eac1db83c080ff01fc2ba804d00e615c401985410c761aec399903506660cc40618c1080ff00cc3999035009a0ccc19880c316a24d7c94f404d809a01fc09e817900660f9c039887f03b6319421a80f6809b01fc09e8179006e099c1f3903d00e615c4321847710fe183c0e680d9018641d41a4861103b6319421a86430a8600dc2b8814122ae1d3413d804d06bd050663285710da20a2c1fd810a827b0c2403f80c307ce25dc1f0854100e615c423c8483144602aa07bc4210b7501fe33380f7107601fc997813d102e07340bc887f0d221bf203fc0730ae2007c00d807e81ef190c2418668818708d406180ef0066120c23c8643111a150407b80e9027b00e40398571150202ac0bd813d114d03de11a80c30906223432180730ae20f845ec80aa818701cc87281410a8617841208331105203dc8b682af003e030c1a285e4848305042f081770c2217ea0a0c24102ee05e443f8643111a05041f286fc84834394019833117f900ce1978033046b01cc10380aa806708d40198240846b08d423e828100664e52189c53d06250a0614083c9046a00cc197832d066201cc2b8847f078a29f420f8471168e23f41d983e9086a00dc45d43c58b7623fc5a7840b0e8a1a7428d85c507662c342a385670f6a3fb47f782d68767076c7d8872c850311fc039823522a62ddc20f842f1f92076c8564235806611f48fd40338a820ecc438832f00e615c41e2862900e615c419784070a820f142b993a315020ecc23f90ad206a08d41dc84f708e20e4c20f828100650ee60ff85e30d2108d60398571065e101c1e283b915020ecc23f90ad06660cc421a823503fe15bc1c982b0878b2a042a083b308fe42b4039857103ba00f45a5915287730cbc203854107662a041968333066201cc0098019072e4ddc2788fa7046a0edc14542358ae208d41af43b7803e004c40943b387c215ec197807301560eb689380f2865f211423f832e87572434476832111b10ea61238ccc874f015c83043a5964a299a1cec4ad101e13644e143998512148a1c0c6591c4d0dee8c58ea086d301cc14489b5094a2c2a1b1c31d00a50d060398a1286530e841c488408613120c32140d38ebe034a141c11d0505044e16f82ab0c6600e45908813003e11740898ce2860b11b4965830a855718cc1bc89cd0a0e0d7a152c03905be02a41bc84831fbe0a8e5a8929e852f14ec11142458f2a1c5c37a82c902ae0912131c37905a60bdc19a9051263e4e5407942598d2e0d7a120d3950e0247aa101c08f21e248720e7c6b100fa1fc20d1c739035a11c40d181c588fe014a0d1c02b02ae068c6bd8d770912010421c844b1fb20ea20d6c1ad083610647b041ad9b06105c6bf41a388363d142888f5483170f8401e87b10c3e062a0b6ce811d3210546a4414384b225a2091d30d0fcd046621a80aa81bb068c4ce40558372015409140c78c2218e406383290af60a2413f862f0ae605b437185450ae214fc31a85c909060a1c2088649077e13e40d685ef08ee071406e82290012050c45781ab09fe04620b6c639018e0a2413f85710a7e18d431785c90ae6144c3b886110482098a0a1c639039d031e0638639050a15c431786350a7e18040a18b77032a19dc1f08bd48287031c1a58357050a18d429f83890afa161c090c4e50131031e0a180c70c5e18d41948639051627540b6812106b20c4400482ab04024b2c0d0838901b610b405b856b11ce00742ce81570246014a090c6110c5e18e48a0832902860c440b680c705160d7c31c89d50556032c31786350c020e2410185170afe19dc090833721120e847778f611afe3d2c01484150e4505b6063828b028614fc2be8b5b03ba148c15185530c5e14fc438867506521844188816d069e0a5a0b6c62f0cea18d41af8c2b02d90a8e29f857d0c5e21c433a8635018e0a2c4ea80cb0286414419486390bde102c30883110556002414b834f185624ec241800100a6055c1bd82a505460bca14bc6110c6a161c1af8483074d073e155807b001105b631c853f000a1264473415f87b200220a1c6390c6a18bc06381430aea4a0492685e10a2e184433b853f02be4a042f0924d05161f341c4800502da239a0afc62f0c724a042f0815f0612073c0ef834b0749057e3178639069609020a1c6110c5e18e429f881f0612050c930863510e2116a063c62f0c7214fc1a08305018e207c14b8308818f14fc31c8341060a15d413e815f018e02aa182c78504ee2bc2063c0c71f91057e136815f0c5e18d431c853f077e19dc13b8304868309b40af83630aea18d413d834104ee0efc1b4436f996a344466b8c8686d318e4194861106220e24473800486c714fc40f834184fa226c055432f950205e2194ca810c72120c0bc4323950240d218fc53b0b290bee23e842083f307e40f788e8858f09246ea42ab88fa) (ReplayFast.packedGroup 6 0x156c1468a49024a02d4036843f147e28744de811a824b09a409289e1159607ac5504125851210fc0b789e303d62a8a05ac0730642046c039828920da1d4c395843f016a258a08dc941135a07f44c2410d80e60a2408680d70326285419083150eba1d0206bc0bd01ad0436010884b0c360c5c42740d990c203642bc811f16fd036613e823681af0f8439a40ad815a0d6c35680730622188c32080c70c8902b60278389000a02b4004800d034502b60278005015a03361f08642815b11f40d6404f801a2f4c06b80d9009e02b49cd8289007a0a24007800d19920be44db81d8815b1ab402780ad01b20a2400780730c12189409c80cd129e287c086919b06b648fa066c00d27360a2401e8cc8809f02b45e9827d0512013c30486ad019a046c5ad8125273e0d6c55a817b0a824dcc5f5412585124cba08dc00d0512032c0f68cc910410336828811a809f0364056800d17a609f49658289019a414411f804f0a4e0f5462f8124819b01cc06c812f001a2f4c1448009021a33240ee80cc825f00349659356815b03640068bd304fa4b2c1448623274a047c0568a771fcd02b6183828d274a0a240078073015a0a7c1549357024a267453a89ef157a06ac57386a708390496039935712760a2400786a1025e0dd43ac87a1051203347fc87eb074e2104092837c819b0a24007843f00e61c6c9cf8b7f03ae0332097c9dd13120e941f7927e815b0894039893b0512003c05f80ad259a277455e8a9f156a0494353812f220e2ae43cd83ef229502b61128289001e1aa41ba87530e9204c409780ad13b6298c17281e1154d04c6144800f155a0f542248fdd15b2049489840ad8512003c09789db149610fc1e38aa5015a1cd2097c7490c9a44ec13989c681b300349658073068209ac183829f051a0d641ad80bf025e0c8406c412f93ba2af40f58a9e825b0a240658821273e0c8455a41239992031c0918cfb075232f2091d30f024504ae1d7846682430bd420d930081c70b4c2f440df85a617a43b940d58442347a066c5b50b722dca044c00d011101463588265207a09fc02840af831a13fc405407f89e60ac2007c07f001e01be1028048801f003c829807e801f033403f837900de02bc99d800f06a6120c5fc80c914e5033603f806f015e4cec007837913da01b425d8a77049902be1aa807e813f0034464407f813e0d7403f8b7715761aac03f891d00de2ba499d809f001e4d2c3ac8751015e108204fcabb00de2ba457684d7019a27b406f809f15ad033655d8aed00fe24742258ad700de2ba40078359069e29cc3a78aaa815f0d441f591231555027e0378ae915da2aec00789ed1e0e0ae204ec00d259600f49ab407f957601cc4cd806f15d2048406a8aed267627b4355835b14e609ac08385d92509003e03f8aed001e01cc006899b013a2aec06a84f3040204ea04ec285001f2ddc48e81fb00fe2bb4269806f15d2102c27989ed001e2aec3c582b9013a0e7c36385810a721104343877507d9003e03f8aed123a102c27989ed00de2ba40c381fb0d46134c13d8a51001e0d9c057809f21364b243be83b11242175c29c85d301c612347f881f308bd027e0fd87970e0a06ba007c07f15da247427989ed019a027c04e844100de2ba40c381fb14a20d9c00787eb02561b3c37f812d00de2ba425285db15ca0644539412b89e627b403f8aed123a07ec220809d013e0334528800f0fd604ac0968131025e054c0a88ae5152a2d8c195847500a504b6019899a801f0d9c0378ae909e627b40c3840b00fe2bb435184d3117a23043cd879d0e561e3c36787af21364b240718455001e04dc096813515ca266c54a8f97206e18b47f4400f870a003c8a787770f920fb42d3827080ff01bc57484f513da061c0f884d302c62474039899b00fe1414142835b157629cc0cc837682c713c4902407fa0c201fa06fc1ef183a0ae420a839e80df037c48e82851576058c0378aec834f0fc4606850e82c72474039899b01aa048645f800d01af2324100800d027501be1428abb02c622fc83083a700de035c539812113d9058e039899b094a069c572412180e6266c32a84e7001a07840b18ae481bf032c090920481ab07d4352866506e20ddc3ac87030f4227b406f878b0fd6138489b84a50362071c572815902ae086c06a82351239037e0fa86a506ee1d543d787590f4227b43f584a515ca037c574821b041a072c5bb8235801a4b2a106c2432596454a0e5c1cb03ea1a94332837106ee1d6438189ed0f16138486584e521162aaa0e5c1f50d4a0ddc3aa87af0eb21e844f687eb094a2b9431080df15d20fc488e846309a1037e3d087eb0ea21c0c0fa8361030e4b5406f8151019a072a103c53b0d6d0766159877e839b0a240368073089a284a0c9c073051228541348741063210ca0bdc073051226ac0a08363073505be144843f159d050614482608123102c048413da3ba10542c090d6823f00349cd8746817f037449e400d801a275403980bf017a4c9c0ed8430823315ec54e40f78fe20ac206cca1b146207f44dc40c3897a13da03bc077068d03060608fc881270c5c89c407f850a2aea026c04902de0134241864300e615c4446915303162f62026c483009205bc0e880730c8622341f08118809301fc241804d018641d407b807f02e203641f48fb107920cc423c811d0666)) (q (ReplayFast.packedGroup 6 0x10c35e8e131baa16fc23880a68083153c0068289019602cc04880b11e16347c7bd8f950a12010402181571f0e01ac2df86d308461d7c2cc40b3801a032c7508cbb1c9e3a4c73c820f011e055c1c18041000e01ac36986d90d6a1eb4081850c8163005c00680cb0122347c7bd8f950d7a01040ab8edf0cae037c34e409185120b243ca83390e2e173c37391330ba2400c04840a5801a032c6d08d371b5e3534646809d8a7a0912038c00d08fe3e7a034c35b0cf2024c006801700e6338c31185f90a9e027433992cb15a209f435686650512032c23f932f0a820f24038803b014a106c96d813d1b66325403486bd0b7e11c46e480a781be285a052c017001a032c6908c790d7a348c06f814b1a4d01c6332800d04fa0d44356835b2596005c0398ce315a219e404986230bf2153c04e8289265e0f842a083c900e211fc05280b1014e160c05982c90f2a0c7c3898fed0892166a059cc8f02ae368a058c4d30cca032c20d92db027a01a420f810104a2041c53d812914c9029600680cb014a106c96d8bdd1c9502966a3815718f501c623f80a5016601c40588d468167005c00680cb0076348463c8d2b0d7a0104691865701be401a058c00d002e01cc67182e9019601c46a78c7b1a861f6c0208d3f00d6098c3f486d31a76034c6a24071802e003406580b1191e363c03880410526195c06f86ee81630b2419c80b50b9e2dfa053c00d0196349463f8d6b1a7a09146b340a580e6032c20d92db027a007420f8068813b003406585310a7614e48d98cbd1d2a11fc1f0803b1a9e39441e48f9f1cf6055c0de40938cf2005c039835b19c6188c7ef402585120094007405f888e009202bc00d024100a600680cb08dd009600b8285061a01cc144802513562ad40fa86a9256a1d643d0843f00520f541ae89e700ae1c6c8a5825115b9015e144802907aa1ab41448609013a4dc2014c289002e0a1455a8073116e0ac4186800d013e279c72a871b25962d8c10d845505e22b72012c00d1fb60a1403986a7004a00a453383a500e6005c1428989001a3f6c4ee8289259a0684965830d00ae2ae426c93810f3e1bfc1f7878f16c6115425a87fa805300340d08fdb004a005c0398285066a11245e992cb061a42043a987490052040402f89ef0d5a425c4f5860909e20d447fa84210722276c9cf83f304263f7414688d280bf00347ed8073002e0c3484087590ea2068496582890cca015c3fb89eb1ff2250c5b184550ff60fac259405789ca069a014c017061a42043ac8703001a3f6c012827d08922f4c039828512764b2c02b866509c2024c0c080a5051a017c01480dc814b005c0398285066a188c05e82890616482c53b843080bf005c18690810eb21c0c0398285001a3f6c49d8449004a015c27092cb0126060413e8423051a00a417180a5211611f402f40a58cca005c18690810eb21d44381828500e6032c4cc88d505724b5419e80c480bf0a24079850e8053138400b830d21021d6438187570e761bec3538449019606cc88c871f020e071c0c1802905960b3c052820b0a7a1af436f83c710d2281402f86b48127005c1868e5500e625ac2528a6f04362d8c19d8a7080af005c18690810eb21c0c13e8057014e024c53a835114c5029e039899d06a22602049c1e12702024c12883511551024e5568ad915ce20745754057801a0684039809314ea015c4ce4093830a005c18690810ea61d243ac875100e60a1419a82e9001a3f6c0d0809314d625ac84b8a71105e136432784b71fba129410f4093802e0c3484087590ea200340d0807300ae0b8c2789097084226641f58af680af005c18690810eb21c0c0c2833700e60a1419a911903c24e042698057034e04cc5714025801a09f42248fdb259602f400b830d00e60a2406582b505be0d341ad8f9f064e1ae401290810eae1d643a9873f0e061cac0588a9714a62ab446289ef133a28c442b80930b4a3fdc177826f15ce02cc14a821b014e1c1a058c017061a42043a9872b0892033441c883d138e26e44eb89db0b4a089c7fb864d04e609bc05880b3052a07948de8d22819b005c18690810eaa1ebc3a987490e561d5c39f86a70892032c27080cd1496286c54285a5044e3fdc0e4826f038e19f48718af31585033600b830d01964b640fe864d058a431c3f291790f9e465a012c017064e00341ad834d04fa1a9c0d08bd325960a141868289259a29345488abd150e2a7c84685a50c9a0d9455b9357077605141c98024816b01cc14481e6815b0e744078a44812b0a241e892e8809f0a2404a4017815a0034142804f0512005c01e82d90011005e056800d002e0a1402783c900e60a2406583cd0a82148c0ee80c7265e2dfc41092371356019c67d80e50c0610841ea835d06b61ab42758afb02f502b600692cb050a013c1e48289015a4e9408f8a7718ca01cc144812d273e26aa056c3c9039a11343a04017850a013c2228285009e0f2400b404f815a013c00692cb01ae02d40048005035a068c23e80cc816b01cc18882330b0a2b4408f8927273e1a142c48194815b0a2405680d700e6251405a8009000a00340d6873902ae071206bc389009d02b605a80ad009e317c06c800d00e64b2c3f780d700422174427882d2606395206cc00d1fb502d6056804f18be003403982890aea4b2c13e810d01b24e9414f8307044a) (ReplayFast.packedGroup 6 0xc8c0df415786fe116a0a9cbf90909054611d8056829713cc2424149963e01a2020c301008105162ef865f008503d60268178802f03d400b41418b82345c65b888319b1025e04b836c827b09dc02b40c19942433c704400d801a0302000c0010f2504ee000888480ef000403b4139800221ca09bc001075504d600081f880ab003402a4133801a1baa098c00d0555044e00680010225042e006810a820b0034082412f80022c82096c00102d5026600080988257000415d412980021b2a093c00d057d0496006834282430034218411f801a0f0a08dc0010be1043600087ba820f00341df4103801a1a22080c001034903f6000876681cb00041874097801a025a06fc00d11a502ae00080aa81bb000431540db801a1b2206cc0011111035e0008c0081a7000447d40cd80022dda065c00d171503160068b7a817b000447e40bb8002085a05cc00d110d02de0008834816b003429a40638002018a059c0010b7502c60068628814f00045a340a5801a1a7a04fc00d13990256000876a812700349e54091801a4e8a047c00d0b55021e00690da810700349b040798002116203ac00d270501ce000934280e3000494d406d800224b2035c001241901a6000915280bf00348874059801a0e8a02bc0010515013e00088dc80870034297404180022432014c001123d009e00088ec804b000448b40178002244a006c5710003000401280270816080400b800d00e60a241c780410a963f6c06d8945005202dc3f1833f08062e7459d4041808211c4012800d07d20004013840b05123f6c0e186f700ad01060008201001a3f6c06d80b90053009c205886f0872233a013c02507120034000820101b602ec013920b016e3f6c15692cb034210b41448073004a0e3c00e81c301fa013c17584a50ca5009e000800d0402036c7ed82ad0512005c186807306f22afc012838f106202e4269801d119a013c2528ff8804b0004100800d027600940008201002e00347ed84f3013e06844b98a5d042a0e6443e9287090601e2010c80909710006010802700e6003400b8001050a0a24036804125960c340e180bd210e01c2013c389004301a4000c2850002005c013863900420ad416982df064e09f4828854b001a017c7cf8059008600a420d867b10c6347a02fc00d00be32ec29c8cbc80bf003429d853d1a3d01661498c7b18f205746404043801a032c01482230e2e1b9c8cb8cdd192a05746674029801a32ec6558cbd195a32a464888f1196100860148021050a010a000c02900420004021c00d002e009c13e846d0a964b2c2a0857500820684039828906be196c0938887080e2044899826320064aa411e93aa8003009c006801705be000419382d3056a18e42a580290792032c13e90510086016402f806b040e351a035c0cb083601ac124828f011e3aa2035ce951ce6392c71c8e590a720e0c2c1808f0a9a021a02fc3c9001a032c0ab805f25be0a4c0358539048a1b643cc8d3e80bf055c039841b0712007202cc01705be0b4c15a80cb007614e402c858300be023c20d9025051e1b7c6da8db103aa36e202fcd230492348202ccdc9049236ca021c017001a009c0108541064e0684020802904fa41442ba82d3110e0b7c00086390a964b2c9ab807312760f2405280d526320164021805f02ae0b1c6e2405f80e624ec00b80270c7201044b2895f126e257427f819c80b301cc14480cb0e620da402c8157000e06a40ce898680b337cc4318dc4808701cc00b80270ac60c342d285c7071211245604029802e009c012828903ba0a14010863900e6152c2a08a77265e2dfc4d58ab5088a019c01482b505a60b7c0008043001a240c45c82970e1e1c5c80a86e700b2344c672896f0f81016600680cb079601648cb8cd28087003464f83cb193500a600b8027001a18cc31d828500820c1412c846c804f010400681a12596005c03982890196009c2a1837905c20d7c2418337024e0cd47cf8ad1008600a49cd83e916fe00940a089ab088a019c0a488b915e63252021c00d002e0de401382e100820d7c23b81a100e6049c23e914325960cd456885430c6218dc14480cb00da010c02f81648087003414483e9071219fc3e681c2804f00349658017004e0b4c51b82df1f3e0ad4065827d0086439c03a930105ea37a402b852d011e465c14786e516ba1e6445040758106010c039828900ea0e341c4838f038628d4429812a810700349658017004e0b4c51b827d0086439c1bc8041061a194c1538075851211240364043802e009c006827d05be3e7c1698289004a010c67f920b0ca611340364043801a0f641eb8d1d19d2218c65c40278082005c1bc807319c6188c013827d06be0cdc144804304c600a403a81c30712025203ac00d002e0a24020837906be0cdc0398ce30c46009c13e804304c600a403692cb061a01a43f7838900e3112414c4069851201b422680248053003498080570051010e00b800d06f201040d082a2804f003400b8073004e3e7c03a82a48083005c039835b19c60104304935f16de0034965860926be19547fa862315a21ab41a8828926c2152c53b939f01060c2c210850b003e1312020c00d002e01cc1ad8ce30c464b2c56886ad04fa199433c86730bf2024c038806900e2005c0068289019611fc99783e10a820f2405280411bc637147058ca50536))) (q (q (ReplayFast.packedGroup 6 0x34010835b0b2600a2035c15b00f500de2a080c700d5008629e82230e263fb438b86e70e1e3f14010887922ce45ac8d8803681771504241806b007a01f605d804480d70de4035810480ab423402a406797e606e2032c06500ce0072020c07d0712005e020844d002d034e02280a5014610f40a2822e819f0114136836e819b48d43a283dd07f1006600c8e6b02c63da203cc51d0a4a1554085403f85ce0424006401d807e01e4224801c80f30e2403b400d80f20e2400640c3913600c205ec4c7090902ee8938080816f48741a980aa81670ff41ab84f6816314e407b40ab84da0112014c02908a2003a053c15f02b90006000810e814b000409e404180020102051c00102a1028600080f4813f00040a4400f8002003a04cc00101e50136000804c809300040244077800201da04bc001026902560008098802f000400b40938002046a048c00101f900f6000803c81030004055407f800229da03ec00101ad01e600080d280eb00042144071800202ea036c00103b901ae0008b5a80d3000405940598002029a02bc00101290146000806a809f00040344047800215f2022c00100ad00fe000804e806f033c87c4031800204ba00fc0010199003605e800180020e24006401983c603e47504001850e0002001d38724e1000600080032729004e30485f680232d745d98302800716b42d78001012647aa000c5c90022004c072800100060cc406c82b50ae615dc20380910c9202c418680c7003208a454082df06b2121409c86a51f361d543d787590e061e8403684d30d8e1f94839894305e20ae460e92b10ba60b743fa82091961000e008801301ca000420385770ae6003413f8003137e10842798130800700440728013000202c409c86a5061a04047cd87590ea21d5c39d85730aee101c048807d018e02dc00c8a81001a102c2e08131033e3e9c671801f08420fac34d87a701be484407f80370006035414982d10a7600c40c48f091e0a337477b84611d5900de09c803709da19ac607403780da04e426b847b22460f3c09d401f89e60032000c0c7016e2a042bb86b1001a102c2e0816b023e1ca43208123263a15fc31185390b2e1f0c373800102020c6c370815d204a26a2000c0b7150205ac98e81230ac21ac406386410e5215dc2b9800d06b604e4335835912fa041c1f5841f00da0ae468080008033006435880c70c4a1ac400c80c708f213f403a8011001a007c1fb901105ce0424080401f8ff6003200cc6b109fa01d400686330ab1004e2bb857300221ac400691fd278a0064310836b014a1fec9e285730451004635887f10026007c3978010803f003403f87fa8023004c00886b10fe218cc2b985b1003e1f5428a401f8d6200343f885730aee16c420380910162027c06383f307ea107c21587a7090a0154089401380221ac400687f10ae615dc2d88407012202c404f8633018e3cd421a804503a6107c0ef811100ea1e9c185833509fa198a008c6b1001a1fc406385770c4a047c1f98078801b003435885cd0fe20b54158400d801a15ec424400d8af615045408f9f0b92004c00881290562028417685530a2a4e84856863300b2077c24e8471001a04c442882b5003e103443a816c803f018c0a040138232004454e80c7031604a2008c01f008e09fc040801f0026011c3d180370b6200fc21a80110ac2028201fc55300e2062a008c0470f4600dc009801f109205e4143800503be028498e841b05e60044509861704d5007e02387a30142011c3d18013006e01446644013808e16c49ca80470b621e8c0098287007e028c05893d280270a1c023827f0102172c2d8801306b20d6c04b80c3080d004e02385b10f460cd40b785730c6615dc3f681030026006400f8a590195025e02387a30b9618e42d886330cee0dac03a85770bce03a2023c047012e0b8409282b081b74c048118de8812f025c12e8046812f15ec1584047808e0ac2042c55d2151011e2bd8911008e4daa039c05b00dd011e1438047065a01cc042809706be22ac0198a3a812f0944042c28700e6011c19684012682100c99585250a3e14ac57a85e506be00cc06d4073808e403c08e81ff006606fa023c287066a1ac431186470cee10142618013003e011c04b9255056201d44e58126808f0a1c35883350c4619dc202801f0c8e01cc02387650de630ac22d851902c20d7a023c2870d620cd431186770b5e024c2e4804680e709fc11680730d6219da039c27f080a006485385b32729011e14383350d622e4201bc037010a011c0398fbf056102b608680ac82df0cd42bb807d24fa1e1a0b5c6b104fe01448288623018e1902086c84100ca043207bc1a90cd603da041c6090105059e20d822b204905960198484811313c41af406f82ba01bc5408a9c80df02ac0ed912700ae01bc540808902ce319412741638592014a0aec24b08fa11fc0298cfb19f232bc238823119e104962bd91ea81074d7c0418b6e821f05cc02440a38b62073a03cc7a30145011628f80788057011468f40078056001a04cc0990199041e048821c81ef0b0408740ed82e203b203fc5c9092901e6295812480e318d4083403f81ee06dc0ff807f007e01e413f811100e101fe07b807f0d62047408885b10fe210d481a83b881ef04740ff81bf031e4b0c0ae86b101ee1fc49ca91fb241e0bea0aec1ff023a) (ReplayFast.packedGroup 6 0x6e022801b0057226c040401b803611fc1bc801b000e0ad4015847d003100ae17b803306690066022826d000e006491a401b8006001c15a830d06f2010401387570e76020c00d80ff05960b4414685ef16a24a7c02680390151006e00382b506f20114136801b19c60bdc31180150c6e1834069401b8006020c18683790082009c3ab873b07920ad40a7832d206a3ec400d85ef08ee0b3402f8e8f1cea411c744401b86f22d4494f87d70909005634e80150033000c073869d207e0b5a00ac0031f3e32f46488c7b195a02c465b4011800600ec3358dc0800f003459a800d05a60b7c170801504da001c0018c7b197a32ec65c8cad19222ebc6554007800e0064008903f0006392c7288db32316390a00cc0031d3a40fc726401180063a4c72f837b1b89001e0018d211a9e34fc6a5918b1a8d000e00280250006001c02780110906006a003c0050006003400a826d00960092001c005000600341ac837900620114012826d05be00b47cf82e10626088c3878fc500a2089438a87ad061a010401387570e3a00641938fb1000e095c0158047005d00ae01683e900c5001e003802d0056097c01e902319ba333c8c48c94805f00b401b802f0b2203441c08f91013a3e62018c003001a00941bc804504da0b7c0168f9f05c20c4c111870f1f8a01441928fb107d20122001c005056a000c1bc8045000e00e42418031066a11fc0548b5123f6188c009929f011e019c17e827880630134001c005004a006402a8379056a00c42a183350c1218dc318805d08ee000c022800700c2010c44d8068808711dc2a1837904ea0294051823905fa13e4021838f0cee021c04d813280c305f4024405d86f20114003835f01a61324814814480ab0ad401884770a860de4003802d08fa40d4399808b0c120d7c1d080b9260e38842af825701820af4673405386f204fc86480a501460bfc05c822e80a300b46f49301243a0bd2018c007005a1d1412b81c080330e2400c82b500620d4c022826d004a0014025c02d02860144025815c803300c40068019004a013e016825504ae0572023c065004900c60028047056a00c4136802d064e00940248fb101b60bd2023c031009e05f40298ce31fc211e40234053809a4e1c023c477008d013e0188049a24e013a023c00d000e00b491a874504ae0092015c007005a00ac68d8ca5231233aa01ec007005a323c63c91891901006600d80050031006e0038109018e00f200cc4830023001c1088b94801300e408a8081018a015406540078092001c004800517de0d2c8b64009800e0124006837900320d5413d834b17f200248844007802217842a180450f0a09b40208049005a120c7cf8477001a0014105847d003605e4012814306361ffc25d806f00a606a4035825700ca001c7b28ef11ea601741c380e10405006e30485e501c60d1413c819706bd00460238049000a011403082f7002200e407791fb10250046023804900c20bdc002802d00360044012401b808e012403082f7001a0014164801b004901863df8335009a059202fc35f22860ca200cc005005a0ed400c81e300a60b246c282191ecd0146016825504a6336c8118d1a809700b40a182571eca408c778404985b60b4c023c0050c85006e016801b04ae2e9a01fc69d0b8a1d1201ec2b7170d00b60168024806b226c027402d805a005e00b8034806f097c9968026806b076c03e402d8256001401682b500b6282c03781f70d8a09541238ffb0e1e3f1405b8eaa805b00d40958005001a016c505806f0586045a013c3730b46025a012c059071201c2010c00518bd007600e80210c8611f405740218d66012c075401d84f633245f78079047d006e6e18dd30492328a00bc205009100561a98044801304fc1028177027e3fa40cd8b9700120d2c078400981de02140ab400580120f84002835300f9001600b80090a82031c44683e11502003400a800500d20164893824f085e011404890a7020a0d2c1bf816901664c742ee84170191005e00483e106f201f200ac3890013031c01b807f017615045408009002a05e401f801b002e00340bc80a7009e007c049841f24720a8414880b4802f029c03b831d002d006e05d801500360d3405e888d00fe4e9491c81df028e296421a804e8037005444680bb007e002403f8bfd274a48e40ef814714b210d40284015801202ec540801b001a005401e89e8802b005400d863b01761504023803d084a121414e856d0982404200ac01b0c6618ec0048037001a02ec540803d013227a42fc8014803718ec2a0835b008e00f404c8425069a161c04a84bd085e013a00ac0bb0a82011c04c842508b60d1400a80fb06be052c1cb4009801201fc061804e801302ec54081790012006c0358076803702ec01f828d150205e4004803702ba0ed4006835b06b20d3405f856502b221ec6528c950156408a004c03701762a040048cb5193e344c16480ce8013003c03f80bb1502002401e801b004e110c51491270061006e54080bb00fe002400d800f007a01840189127087e009200dca81017601fc01b80090c7615040238425013200f40368633001e00c400d8331003a110c893899480370edc00683f908b609e41a29251002a006c07d81d1215a0e5c02f808902a500260bc8561129e00fc1468009001e15940aa81e3005a00ec6f08e1d1a62)) (q (ReplayFast.packedGroup 4 0x59a004c00d000f0084000c007002a00045ac400786f2004c00a801100060054009800b00120d3c1ed835d000e484400c86310c6e27140be801f084219dc03a80950299006615a8bdf0199002e0098015001600260da8483003e47ec004400b80260054005801189e6007a005c013069e00541ae8029033e001c0cb9211001618c423b849d00360e5400f812100ad002e001800f056a12143f487450d3a039c91a83f90022114400540138032001c15a802309062fe423f803916a2004c054929e804700640118027002a00d4022402780060c341128041004a011c83c8026804700640118609002a003c00382b5008a0cd401a82f7007d008e00a8019000e000c00780290d420ad41af812d061a01040228025066a3e6c01a87570eb2089413a82f705fa1c74381825b03d222ac06e817f015a446403b4019809a000c1868041004e1d5c39d8045002a001c81a90ad003217bc2a182cd051a014c04f4019800e0ad400c8033065a2ff200ac379002a00ac0018023008a010402d830d044a09d407680270eae1c741c4825b00b100561bc8014803700b40224015805e00541c480c300d1005600d8007056a011419a826d04ea188c17b82fd00ce06ec00a8637008500be00d81ff023a05d4019921080370de400d402b80560112016c5b704f1) (q (ReplayFast.packedGroup 2 0xc81f8008801f003c2288136802301040068025000e0004032806f064201da002c0050039003600b80a1000300140004007800a001c00a801d0049000e0018d408017000c735400980063912003c009000201cc003800d00820c6c01240098012000402080250636000c0ae8e691cd639146a0808d0a66) (ReplayFast.packedGroup 0 0x600040028024800702ac0068001000e0044007806f0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29533 : (runProg 6 (evenMask 217) (s29533,get4 s29533 0) p29533).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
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
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h48 h84 h86 h88 h94 h98 h104 h106 h108 h112 h124
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s29533 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3994,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z786 79),Z5186,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1918 u97 97),(R (R Z6332 u85 85) u108 108),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u124 (R u106 Z2994 106) 124),(R Z7116 u118 118),(R u124 (R u106 Z2994 106) 124),(R u124 (R u106 Z2994 106) 124)⟩⟩,⟨⟨(R Z188 u84 84),Z4387,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u88 Z1216 88),Z5563,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u106 Z2181 106),(R Z6718 u70 70),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3248 127),(R Z7268 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z462,Z4823,Z462,Z462⟩,⟨Z1381,Z5815,Z1381,Z1381⟩,⟨(R u48 (R u40 Z2468 40) 48),Z6852,(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨Z3452,(R (R Z7466 u85 85) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z619 15),Z4992,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u88 Z1649 88),Z6118,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2706 49),(R Z6979 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3701,(R (R Z7810 u108 108) u118 118),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4082,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z888,(R Z5259 u84 84),Z888,Z888⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z6442 u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u127 (R u124 Z3050 124) 127),Z7167,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z262,Z4490,Z262,Z262⟩,⟨Z1265,Z5655,Z1265,Z1265⟩,⟨Z2241,Z6744,Z2241,Z2241⟩,⟨(R u63 Z3266 63),(R (R Z7292 u82 82) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u106 Z501 106),Z4868,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1411,(R Z5972 u85 85),Z1411,Z1411⟩,⟨(R u113 Z2527 113),(R (R Z6884 u70 70) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3517,Z7604,Z3517,Z3517⟩⟩,⟨⟨Z676,Z5023,Z676,Z676⟩,⟨Z1783,(R Z6170 u82 82),Z1783,Z1783⟩,⟨(R u63 Z2811 63),(R (R (R Z7029 u70 70) u108 108) u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4166,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z966 u84 84),(R Z5300 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z6596 u118 118),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u124 (R Z3120 u108 108) 124),(R Z7187 u82 82),(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨(R u79 Z341 79),Z4579,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1298,Z5719,Z1298,Z1298⟩,⟨Z2338,Z6766,Z2338,Z2338⟩,⟨Z3324,Z7340,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z545 79),Z4913,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1471 u30 30),(R Z6024 u118 118),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 (R u98 Z2570 98) 113),(R (R Z6905 u70 70) u82 82),(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩,⟨Z3577,Z7656,Z3577,Z3577⟩⟩,⟨⟨(R u15 Z726 15),(R Z5070 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1813 u97 97),(R Z6218 u82 82),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2859,(R Z7049 u82 82),Z2859,Z2859⟩,Z3814⟩⟩,⟨⟨⟨Z158,Z4318,Z158,Z158⟩,⟨(R Z996 u24 24),Z5518,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R Z2108 u42 42),(R Z6678 u108 108),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3166 127),(R Z7226 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4758,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1327 94),Z5767,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R u48 Z2364 48),Z6809,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3373,(R Z7411 u85 85),Z3373,Z3373⟩⟩,⟨⟨Z589,Z4957,Z589,Z589⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6080 u70 70),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2645,(R Z6931 u70 70),Z2645,Z2645⟩,⟨Z3644,(R Z7683 u118 118),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z752 79),Z5140,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u98 Z1847 98),Z6272,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u113 Z2947 113),(R (R Z7077 u85 85) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4010,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z811,(R Z5224 u84 84),Z811,Z811⟩,⟨(R Z1923 u97 97),(R Z6346 u85 85),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u124 (R u106 Z3003 106) 124),Z7141,(R u124 (R u106 Z3003 106) 124),(R u124 (R u106 Z3003 106) 124)⟩⟩,⟨⟨(R Z192 u84 84),Z4418,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5599,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2191,(R Z6727 u70 70),Z2191,Z2191⟩,⟨(R u127 Z3252 127),(R Z7279 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z476,Z4835,Z476,Z476⟩,⟨Z1392,Z5836,Z1392,Z1392⟩,⟨(R u49 Z2509 49),Z6862,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3462,(R (R Z7482 u85 85) u108 108),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z630 15),Z5002,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u106 (R u98 Z1749 98) 106),Z6134,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨(R u113 Z2738 113),(R (R Z7004 u70 70) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3719,(R (R Z7835 u108 108) u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4110,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z924,(R Z5269 u84 84),Z924,Z924⟩,⟨Z2015,Z6472,Z2015,Z2015⟩,⟨(R u127 Z3061 127),Z7171,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z272 u22 22),Z4518,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1274,Z5667,Z1274,Z1274⟩,⟨(R u48 Z2260 48),(R Z6748 u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u63 Z3273 63),(R (R Z7302 u85 85) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z506,Z4875,Z506,Z506⟩,⟨Z1426,Z5984,Z1426,Z1426⟩,⟨(R u113 Z2533 113),(R Z6889 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3525,(R Z7621 u118 118),Z3525,Z3525⟩⟩,⟨⟨Z689,Z5030,Z689,Z689⟩,⟨Z1787,(R Z6182 u82 82),Z1787,Z1787⟩,⟨(R u63 Z2824 63),(R Z7033 u70 70),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4198 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z973,Z5418,Z973,Z973⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z6612 u108 108),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨Z3124,(R (R Z7194 u82 82) u85 85),Z3124,Z3124⟩⟩,⟨⟨Z349,Z4598,Z349,Z349⟩,⟨Z1308,Z5729,Z1308,Z1308⟩,⟨Z2342,Z6776,Z2342,Z2342⟩,⟨Z3331,(R Z7375 u118 118),Z3331,Z3331⟩⟩,⟨⟨(R u79 Z556 79),(R Z4923 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1499 u85 85),(R Z6030 u70 70),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u49 Z2598 49),(R (R Z6913 u70 70) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3589,(R Z7662 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z735 15),Z5093,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1818,(R (R Z6228 u82 82) u118 118),Z1818,Z1818⟩,⟨(R u88 Z2892 88),(R Z7053 u85 85),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3830⟩⟩,⟨⟨⟨Z162,Z4331,Z162,Z162⟩,⟨(R Z1048 u22 22),Z5533,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2115 106),(R Z6686 u108 108),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3188,(R Z7235 u82 82),Z3188,Z3188⟩⟩,⟨⟨Z429,Z4765,Z429,Z429⟩,⟨Z1341,Z5780,Z1341,Z1341⟩,⟨(R u106 Z2381 106),Z6815,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3380,(R Z7426 u85 85),Z3380,Z3380⟩⟩,⟨⟨Z594,Z4968,Z594,Z594⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6088 u70 70),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2669 u60 60),(R (R Z6943 u70 70) u85 85),(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3651,(R Z7687 u118 118),Z3651,Z3651⟩⟩,⟨⟨(R u79 Z757 79),Z5151,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1869 u104 104) u108 108),Z6280,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u113 Z2956 113),Z7098,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4046,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5236 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1932,Z6418,Z1932,Z1932⟩,⟨(R u124 (R u106 Z3007 106) 124),(R Z7147 u108 108),(R u124 (R u106 Z3007 106) 124),(R u124 (R u106 Z3007 106) 124)⟩⟩,⟨⟨(R u1 Z201 1),Z4434,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1241,Z5609,Z1241,Z1241⟩,⟨(R Z2212 u47 47),(R Z6731 u82 82),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3256 127),(R (R Z7284 u82 82) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z486,Z4851,Z486,Z486⟩,⟨Z1396,(R Z5954 u70 70),Z1396,Z1396⟩,⟨(R u49 Z2515 49),(R (R Z6876 u108 108) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3489,Z7574,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z648 79),Z5009,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u106 (R u98 Z1755 98) 106),Z6148,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨Z2764,(R (R Z7011 u70 70) u108 108),Z2764,Z2764⟩,⟨Z3735,(R (R Z7846 u108 108) u118 118),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4134,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z936,(R Z5276 u84 84),Z936,Z936⟩,⟨(R Z2025 u104 104),Z6480,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u124 Z3101 124),(R Z7176 u82 82),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u15 Z314 15),Z4542,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1286,Z5679,Z1286,Z1286⟩,⟨Z2312,(R Z6755 u82 82),Z2312,Z2312⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7326,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4882,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u124 Z1436 124),Z6006,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2541,(R (R Z6896 u70 70) u108 108),Z2541,Z2541⟩,⟨Z3542,(R Z7626 u108 108),Z3542,Z3542⟩⟩,⟨⟨(R Z696 u30 30),Z5046,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1797,(R Z6198 u82 82),Z1797,Z1797⟩,⟨(R u127 Z2840 127),(R Z7037 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4214 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z980,Z5470,Z980,Z980⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z6654 u108 108),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u127 Z3151 127),(R (R Z7201 u82 82) u85 85),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u40 Z366 40),Z4674,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R Z1314 u30 30),Z5753,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2347,(R Z6781 u85 85),Z2347,Z2347⟩,⟨Z3347,(R (R Z7390 u108 108) u118 118),Z3347,Z3347⟩⟩,⟨⟨Z569,(R Z4928 u84 84),Z569,Z569⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z6040 u70 70),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u113 Z2622 113),(R Z6919 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3613,Z7674,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z744 79),Z5106,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1826,(R Z6236 u85 85),Z1826,Z1826⟩,⟨(R u49 Z2914 49),(R Z7063 u108 108),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3847⟩⟩,⟨⟨⟨Z167,Z4350,Z167,Z167⟩,⟨(R Z1153 u24 24),Z5546,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 (R u98 Z2167 98) 106),(R Z6696 u118 118),(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,⟨(R u94 Z3210 94),(R Z7259 u82 82),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4776 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1363,Z5791,Z1363,Z1363⟩,⟨(R u106 Z2391 106),Z6823,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3413,(R Z7431 u85 85),Z3413,Z3413⟩⟩,⟨⟨Z605,Z4974,Z605,Z605⟩,⟨Z1606,(R Z6098 u70 70),Z1606,Z1606⟩,⟨(R Z2673 u60 60),(R (R Z6966 u70 70) u108 108),(R Z2673 u60 60),(R Z2673 u60 60)⟩,⟨Z3665,(R Z7788 u108 108),Z3665,Z3665⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5157,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1899,Z6290,Z1899,Z1899⟩,⟨Z2972,Z7104,Z2972,Z2972⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4066,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z879,(R Z5244 u84 84),Z879,Z879⟩,⟨(R u40 Z1939 40),(R Z6432 u108 108),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u63 Z3037 63),Z7162,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4458,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1259,Z5622,Z1259,Z1259⟩,⟨(R Z2236 u108 108),Z6736,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3260 127),(R (R Z7288 u82 82) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z496,Z4862,Z496,Z496⟩,⟨Z1402,(R Z5964 u82 82),Z1402,Z1402⟩,⟨(R u49 Z2522 49),Z6880,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3496,Z7597,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z659 79),Z5016,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1765,Z6158,Z1765,Z1765⟩,⟨(R Z2777 u22 22),(R Z7024 u70 70),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3756,(R Z7852 u118 118),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4149,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z960,(R Z5282 u84 84),Z960,Z960⟩,⟨(R u48 (R u40 Z2032 40) 48),Z6572,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u124 Z3112 124),(R (R Z7183 u82 82) u108 108),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R u79 Z331 79),Z4566,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1291,Z5712,Z1291,Z1291⟩,⟨(R Z2319 u47 47),(R Z6761 u82 82),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3320,Z7331,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z531 15),Z4908,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1464,Z6014,Z1464,Z1464⟩,⟨(R u49 Z2546 49),(R Z6900 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3561,(R Z7630 u118 118),Z3561,Z3561⟩⟩,⟨⟨(R u94 Z709 94),(R Z5063 u84 84),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1808,(R Z6210 u82 82),Z1808,Z1808⟩,⟨(R u127 Z2849 127),(R Z7044 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3800⟩⟩,⟨⟨⟨Z139,(R Z4234 u84 84),Z139,Z139⟩,⟨Z990,Z5509,Z990,Z990⟩,⟨Z2096,(R Z6668 u118 118),Z2096,Z2096⟩,⟨(R u127 Z3162 127),(R (R Z7222 u82 82) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u88 Z396 88),Z4741,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u94 Z1320 94),Z5760,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u48 Z2352 48),(R Z6789 u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3355,Z7394,Z3355,Z3355⟩⟩,⟨⟨Z581,(R Z4934 u84 84),Z581,Z581⟩,⟨(R u94 (R u86 Z1543 86) 94),(R Z6056 u70 70),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u113 Z2633 113),(R (R Z6927 u70 70) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3618,(R Z7679 u108 108),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z748 79),Z5118,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 Z1836 40),Z6248,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2929 49),(R Z7069 u85 85),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3855⟩⟩,⟨⟨⟨Z178,Z4374,Z178,Z178⟩,⟨(R Z1181 u85 85),Z5553,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u106 (R u98 Z2171 98) 106),(R Z6713 u70 70),(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨(R u94 Z3222 94),(R (R Z7263 u82 82) u118 118),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u65 Z450 65),Z4805,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1370,Z5804,Z1370,Z1370⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6827 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3433,(R Z7462 u85 85),Z3433,Z3433⟩⟩,⟨⟨(R Z615 u108 108),Z4981,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z6106,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u124 Z2687 124),(R Z6974 u70 70),(R u124 Z2687 124),(R u124 Z2687 124)⟩,⟨Z3690,Z7795,Z3690,Z3690⟩⟩,⟨⟨(R u15 Z766 15),Z5164,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1906,(R Z6316 u85 85),Z1906,Z1906⟩,⟨(R (R Z2989 u42 42) u60 60),Z7112,(R (R Z2989 u42 42) u60 60),(R (R Z2989 u42 42) u60 60)⟩,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3998,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z789 79),Z5191,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1919 u97 97),(R Z6336 u85 85),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u124 Z2995 124),Z7117,(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨Z189,Z4390,Z189,Z189⟩,⟨(R u88 Z1218 88),Z5574,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 (R u98 Z2182 98) 106),(R Z6719 u70 70),(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨(R u127 Z3249 127),(R (R Z7270 u82 82) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z465,Z4828,Z465,Z465⟩,⟨Z1388,Z5823,Z1388,Z1388⟩,⟨(R u48 (R u40 Z2469 40) 48),Z6853,(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨Z3456,(R Z7467 u85 85),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z620 15),Z4993,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6120,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2707 49),(R (R Z6980 u70 70) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3703,(R Z7811 u108 108),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4086,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z889 u22 22),(R Z5260 u84 84),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1977,(R Z6444 u118 118),Z1977,Z1977⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7168 u118 118),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4494,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1268,Z5660,Z1268,Z1268⟩,⟨(R u48 Z2247 48),Z6745,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7294 u85 85),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4870,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1418 u60 60),Z5978,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u113 Z2529 113),(R Z6885 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3521,Z7606,Z3521,Z3521⟩⟩,⟨⟨Z678,Z5024,Z678,Z678⟩,⟨Z1784,(R Z6172 u82 82),Z1784,Z1784⟩,⟨(R u63 Z2814 63),(R (R Z7030 u70 70) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4170,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z967 u84 84),(R Z5304 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z2040 40),Z6598,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u124 (R Z3121 u108 108) 124),(R (R Z7189 u82 82) u85 85),(R u124 (R Z3121 u108 108) 124),(R u124 (R Z3121 u108 108) 124)⟩⟩,⟨⟨(R u79 Z343 79),Z4586,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1302,Z5720,Z1302,Z1302⟩,⟨Z2339,Z6767,Z2339,Z2339⟩,⟨Z3325,(R Z7341 u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z550 79),Z4915,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 Z1479 94),Z6025,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 (R u98 Z2575 98) 113),(R (R Z6908 u70 70) u82 82),(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,⟨Z3578,Z7657,Z3578,Z3578⟩⟩,⟨⟨(R u15 Z727 15),(R Z5072 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1814 u97 97),(R Z6220 u82 82),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u40 Z2862 40),(R Z7050 u82 82),(R u40 Z2862 40),(R u40 Z2862 40)⟩,Z3816⟩⟩,⟨⟨⟨Z159,Z4322,Z159,Z159⟩,⟨Z1037,Z5522,Z1037,Z1037⟩,⟨(R u106 Z2110 106),(R Z6680 u108 108),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3175,(R Z7229 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z421 1),Z4759,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1330,Z5774,Z1330,Z1330⟩,⟨Z2368,Z6812,Z2368,Z2368⟩,⟨Z3375,(R Z7415 u85 85),Z3375,Z3375⟩⟩,⟨⟨Z590,Z4963,Z590,Z590⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6082 u70 70) u108 108),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2647,(R (R Z6934 u70 70) u85 85),Z2647,Z2647⟩,⟨Z3645,Z7684,Z3645,Z3645⟩⟩,⟨⟨(R u79 Z753 79),Z5145,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u98 Z1848 98),(R Z6274 u108 108),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2952 113),(R (R Z7080 u85 85) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4018,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5225 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1924,Z6404,Z1924,Z1924⟩,⟨(R u124 Z3004 124),(R Z7143 u118 118),(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R Z193 u84 84),Z4422,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5600,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2192,(R Z6728 u70 70),Z2192,Z2192⟩,⟨(R u127 Z3253 127),(R (R Z7281 u82 82) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z481 u42 42),Z4839,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1393,Z5861,Z1393,Z1393⟩,⟨(R u49 Z2510 49),Z6873,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3465,(R (R Z7488 u85 85) u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z634 15),Z5003,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u98 Z1750 98),Z6136,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2743 113),(R Z7006 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3725,(R Z7842 u118 118),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4118,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z925,(R Z5271 u84 84),Z925,Z925⟩,⟨Z2016,(R Z6473 u108 108),Z2016,Z2016⟩,⟨(R u127 Z3062 127),(R Z7172 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z273 u22 22),Z4522,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1282,Z5669,Z1282,Z1282⟩,⟨(R (R Z2266 u42 42) u60 60),(R (R Z6749 u82 82) u85 85),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7304 u85 85),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z512,Z4877,Z512,Z512⟩,⟨(R u124 Z1427 124),Z5996,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u113 Z2534 113),(R Z6892 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3536,Z7622,Z3536,Z3536⟩⟩,⟨⟨(R Z692 u30 30),Z5033,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1788,(R Z6184 u82 82),Z1788,Z1788⟩,⟨(R u63 Z2826 63),(R (R Z7034 u70 70) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4202 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z974,Z5444,Z974,Z974⟩,⟨(R u48 (R u40 Z2045 40) 48),Z6616,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u63 Z3127 63),(R (R (R Z7197 u82 82) u85 85) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z353,Z4610,Z353,Z353⟩,⟨(R Z1309 u30 30),Z5731,(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2343,(R Z6777 u118 118),Z2343,Z2343⟩,⟨Z3341,Z7376,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z557 79),(R Z4924 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z6032 u70 70),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u49 Z2608 49),(R (R Z6914 u70 70) u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3591,Z7663,Z3591,Z3591⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z5102,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u40 Z1823 40),(R Z6230 u82 82),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u88 Z2903 88),Z7055,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3832⟩⟩,⟨⟨⟨Z163,Z4334,Z163,Z163⟩,⟨Z1049,Z5542,Z1049,Z1049⟩,⟨(R u106 Z2116 106),(R Z6688 u108 108),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3194,(R (R Z7236 u82 82) u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z434 65),Z4767,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,Z5782,Z1343,Z1343⟩,⟨Z2382,(R Z6816 u118 118),Z2382,Z2382⟩,⟨Z3397,(R Z7428 u85 85),Z3397,Z3397⟩⟩,⟨⟨Z599,Z4969,Z599,Z599⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6090 u70 70),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2670,(R (R Z6945 u70 70) u85 85),Z2670,Z2670⟩,⟨Z3654,(R Z7774 u118 118),Z3654,Z3654⟩⟩,⟨⟨(R u15 Z759 15),Z5152,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1871,Z6282,Z1871,Z1871⟩,⟨(R u113 Z2958 113),Z7099,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4050,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5237 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1933,Z6426,Z1933,Z1933⟩,⟨(R u106 Z3008 106),(R Z7150 u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u1 Z211 1),Z4438,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1242,Z5611,Z1242,Z1242⟩,⟨(R Z2214 u47 47),Z6732,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3257 127),(R (R (R Z7285 u82 82) u108 108) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u106 Z489 106),Z4856,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1397,Z5958,Z1397,Z1397⟩,⟨(R u49 Z2516 49),(R Z6877 u108 108),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3491,Z7575,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z656 79),Z5012,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u106 (R u98 Z1756 98) 106),(R Z6150 u108 108),(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨Z2767,(R Z7012 u70 70),Z2767,Z2767⟩,⟨Z3737,(R Z7847 u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4138,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z937,(R Z5277 u84 84),Z937,Z937⟩,⟨(R Z2027 u104 104),Z6482,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u124 Z3106 124),(R Z7179 u82 82),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u15 Z317 15),Z4550,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1287,Z5708,Z1287,Z1287⟩,⟨(R Z2316 u47 47),(R Z6756 u82 82),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u127 (R u124 Z3297 124) 127),Z7328,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4891,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u124 Z1439 124),Z6008,(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨(R u49 Z2542 49),(R Z6897 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3553,Z7627,Z3553,Z3553⟩⟩,⟨⟨(R Z697 u30 30),Z5050,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1798,(R Z6200 u82 82),Z1798,Z1798⟩,⟨(R u127 Z2841 127),(R (R Z7038 u82 82) u85 85),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4218 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z984,Z5472,Z984,Z984⟩,⟨(R u40 Z2053 40),(R Z6656 u108 108),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u127 Z3152 127),(R Z7215 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u40 Z368 40),Z4682,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨(R u94 Z1315 94),Z5755,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2348,(R Z6784 u85 85),Z2348,Z2348⟩,⟨Z3351,(R Z7391 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z575,(R Z4929 u84 84),Z575,Z575⟩,⟨(R u94 (R u86 Z1537 86) 94),(R (R Z6042 u70 70) u85 85),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u113 Z2623 113),(R Z6920 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3614,Z7675,Z3614,Z3614⟩⟩,⟨⟨(R u79 Z745 79),Z5107,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1827,Z6242,Z1827,Z1827⟩,⟨(R u49 Z2920 49),Z7065,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3848⟩⟩,⟨⟨⟨Z172,Z4358,Z172,Z172⟩,⟨(R Z1154 u24 24),Z5548,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2168 106),Z6700,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u94 Z3213 94),(R (R Z7260 u82 82) u108 108),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4781 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1364,Z5793,Z1364,Z1364⟩,⟨(R u106 Z2392 106),(R Z6824 u108 108),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3417,(R (R Z7432 u85 85) u118 118),Z3417,Z3417⟩⟩,⟨⟨Z608,Z4976,Z608,Z608⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z6100 u70 70),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u124 Z2678 124),(R Z6967 u70 70),(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3666,(R (R Z7789 u108 108) u118 118),Z3666,Z3666⟩⟩,⟨⟨(R u15 Z763 15),Z5159,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1900,Z6292,Z1900,Z1900⟩,⟨(R (R Z2986 u42 42) u60 60),(R Z7105 u118 118),(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4070,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z885 u22 22),(R Z5248 u84 84),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u40 Z1940 40),Z6434,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R Z3042 u60 60),(R Z7163 u108 108),(R Z3042 u60 60),(R Z3042 u60 60)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4466,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1260,Z5624,Z1260,Z1260⟩,⟨(R Z2237 u108 108),Z6739,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3261 127),(R Z7289 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z497,Z4863,Z497,Z497⟩,⟨Z1405,Z5966,Z1405,Z1405⟩,⟨(R u49 Z2524 49),(R Z6881 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3498,(R Z7600 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z660 79),Z5018,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1770,(R Z6162 u118 118),Z1770,Z1770⟩,⟨(R Z2778 u22 22),(R (R Z7025 u70 70) u118 118),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3758⟩⟩,⟨⟨⟨Z88,Z4150,Z88,Z88⟩,⟨Z961,(R Z5284 u84 84),Z961,Z961⟩,⟨(R u48 (R u40 Z2035 40) 48),Z6580,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u124 Z3115 124),(R Z7184 u82 82),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u79 Z334 79),Z4570,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1292,Z5714,Z1292,Z1292⟩,⟨Z2326,(R (R Z6762 u82 82) u118 118),Z2326,Z2326⟩,⟨Z3321,Z7334,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z539 79),Z4910,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1465,Z6016,Z1465,Z1465⟩,⟨(R u49 Z2548 49),(R (R Z6901 u70 70) u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3566,Z7631,Z3566,Z3566⟩⟩,⟨⟨(R u94 Z713 94),(R Z5064 u84 84),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1809,(R Z6212 u82 82),Z1809,Z1809⟩,⟨(R u127 Z2850 127),(R Z7045 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3810⟩⟩,⟨⟨⟨Z141,(R Z4242 u84 84),Z141,Z141⟩,⟨(R Z991 u24 24),Z5510,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z2099,Z6672,Z2099,Z2099⟩,⟨(R u127 Z3163 127),(R Z7223 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4742,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u94 Z1321 94),Z5762,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2358,(R Z6790 u85 85),Z2358,Z2358⟩,⟨Z3357,(R Z7395 u118 118),Z3357,Z3357⟩⟩,⟨⟨Z585,(R Z4936 u84 84),Z585,Z585⟩,⟨(R u94 (R u86 Z1544 86) 94),(R Z6068 u70 70),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u113 Z2634 113),(R Z6928 u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3619,(R (R Z7680 u108 108) u118 118),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z749 79),Z5128,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 Z1837 40),Z6260,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 Z2932 49),(R Z7070 u85 85),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3861⟩⟩,⟨⟨⟨Z180,Z4378,Z180,Z180⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5554,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u106 Z2172 106),(R (R Z6714 u70 70) u82 82),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3224 u118 118),(R Z7264 u82 82),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u65 Z452 65),Z4816,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1371,Z5806,Z1371,Z1371⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6828,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3434,(R (R Z7463 u85 85) u108 108),Z3434,Z3434⟩⟩,⟨⟨(R Z616 u108 108),Z4982,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u94 Z1644 94),Z6108,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u124 Z2690 124),(R Z6976 u70 70),(R u124 Z2690 124),(R u124 Z2690 124)⟩,⟨Z3691,(R Z7796 u118 118),Z3691,Z3691⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z5169,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1907,(R Z6318 u85 85),Z1907,Z1907⟩,⟨(R Z2990 u42 42),(R Z7113 u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4002,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z790 79),(R Z5212 u84 84),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1920 u97 97),(R (R Z6342 u85 85) u118 118),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u106 Z2997 106),Z7137,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z190 u84 84),Z4398,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5588,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6722 u70 70),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3250 127),(R Z7271 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z470,Z4829,Z470,Z470⟩,⟨Z1389,Z5825,Z1389,Z1389⟩,⟨(R u48 (R u40 Z2471 40) 48),(R Z6854 u118 118),(R u48 (R u40 Z2471 40) 48),(R u48 (R u40 Z2471 40) 48)⟩,⟨Z3458,(R Z7478 u85 85),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z621 15),Z4994,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6121,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2718 49),(R Z6981 u70 70),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3704,(R Z7813 u118 118),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4090,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z917,(R Z5265 u84 84),Z917,Z917⟩,⟨(R u40 Z1978 40),Z6448,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z3056 127),Z7169,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z270 u22 22),Z4510,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1271,Z5664,Z1271,Z1271⟩,⟨(R u48 Z2249 48),(R Z6746 u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u63 Z3268 63),(R Z7295 u85 85),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u106 Z504 106),Z4871,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1423,Z5980,Z1423,Z1423⟩,⟨(R u113 Z2530 113),(R (R Z6886 u70 70) u85 85),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3522,(R Z7607 u108 108),Z3522,Z3522⟩⟩,⟨⟨Z680,Z5026,Z680,Z680⟩,⟨Z1785,(R (R Z6174 u82 82) u85 85),Z1785,Z1785⟩,⟨(R u63 Z2815 63),(R Z7031 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3765⟩⟩,⟨⟨⟨Z113,Z4186,Z113,Z113⟩,⟨Z969,(R Z5306 u84 84),Z969,Z969⟩,⟨(R u48 (R u40 Z2041 40) 48),Z6600,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u124 (R Z3122 u108 108) 124),(R (R Z7190 u82 82) u85 85),(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨(R u79 Z344 79),Z4587,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1303,Z5722,Z1303,Z1303⟩,⟨Z2340,(R Z6774 u108 108),Z2340,Z2340⟩,⟨Z3326,Z7342,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z551 79),Z4916,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 Z1480 94),Z6026,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2594,(R (R Z6911 u70 70) u82 82),Z2594,Z2594⟩,⟨Z3579,(R Z7658 u118 118),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z731 15),Z5088,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1815 u97 97),(R Z6222 u82 82),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u40 Z2871 40),(R (R Z7051 u82 82) u118 118),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3817⟩⟩,⟨⟨⟨Z160,Z4326,Z160,Z160⟩,⟨Z1038,Z5523,Z1038,Z1038⟩,⟨(R u106 Z2112 106),(R (R Z6682 u108 108) u118 118),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3177,(R (R Z7233 u82 82) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z424 1),Z4760,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u94 Z1333 94),Z5776,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u106 Z2379 106),(R Z6813 u108 108),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3376,(R Z7422 u85 85),Z3376,Z3376⟩⟩,⟨⟨Z591,Z4965,Z591,Z591⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6084 u70 70) u108 108),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2666,(R (R Z6938 u70 70) u85 85),Z2666,Z2666⟩,⟨Z3647,(R Z7685 u118 118),Z3647,Z3647⟩⟩,⟨⟨(R u79 Z754 79),Z5148,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1854,(R Z6276 u108 108),Z1854,Z1854⟩,⟨(R u113 Z2953 113),(R Z7081 u85 85),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4026,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5226 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z1927 40),Z6414,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u124 (R u106 Z3005 106) 124),Z7144,(R u124 (R u106 Z3005 106) 124),(R u124 (R u106 Z3005 106) 124)⟩⟩,⟨⟨Z194,Z4426,Z194,Z194⟩,⟨Z1235,Z5605,Z1235,Z1235⟩,⟨Z2193,(R (R Z6729 u70 70) u118 118),Z2193,Z2193⟩,⟨(R u127 Z3254 127),(R Z7282 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4849,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1394,Z5867,Z1394,Z1394⟩,⟨(R u49 Z2511 49),(R Z6874 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3467,Z7569,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z645 79),Z5004,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u106 (R u98 Z1752 98) 106),Z6138,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨(R (R Z2750 u85 85) u118 118),(R (R Z7007 u70 70) u118 118),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3730,(R Z7843 u108 108),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4122 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,(R Z5272 u84 84),Z926,Z926⟩,⟨Z2019,(R Z6474 u108 108),Z2019,Z2019⟩,⟨(R u127 Z3063 127),(R (R Z7173 u82 82) u85 85),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z300,Z4530,Z300,Z300⟩,⟨Z1283,Z5671,Z1283,Z1283⟩,⟨Z2295,(R Z6751 u82 82),Z2295,Z2295⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7306 u85 85),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4878,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u124 Z1430 124),Z5998,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u113 Z2538 113),(R Z6893 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3538,(R Z7623 u108 108),Z3538,Z3538⟩⟩,⟨⟨(R Z694 u30 30),Z5035,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1789,(R Z6186 u82 82),Z1789,Z1789⟩,⟨(R u127 Z2834 127),(R Z7035 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4206 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z978,Z5454,Z978,Z978⟩,⟨(R u48 (R u40 Z2047 40) 48),Z6626,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u63 Z3128 63),(R (R Z7199 u82 82) u85 85),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u40 Z357 40),Z4626,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R Z1310 u30 30),Z5740,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2344,Z6778,Z2344,Z2344⟩,⟨Z3342,Z7387,Z3342,Z3342⟩⟩,⟨⟨Z562,(R Z4926 u84 84),Z562,Z562⟩,⟨(R u94 (R u86 Z1531 86) 94),(R (R Z6034 u70 70) u82 82),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u49 Z2610 49),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3595,(R Z7665 u118 118),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z742 79),Z5104,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 Z1824 40),(R Z6232 u82 82),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R (R Z2906 u104 104) u118 118),Z7056,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3842⟩⟩,⟨⟨⟨Z164,Z4338,Z164,Z164⟩,⟨Z1129,Z5543,Z1129,Z1129⟩,⟨Z2128,Z6692,Z2128,Z2128⟩,⟨(R Z3200 u30 30),(R Z7237 u82 82),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4774 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1357,Z5787,Z1357,Z1357⟩,⟨Z2383,Z6817,Z2383,Z2383⟩,⟨Z3405,(R (R Z7429 u85 85) u108 108),Z3405,Z3405⟩⟩,⟨⟨Z602,Z4970,Z602,Z602⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6094 u70 70) u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2671 u60 60),(R Z6959 u70 70),(R Z2671 u60 60),(R Z2671 u60 60)⟩,⟨Z3661,Z7775,Z3661,Z3661⟩⟩,⟨⟨(R u15 Z760 15),Z5154,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1894,(R Z6286 u118 118),Z1894,Z1894⟩,⟨Z2961,Z7101,Z2961,Z2961⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4054 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5238 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1934,Z6428,Z1934,Z1934⟩,⟨Z3018,Z7151,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z213 1),Z4446,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1247,Z5614,Z1247,Z1247⟩,⟨Z2229,(R Z6733 u85 85),Z2229,Z2229⟩,⟨(R u127 Z3258 127),(R (R Z7286 u82 82) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u106 Z492 106),Z4859,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1399,Z5960,Z1399,Z1399⟩,⟨(R u49 Z2517 49),Z6878,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3493,(R Z7576 u118 118),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z657 79),Z5013,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u106 (R u98 Z1758 98) 106),(R Z6152 u108 108),(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨(R Z2775 u22 22),(R Z7013 u70 70),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3739,(R (R Z7848 u108 108) u118 118),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4142,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z940,(R Z5279 u84 84),Z940,Z940⟩,⟨(R Z2028 u104 104),(R Z6488 u118 118),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u124 Z3108 124),(R Z7180 u82 82),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u15 Z320 15),Z4554,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1288,Z5709,Z1288,Z1288⟩,⟨(R Z2317 u47 47),(R (R Z6759 u82 82) u108 108),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3317,Z7329,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z529 15),Z4897,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R Z1441 u84 84),(R Z6010 u108 108),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u49 Z2543 49),(R Z6898 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3559,(R Z7628 u118 118),Z3559,Z3559⟩⟩,⟨⟨(R u94 Z703 94),Z5055,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1799,(R Z6202 u82 82),Z1799,Z1799⟩,⟨(R u127 Z2846 127),(R Z7040 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4222 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z985,Z5476,Z985,Z985⟩,⟨Z2083,Z6660,Z2083,Z2083⟩,⟨(R u127 Z3153 127),(R Z7218 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4690,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1317,Z5756,Z1317,Z1317⟩,⟨(R u48 Z2350 48),(R Z6785 u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3352,Z7392,Z3352,Z3352⟩⟩,⟨⟨Z579,(R Z4931 u84 84),Z579,Z579⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z6050 u70 70),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u113 Z2624 113),(R Z6923 u70 70),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3615,(R Z7676 u118 118),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z746 79),Z5112,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1828,Z6244,Z1828,Z1828⟩,⟨(R u49 Z2921 49),(R Z7066 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3849⟩⟩,⟨⟨⟨Z174,Z4366,Z174,Z174⟩,⟨(R u88 Z1161 88),Z5550,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2169 106),(R Z6710 u118 118),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u94 Z3216 94),(R Z7261 u82 82),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4783 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1366,Z5795,Z1366,Z1366⟩,⟨(R u106 Z2393 106),Z6825,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3418,(R Z7453 u85 85),Z3418,Z3418⟩⟩,⟨⟨(R Z613 u108 108),Z4978,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1629 u30 30),(R Z6102 u82 82),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u124 Z2681 124),(R Z6970 u70 70),(R u124 Z2681 124),(R u124 Z2681 124)⟩,⟨Z3668,(R Z7790 u108 108),Z3668,Z3668⟩⟩,⟨⟨(R u15 Z764 15),Z5160,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1901,(R Z6302 u85 85),Z1901,Z1901⟩,⟨(R Z2987 u60 60),Z7106,(R Z2987 u60 60),(R Z2987 u60 60)⟩,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4074,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z886 u22 22),(R Z5250 u84 84),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1944,Z6436,Z1944,Z1944⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R Z7165 u108 108) u118 118),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z249,Z4470,Z249,Z249⟩,⟨Z1261,Z5642,Z1261,Z1261⟩,⟨(R Z2238 u108 108),Z6740,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3263 127),(R (R Z7290 u82 82) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u106 Z498 106),Z4865,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1406,Z5968,Z1406,Z1406⟩,⟨(R u113 Z2525 113),Z6882,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3510,Z7601,Z3510,Z3510⟩⟩,⟨⟨Z669,Z5020,Z669,Z669⟩,⟨Z1771,(R Z6164 u118 118),Z1771,Z1771⟩,⟨(R Z2779 u22 22),(R (R Z7027 u70 70) u108 108),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4151,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z964 u84 84),(R Z5289 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 Z2036 40),(R Z6584 u108 108),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u124 (R Z3118 u108 108) 124),(R Z7185 u82 82),(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩⟩,⟨⟨(R u79 Z335 79),Z4577,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1296,Z5716,Z1296,Z1296⟩,⟨Z2329,(R Z6763 u82 82),Z2329,Z2329⟩,⟨Z3322,(R Z7338 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z543 79),Z4911,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1468 u30 30),Z6018,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2550 49),(R (R (R Z6902 u70 70) u82 82) u85 85),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3574,(R Z7632 u118 118),Z3574,Z3574⟩⟩,⟨⟨(R u94 Z716 94),(R Z5065 u84 84),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1810,(R (R Z6214 u82 82) u108 108),Z1810,Z1810⟩,⟨(R u127 Z2852 127),(R Z7047 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3811⟩⟩,⟨⟨⟨Z147,(R Z4250 u84 84),Z147,Z147⟩,⟨(R Z992 u24 24),Z5512,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R Z2104 u42 42),(R Z6674 u108 108),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3164 127),(R Z7224 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z406,Z4748,Z406,Z406⟩,⟨Z1324,Z5763,Z1324,Z1324⟩,⟨(R u48 Z2362 48),(R Z6792 u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3359,Z7396,Z3359,Z3359⟩⟩,⟨⟨Z586,Z4954,Z586,Z586⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z6072 u70 70),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2635 113),(R Z6929 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3620,(R Z7681 u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z750 79),Z5138,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1838,Z6264,Z1838,Z1838⟩,⟨(R u113 Z2940 113),(R Z7073 u85 85),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3866⟩⟩,⟨⟨⟨Z182,Z4382,Z182,Z182⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5556,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u106 (R u98 Z2179 98) 106),(R Z6715 u70 70),(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨(R u63 Z3237 63),(R Z7266 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z455,Z4817,Z455,Z455⟩,⟨Z1375,Z5808,Z1375,Z1375⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6848,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3437,(R Z7464 u85 85),Z3437,Z3437⟩⟩,⟨⟨(R Z617 u108 108),Z4983,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u94 Z1645 94),(R Z6110 u85 85),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R Z2696 u84 84),(R (R Z6977 u70 70) u108 108),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3697,(R Z7806 u118 118),Z3697,Z3697⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z5178,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1911,(R Z6328 u85 85),Z1911,Z1911⟩,⟨(R (R Z2991 u42 42) u60 60),Z7114,(R (R Z2991 u42 42) u60 60),(R (R Z2991 u42 42) u60 60)⟩,(R Z3982 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4006,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z810 u112 112),(R Z5222 u84 84),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R Z1922 u97 97),(R (R Z6344 u85 85) u118 118),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u124 Z3002 124),Z7139,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R Z191 u84 84),Z4402,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5598,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2189,(R (R Z6726 u70 70) u108 108),Z2189,Z2189⟩,⟨(R u127 Z3251 127),(R (R Z7278 u82 82) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z471,Z4830,Z471,Z471⟩,⟨Z1390,Z5829,Z1390,Z1390⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6855,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3460,(R (R Z7479 u85 85) u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z622 15),Z4999,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6124,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2719 49),(R Z7003 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3706,(R Z7817 u118 118),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z35,Z4102,Z35,Z35⟩,⟨Z922,(R Z5268 u84 84),Z922,Z922⟩,⟨(R u40 Z1984 40),Z6460,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u127 Z3057 127),(R Z7170 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z271 u22 22),Z4514,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1273,Z5666,Z1273,Z1273⟩,⟨Z2251,Z6747,Z2251,Z2251⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7299 u85 85),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u106 Z505 106),Z4873,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u124 Z1424 124),Z5982,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u113 Z2531 113),(R Z6888 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3524,Z7611,Z3524,Z3524⟩⟩,⟨⟨Z682,Z5028,Z682,Z682⟩,⟨Z1786,(R (R Z6176 u82 82) u85 85),Z1786,Z1786⟩,⟨(R u63 Z2821 63),(R (R Z7032 u70 70) u118 118),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4194 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z972,(R Z5311 u84 84),Z972,Z972⟩,⟨(R u40 Z2042 40),Z6608,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u124 (R Z3123 u108 108) 124),(R (R Z7193 u82 82) u85 85),(R u124 (R Z3123 u108 108) 124),(R u124 (R Z3123 u108 108) 124)⟩⟩,⟨⟨(R u79 Z346 79),Z4590,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1304,Z5724,Z1304,Z1304⟩,⟨Z2341,Z6775,Z2341,Z2341⟩,⟨Z3327,(R Z7368 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z555 79),Z4920,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 Z1483 94),Z6028,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2597 49),(R (R (R Z6912 u70 70) u82 82) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3585,Z7659,Z3585,Z3585⟩⟩,⟨⟨(R u15 Z732 15),Z5092,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1817 u97 97),(R (R Z6226 u82 82) u118 118),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R Z2881 u24 24),(R Z7052 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3823⟩⟩,⟨⟨⟨Z161,Z4330,Z161,Z161⟩,⟨(R Z1046 u22 22),Z5532,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u106 Z2113 106),(R (R Z6684 u108 108) u118 118),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3182,(R Z7234 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u1 Z426 1),Z4763,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1338 u82 82),Z5778,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u106 Z2380 106),Z6814,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3378,(R Z7425 u85 85),Z3378,Z3378⟩⟩,⟨⟨Z593,Z4966,Z593,Z593⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6086 u70 70),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2668 u60 60),(R (R (R Z6941 u70 70) u85 85) u108 108),(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3649,Z7686,Z3649,Z3649⟩⟩,⟨⟨(R u79 Z755 79),Z5149,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u98 Z1860 98),Z6278,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u113 Z2955 113),Z7095,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4038,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5232 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z1928 40),Z6416,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u124 Z3006 124),Z7146,(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R u1 Z200 1),Z4430,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1236,Z5608,Z1236,Z1236⟩,⟨(R Z2211 u47 47),(R Z6730 u70 70),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u127 Z3255 127),(R (R Z7283 u82 82) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4850,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1395,Z5938,Z1395,Z1395⟩,⟨(R u49 Z2514 49),(R Z6875 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3488,(R Z7573 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z646 79),Z5006,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u106 (R u98 Z1753 98) 106),Z6140,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨Z2755,(R Z7008 u70 70),Z2755,Z2755⟩,⟨Z3733,(R (R Z7844 u108 108) u118 118),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4130,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z927,(R Z5274 u84 84),Z927,Z927⟩,⟨(R Z2024 u104 104),(R Z6476 u108 108),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u124 Z3099 124),(R Z7175 u82 82),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u15 Z308 15),Z4534,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1285,Z5674,Z1285,Z1285⟩,⟨Z2300,(R Z6752 u82 82),Z2300,Z2300⟩,⟨(R u127 Z3292 127),Z7320,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4880,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u124 Z1433 124),Z6000,(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u113 (R Z2540 u97 97) 113),(R Z6895 u70 70),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨Z3540,(R Z7624 u108 108),Z3540,Z3540⟩⟩,⟨⟨(R Z695 u30 30),Z5044,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1796,(R Z6188 u82 82),Z1796,Z1796⟩,⟨(R u127 Z2837 127),(R (R Z7036 u70 70) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4210 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z979,Z5465,Z979,Z979⟩,⟨(R u48 (R u40 Z2048 40) 48),Z6628,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u63 Z3140 63),(R (R (R Z7200 u82 82) u85 85) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z364,Z4638,Z364,Z364⟩,⟨(R Z1311 u30 30),Z5751,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2345,(R Z6780 u85 85),Z2345,Z2345⟩,⟨Z3345,(R Z7389 u108 108),Z3345,Z3345⟩⟩,⟨⟨Z565,(R Z4927 u84 84),Z565,Z565⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z6038 u70 70),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u113 Z2621 113),(R (R Z6916 u70 70) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3596,(R Z7673 u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z743 79),Z5105,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 Z1825 40),(R Z6234 u85 85),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2912,Z7062,Z2912,Z2912⟩,Z3845⟩⟩,⟨⟨⟨Z165,Z4346,Z165,Z165⟩,⟨(R Z1151 u24 24),Z5545,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2135 u97 97),(R Z6694 u118 118),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R Z3201 u30 30),(R Z7257 u82 82),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4775 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1362,Z5790,Z1362,Z1362⟩,⟨Z2384,Z6820,Z2384,Z2384⟩,⟨Z3412,(R Z7430 u85 85),Z3412,Z3412⟩⟩,⟨⟨Z603,Z4971,Z603,Z603⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6096 u70 70) u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2672 u60 60),(R Z6962 u70 70),(R Z2672 u60 60),(R Z2672 u60 60)⟩,⟨Z3663,(R Z7785 u118 118),Z3663,Z3663⟩⟩,⟨⟨(R u15 Z761 15),Z5156,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1896,(R Z6288 u118 118),Z1896,Z1896⟩,⟨Z2965,(R Z7102 u108 108),Z2965,Z2965⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4062,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z878,(R Z5239 u84 84),Z878,Z878⟩,⟨(R u40 Z1938 40),(R Z6430 u108 108),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u63 Z3036 63),(R Z7161 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4450,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1248,Z5616,Z1248,Z1248⟩,⟨Z2230,Z6735,Z2230,Z2230⟩,⟨(R u127 Z3259 127),(R Z7287 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u106 Z495 106),Z4860,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1400,(R Z5962 u82 82),Z1400,Z1400⟩,⟨(R u49 Z2518 49),(R Z6879 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3495,Z7577,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z658 79),Z5015,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6156,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R Z2776 u22 22),(R (R Z7022 u70 70) u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3741,(R Z7851 u118 118),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4146,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z941,(R Z5280 u84 84),Z941,Z941⟩,⟨Z2029,Z6492,Z2029,Z2029⟩,⟨(R u124 Z3110 124),(R Z7182 u82 82),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u79 Z328 79),Z4558,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1290,Z5711,Z1290,Z1290⟩,⟨(R Z2318 u47 47),(R Z6760 u82 82),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3318,(R Z7330 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z530 15),Z4906,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1447,(R Z6012 u108 108),Z1447,Z1447⟩,⟨(R u49 Z2545 49),(R (R Z6899 u70 70) u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3560,Z7629,Z3560,Z3560⟩⟩,⟨⟨(R u94 Z707 94),(R Z5059 u84 84),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1800,(R Z6204 u82 82),Z1800,Z1800⟩,⟨(R u127 Z2847 127),(R Z7041 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4230 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z986,Z5480,Z986,Z986⟩,⟨Z2095,(R Z6666 u118 118),Z2095,Z2095⟩,⟨(R u127 Z3154 127),(R Z7221 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4740,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1318,Z5758,Z1318,Z1318⟩,⟨(R u48 Z2351 48),(R (R Z6788 u85 85) u108 108),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3353,(R Z7393 u118 118),Z3353,Z3353⟩⟩,⟨⟨Z580,(R Z4932 u84 84),Z580,Z580⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z6054 u70 70),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u113 Z2632 113),(R Z6926 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3616,(R Z7678 u108 108),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z747 79),Z5117,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 Z1835 40),Z6246,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u49 Z2926 49),Z7067,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3854⟩⟩,⟨⟨⟨Z176,Z4370,Z176,Z176⟩,⟨(R u88 Z1162 88),Z5551,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 (R u98 Z2170 98) 106),(R Z6712 u118 118),(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨(R u94 Z3219 94),(R Z7262 u82 82),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u65 Z449 65),Z4803,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1369,Z5802,Z1369,Z1369⟩,⟨(R Z2398 u112 112),Z6826,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3420,(R Z7460 u85 85),Z3420,Z3420⟩⟩,⟨⟨(R Z614 u108 108),Z4980,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z6104 u82 82),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u124 Z2684 124),(R Z6973 u70 70),(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3670,Z7793,Z3670,Z3670⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z5162,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1905,(R Z6304 u85 85),Z1905,Z1905⟩,⟨(R (R Z2988 u42 42) u60 60),Z7109,(R (R Z2988 u42 42) u60 60),(R (R Z2988 u42 42) u60 60)⟩,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4078,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z887 u22 22),(R Z5258 u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u98 Z1955 98),Z6438,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7166 u108 108),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z258,Z4474,Z258,Z258⟩,⟨Z1262,Z5653,Z1262,Z1262⟩,⟨(R Z2240 u108 108),(R Z6743 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3264,(R Z7291 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u106 Z500 106),Z4867,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1408,(R Z5970 u85 85),Z1408,Z1408⟩,⟨(R u113 Z2526 113),(R Z6883 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3514,Z7602,Z3514,Z3514⟩⟩,⟨⟨Z671,Z5021,Z671,Z671⟩,⟨Z1772,Z6168,Z1772,Z1772⟩,⟨Z2806,(R (R Z7028 u70 70) u108 108),Z2806,Z2806⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4154,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z965 u84 84),(R Z5291 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u48 (R u40 Z2038 40) 48),Z6588,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u124 Z3119 124),(R (R Z7186 u82 82) u118 118),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u79 Z340 79),Z4578,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1297,Z5717,Z1297,Z1297⟩,⟨Z2330,(R Z6764 u85 85),Z2330,Z2330⟩,⟨Z3323,Z7339,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z544 79),Z4912,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1470 u30 30),(R Z6022 u118 118),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2569 113),(R (R Z6904 u70 70) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3575,(R Z7655 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R Z719 u70 70),(R Z5068 u84 84),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R Z1812 u97 97),(R (R Z6216 u82 82) u108 108),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2855,(R (R Z7048 u82 82) u108 108),Z2855,Z2855⟩,Z3813⟩⟩,⟨⟨⟨Z149,Z4314,Z149,Z149⟩,⟨(R Z995 u24 24),Z5513,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2107 u42 42),(R Z6676 u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3165 127),(R (R Z7225 u82 82) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4751 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1326 94),Z5765,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u48 Z2363 48),Z6806,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3372,(R Z7397 u118 118),Z3372,Z3372⟩⟩,⟨⟨Z588,Z4955,Z588,Z588⟩,⟨(R u94 Z1549 94),(R Z6078 u70 70),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u113 Z2636 113),(R (R Z6930 u70 70) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3642,Z7682,Z3642,Z3642⟩⟩,⟨⟨(R u79 Z751 79),Z5139,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1842 u34 34),Z6270,(R Z1842 u34 34),(R Z1842 u34 34)⟩,⟨(R u113 Z2943 113),(R Z7074 u85 85),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3868⟩⟩,⟨⟨⟨Z185,Z4386,Z185,Z185⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5558,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u106 (R u98 Z2180 98) 106),(R (R Z6716 u70 70) u85 85),(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z7267 u82 82) u108 108),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z459,Z4818,Z459,Z459⟩,⟨Z1376,Z5810,Z1376,Z1376⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z6851 u108 108),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3451,(R Z7465 u85 85),Z3451,Z3451⟩⟩,⟨⟨Z618,Z4988,Z618,Z618⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z6112 u85 85),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2700,(R Z6978 u70 70),Z2700,Z2700⟩,⟨Z3699,Z7807,Z3699,Z3699⟩⟩,⟨⟨(R u79 Z785 79),Z5184,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1912,(R (R Z6330 u85 85) u108 108),Z1912,Z1912⟩,⟨(R u124 Z2992 124),Z7115,(R u124 Z2992 124),(R u124 Z2992 124)⟩,Z3990⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29533 ok29533)
