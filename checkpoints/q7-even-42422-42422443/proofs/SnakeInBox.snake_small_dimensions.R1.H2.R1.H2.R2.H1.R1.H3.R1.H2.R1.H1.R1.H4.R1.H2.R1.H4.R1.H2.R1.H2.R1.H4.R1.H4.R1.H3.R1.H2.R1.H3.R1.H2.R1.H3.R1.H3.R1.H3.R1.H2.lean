import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s27833 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 89620398997528) (lf 990907379091128376) (lf 90117)) (node (lf 1315073083908046852) (lf 113256140750888) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 136903762043033) (lf 107764957872170) (lf 136903762043033) (lf 136903762043033)) (node (lf 16846315739) (lf 1044942872669356044) (lf 16846315739) (lf 16846315739))) (node (node (lf 84122371432583) (lf 136350381572154) (lf 1098999268914397258) (lf 84122371432583)) (node (lf 16308953267) (lf 136347495596096) (lf 16308953267) (lf 16308953267)) (node (lf 1925315) (lf 118760812568650) (lf 1925315) (lf 1925315)) (node (lf 3375377) (lf 7453367392674450538516) (lf 3375377) (lf 3375377))) (node (node (lf 10403094675) (lf 79171279978512) (lf 10403094675) (lf 10403094675)) (node (lf 614467) (lf 1004393985495842824) (lf 614467) (lf 614467)) (node (lf 68727060930667) (lf 990873291008933896) (lf 68727060930667) (lf 68727060930667)) (node (lf 3350935) (lf 1044942872669356068) (lf 3350935) (lf 3350935))) (node (node (lf 6789122479188201341064) (lf 100059182333980) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 14832738507) (lf 909808494965243924) (lf 14832738507) (lf 14832738507)) (node (lf 68727597867123) (lf 990902977823326216) (lf 68727597867123) (lf 68727597867123)) (node (lf 3342701) (lf 1044936275599491114) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1204363) (lf 8322048028) (lf 8560181070686570725444) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 95663149285422) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 138003542139035) (lf 882810542673657912) (lf 138003542139035) (lf 138003542139035)) (node (lf 974959) (lf 14496399372) (lf 974959) (lf 974959))) (node (node (lf 15944059559947) (lf 131948912050211) (lf 127557845221480) (lf 15944059559947)) (node (lf 93696104730989123407757334) (lf 927853679867445324) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6778560549) (lf 115461539594322) (lf 6778560549) (lf 6778560549)) (node (lf 3391773) (lf 9002920916466635718676) (lf 3391773) (lf 3391773))) (node (node (lf 10268876947) (lf 918813495263854608) (lf 10268876947) (lf 10268876947)) (node (lf 1630279) (lf 122610311561224) (lf 1630279) (lf 1630279)) (node (lf 7449927759) (lf 1098953083654012936) (lf 7449927759) (lf 7449927759)) (node (lf 3408201) (lf 127557845188644) (lf 3408201) (lf 3408201))) (node (node (lf 15944730714125) (lf 131948912050204) (lf 15944730714125) (lf 15944730714125)) (node (lf 13893214353) (lf 107764957872164) (lf 13893214353) (lf 13893214353)) (node (lf 8121147479) (lf 9003056017858387312648) (lf 8121147479) (lf 8121147479)) (node (lf 3473785) (lf 14496399402) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13221666949) (lf 10939531304) (lf 1098997069488488516) (lf 13221666949)) (node (lf 57728185999369) (lf 100062001102902) (lf 57728185999369) (lf 57728185999369)) (node (lf 1826911) (lf 909834883244310596) (lf 1826911) (lf 1826911)) (node (lf 2105473) (lf 1044916484390027284) (lf 2105473) (lf 2105473))) (node (node (lf 5301985295) (lf 113262784675918) (lf 5301985295) (lf 5301985295)) (node (lf 66524279136281) (lf 1080977167783559246) (lf 66524279136281) (lf 66524279136281)) (node (lf 15638257831) (lf 14967079020) (lf 15638257831) (lf 15638257831)) (node (lf 3211559) (lf 801731996492808228) (lf 3211559) (lf 3211559))) (node (node (lf 14429642899) (lf 918817891967893528) (lf 14429642899) (lf 14429642899)) (node (lf 180326886850628) (lf 105015306240012) (lf 180326886850628) (lf 180326886850628)) (node (lf 13577380161132323242088) (lf 1044909887320309768) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342675) (lf 7231952430489609371686) (lf 3342675) (lf 3342675))) (node (node (lf 1319063) (lf 95663149137960) (lf 1319063) (lf 1319063)) (node (lf 63228026183699) (lf 7248273444) (lf 63228026183699) (lf 63228026183699)) (node (lf 66528306077753) (lf 97859890610188) (lf 66528306077753) (lf 66528306077753)) (node (lf 3506559) (lf 8560199075189475590194) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13355835527) (lf 100066497347638) (lf 1098997069622706246) (lf 13355835527)) (node (lf 16040452263) (lf 136347495432250) (lf 16040452263) (lf 16040452263)) (node (lf 876647) (lf 909835982755938374) (lf 876647) (lf 876647)) (node (lf 3227907) (lf 1098959680723828756) (lf 3227907) (lf 3227907))) (node (node (lf 9731956873) (lf 13087244384) (lf 9731956873) (lf 9731956873)) (node (lf 11585104751532957909018) (lf 105012488036360) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8121032745) (lf 909801896485683208) (lf 8121032745) (lf 8121032745)) (node (lf 3195187) (lf 1044932977064558628) (lf 3195187) (lf 3195187))) (node (node (lf 10330428900450345582600) (lf 83569326637080) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 113813212455051) (lf 14764728332) (lf 113813212455051) (lf 113813212455051)) (node (lf 7986896979) (lf 7453367386077380771848) (lf 7986896979) (lf 7986896979)) (node (lf 3490145) (lf 8560199068592405823526) (lf 3490145) (lf 3490145))) (node (node (lf 6509830173) (lf 6442926120) (lf 6509830173) (lf 6509830173)) (node (lf 64327135043605) (lf 909832139229970470) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641238713) (lf 111055640805388) (lf 136905641238713) (lf 136905641238713)) (node (lf 107212048072720) (lf 990899682509619256) (lf 107212048072720) (lf 107212048072720))))) (node (node (node (node (lf 155659) (lf 89620399226904) (lf 118759604715576) (lf 155659)) (node (lf 1315106069256880132) (lf 136347495596072) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 136354006220952) (lf 14497079338) (lf 136354006220952) (lf 136354006220952)) (node (lf 70926889558125) (lf 120959567183884) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 83572078723204) (lf 113262784528448) (lf 1044953874899468370) (lf 83572078723204)) (node (lf 1466517) (lf 117656066375744) (lf 1466517) (lf 1466517)) (node (lf 1597603) (lf 1044946177043005514) (lf 1597603) (lf 1597603)) (node (lf 3490065) (lf 882786898073387028) (lf 3490065) (lf 3490065))) (node (node (lf 14161207443) (lf 819734301314039824) (lf 14161207443) (lf 14161207443)) (node (lf 1663171) (lf 882810539452432392) (lf 1663171) (lf 1663171)) (node (lf 13429788193594314408036) (lf 747672307484622856) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3473729) (lf 120959567183908) (lf 3473729) (lf 3473729))) (node (node (lf 7969822190145161576584) (lf 117653515862044) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1695823) (lf 120959098060820) (lf 1695823) (lf 1695823)) (node (lf 68727597867093) (lf 972892977360420872) (lf 68727597867093) (lf 68727597867093)) (node (lf 3457393) (lf 120959432949802) (lf 3457393) (lf 3457393)))) (node (node (node (lf 872488965) (lf 13086703656) (lf 972888583340376132) (lf 872488965)) (node (lf 1035923583015338118) (lf 95665833639982) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 138003407790235) (lf 909832140437930040) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105595) (lf 134155183489036) (lf 2105595) (lf 2105595))) (node (node (lf 9887580933094851559428) (lf 136350381572160) (lf 1099005867192123496) (lf 9887580933094851559428)) (node (lf 135801968418983) (lf 1080976068271833164) (lf 135801968418983) (lf 135801968418983)) (node (lf 134155989721284) (lf 14967079128) (lf 134155989721284) (lf 134155989721284)) (node (lf 3522845) (lf 945837292856688660) (lf 3522845) (lf 3522845))) (node (node (lf 1677910035) (lf 981863890047156240) (lf 1677910035) (lf 1677910035)) (node (lf 56630687883271) (lf 122604674187272) (lf 56630687883271) (lf 56630687883271)) (node (lf 16175194343) (lf 7305658325498614562824) (lf 16175194343) (lf 16175194343)) (node (lf 3162443) (lf 14764834852) (lf 3162443) (lf 3162443))) (node (node (lf 270359) (lf 112156629106716) (lf 270359) (lf 270359)) (node (lf 13826097296) (lf 122608834625572) (lf 13826097296) (lf 13826097296)) (node (lf 16712130803) (lf 828743699054886924) (lf 16712130803) (lf 16712130803)) (node (lf 3219847) (lf 972878686527619122) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764803079) (lf 131954482479144) (lf 1044942872938086468) (lf 4764803079)) (node (lf 10920940896786378440712) (lf 9150503894947532996662) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 778319) (lf 1004418178778546244) (lf 778319) (lf 778319)) (node (lf 8658067521) (lf 6567788569145960087572) (lf 8658067521) (lf 8658067521))) (node (node (lf 13892706443) (lf 13087014996) (lf 13892706443) (lf 13892706443)) (node (lf 66524279021593) (lf 119853210615892) (lf 66524279021593) (lf 66524279021593)) (node (lf 16577781927) (lf 127556167499880) (lf 16577781927) (lf 16577781927)) (node (lf 3522857) (lf 118758396182564) (lf 3522857) (lf 3522857))) (node (node (lf 7896026202252887867526) (lf 1080947480969150488) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 180326886834184) (lf 107764957872140) (lf 180326886834184) (lf 180326886834184)) (node (lf 1657395039200706664) (lf 990889783683596296) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3473751) (lf 990893084231794726) (lf 3473751) (lf 3473751))) (node (node (lf 1269911) (lf 918834384642424872) (lf 1269911) (lf 1269911)) (node (lf 102158438020455122562727954) (lf 134148203995172) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872528070710259417144) (lf 111055640756236) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 10939293760) (lf 120960776028210) (lf 10939293760) (lf 10939293760)))) (node (node (node (lf 7305658333200028598407) (lf 100066497560630) (lf 1044943972449714246) (lf 7305658333200028598407)) (node (lf 16174669969) (lf 112155823800384) (lf 16174669969) (lf 16174669969)) (node (lf 942147) (lf 122610043633734) (lf 942147) (lf 942147)) (node (lf 3318163) (lf 8560090972305744085012) (lf 3318163) (lf 3318163))) (node (node (lf 1187977) (lf 684626310882066448) (lf 1187977) (lf 1187977)) (node (lf 516155) (lf 122608834625599) (lf 516155) (lf 516155)) (node (lf 1117024664621465828) (lf 74774038544392) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359031) (lf 891813885987192868) (lf 3359031) (lf 3359031))) (node (node (lf 119307280507017) (lf 83569326686232) (lf 119307280507017) (lf 119307280507017)) (node (lf 120410416439435) (lf 12818677772) (lf 120410416439435) (lf 120410416439435)) (node (lf 7718199347) (lf 8560172030501967134728) (lf 7718199347) (lf 7718199347)) (node (lf 3195235) (lf 118758396756006) (lf 3195235) (lf 3195235))) (node (node (lf 4362346513) (lf 5637668904) (lf 4362346513) (lf 4362346513)) (node (lf 12618104422856248672278) (lf 122610043371558) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303956054201) (lf 882806686598234124) (lf 141303956054201) (lf 141303956054201)) (node (lf 1116982327450206224) (lf 7453376419664914595896) (lf 1116982327450206224) (lf 1116982327450206224))))) (node (node (node (node (lf 1138821) (lf 4496818204) (lf 1098999267706437688) (lf 1138821)) (node (lf 56628540153895) (lf 131948912312360) (lf 56628540153895) (lf 56628540153895)) (node (lf 67626072694859) (lf 882810542271004722) (lf 67626072694859) (lf 67626072694859)) (node (lf 1711438235534573676) (lf 118760812396556) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 2885787659) (lf 117658683621440) (lf 120960372801618) (lf 2885787659)) (node (lf 2007225) (lf 119855089664064) (lf 2007225) (lf 2007225)) (node (lf 7852597349) (lf 1098989372571549770) (lf 7852597349) (lf 7852597349)) (node (lf 3293461) (lf 990900779605344276) (lf 3293461) (lf 3293461))) (node (node (lf 1220629) (lf 79170474868752) (lf 1220629) (lf 1220629)) (node (lf 6778691653) (lf 1004411577682149384) (lf 6778691653) (lf 6778691653)) (node (lf 13429788193594314358860) (lf 882780298319003656) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3178821) (lf 118760812396580) (lf 3178821) (lf 3178821))) (node (node (lf 1946378251) (lf 100059853537308) (lf 1946378251) (lf 1946378251)) (node (lf 16040714443) (lf 105013293449236) (lf 16040714443) (lf 16040714443)) (node (lf 13724936101522781798484) (lf 120960775684104) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3178869) (lf 1044943972181000234) (lf 3178869) (lf 3178869)))) (node (node (node (lf 1409392645) (lf 13086752808) (lf 9002920942854914785348) (lf 1409392645)) (node (lf 22542605918217) (lf 1080959575597416494) (lf 22542605918217) (lf 22542605918217)) (node (lf 9224371956933029609626) (lf 120958627602488) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105535) (lf 81366679322644) (lf 2105535) (lf 2105535))) (node (node (lf 9887797112474236461060) (lf 13087244352) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 9076653869361651826838) (lf 981896875395989580) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047274567) (lf 14967046252) (lf 7047274567) (lf 7047274567)) (node (lf 3490079) (lf 1098997066267262996) (lf 3490079) (lf 3490079))) (node (node (lf 3691175943) (lf 83565568294936) (lf 3691175943) (lf 3691175943)) (node (lf 963883583311200390) (lf 105013292728332) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943791) (lf 747672312182259720) (lf 16040943791) (lf 16040943791)) (node (lf 3342667) (lf 134148204101668) (lf 3342667) (lf 3342667))) (node (node (lf 221199) (lf 131948912312348) (lf 221199) (lf 221199)) (node (lf 16107798672) (lf 14497079332) (lf 16107798672) (lf 16107798672)) (node (lf 16577880279) (lf 945837291111350284) (lf 16577880279) (lf 16577880279)) (node (lf 3441021) (lf 990899682106966066) (lf 3441021) (lf 3441021)))) (node (node (node (lf 4764917767) (lf 95668450885678) (lf 990902981984075846) (lf 4764917767)) (node (lf 10994736874783047434250) (lf 1116992771199762486) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 193522637217886) (lf 122610312052804) (lf 193522637217886) (lf 193522637217886)) (node (lf 8657969249) (lf 972868788909555732) (lf 8657969249) (lf 8657969249))) (node (node (lf 7600842263877932630150) (lf 13087244372) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11511308769138242289688) (lf 1117024657037197396) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 7584161895) (lf 134153237332076) (lf 7584161895) (lf 7584161895)) (node (lf 3309867) (lf 1098969576328445988) (lf 3309867) (lf 3309867))) (node (node (lf 18143619751945) (lf 783709903683698712) (lf 18143619751945) (lf 18143619751945)) (node (lf 58829979639883) (lf 122608834625548) (lf 58829979639883) (lf 58829979639883)) (node (lf 17248952553) (lf 7305739390291907379208) (lf 17248952553) (lf 17248952553)) (node (lf 3440987) (lf 7305793449980110340134) (lf 3440987) (lf 3440987))) (node (node (lf 1237135) (lf 1080963973643681832) (lf 1237135) (lf 1237135)) (node (lf 1089990970954113218) (lf 1004400584578973734) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905775554745) (lf 7248052236) (lf 136905775554745) (lf 136905775554745)) (node (lf 878285499884830736) (lf 120958225317938) (lf 878285499884830736) (lf 878285499884830736)))) (node (node (node (lf 22541666164743) (lf 1080971125167358006) (lf 8560235117180634153034) (lf 22541666164743)) (node (lf 32439284424723) (lf 112158508154944) (lf 32439284424723) (lf 32439284424723)) (node (lf 1990885) (lf 1044943978019749958) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 7453313349478921994260) (lf 3211529) (lf 3211529))) (node (node (lf 1812111379) (lf 79167521783824) (lf 1812111379) (lf 1812111379)) (node (lf 1564847) (lf 127556167467103) (lf 1564847) (lf 1564847)) (node (lf 136355549880548) (lf 666607514460258312) (lf 136355549880548) (lf 136355549880548)) (node (lf 3506487) (lf 1044936275599491108) (lf 3506487) (lf 3506487))) (node (node (lf 119307817394325) (lf 918817893310365720) (lf 119307817394325) (lf 119307817394325)) (node (lf 8634058123378647646346) (lf 105013292859412) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16443662515) (lf 7748524298456525225992) (lf 16443662515) (lf 16443662515)) (node (lf 3342691) (lf 1044926380263669798) (lf 3342691) (lf 3342691))) (node (node (lf 10805772432) (lf 136347495432232) (lf 10805772432) (lf 10805772432)) (node (lf 119311441748119) (lf 1044957720237375526) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854497302812229816) (lf 120958627545100) (lf 9445854497302812229816) (lf 9445854497302812229816)) (node (lf 878297595049787416) (lf 8560181064089500958776) (lf 878297595049787416) (lf 878297595049787416))))) (node (node (node (node (lf 1138823) (lf 10939531292) (lf 7453376426261984362564) (lf 1138823)) (node (lf 56628540137479) (lf 136347764326440) (lf 56628540137479) (lf 56628540137479)) (node (lf 138003542139091) (lf 120959098306610) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056863) (lf 1044950569250865164) (lf 1056863) (lf 1056863))) (node (node (lf 5033517067) (lf 6442975267) (lf 1098993765584830546) (lf 5033517067)) (node (lf 31339772796967) (lf 1117024657037197376) (lf 31339772796967) (lf 31339772796967)) (node (lf 7315693637) (lf 120960373481554) (lf 7315693637) (lf 7315693637)) (node (lf 3424537) (lf 7748542319452104507412) (lf 3424537) (lf 3424537))) (node (node (lf 46731190542357) (lf 1080943082922835984) (lf 46731190542357) (lf 46731190542357)) (node (lf 112163408068740) (lf 118760074706952) (lf 112163408068740) (lf 112163408068740)) (node (lf 7584211023) (lf 118756382900232) (lf 7584211023) (lf 7584211023)) (node (lf 3342661) (lf 1098989367538040868) (lf 3342661) (lf 3342661))) (node (node (lf 6107389979) (lf 113254932676636) (lf 6107389979) (lf 6107389979)) (node (lf 16040714383) (lf 122606686879780) (lf 16040714383) (lf 16040714383)) (node (lf 136355885498596) (lf 1044956068956667912) (lf 136355885498596) (lf 136355885498596)) (node (lf 3252619) (lf 120959835652138) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630683653) (lf 5637693480) (lf 945863681135755332) (lf 4630683653)) (node (lf 57727112241161) (lf 1116992771199549494) (lf 57727112241161) (lf 57727112241161)) (node (lf 1810650) (lf 105015709368376) (lf 1810650) (lf 1810650)) (node (lf 2023663) (lf 909808493555646484) (lf 2023663) (lf 2023663))) (node (node (lf 3154255887) (lf 981896874993221667) (lf 3154255887) (lf 3154255887)) (node (lf 35737953558553) (lf 9150666036628746534988) (lf 35737953558553) (lf 35737953558553)) (node (lf 6912794663) (lf 127558113624159) (lf 6912794663) (lf 6912794663)) (node (lf 3260709) (lf 1044916484659019796) (lf 3260709) (lf 3260709))) (node (node (lf 10268893319) (lf 83569326391320) (lf 10268893319) (lf 10268893319)) (node (lf 7047012421) (lf 6375637004) (lf 7047012421) (lf 7047012421)) (node (lf 8855513644349823500462) (lf 891787497708011528) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3490127) (lf 1044926379994726438) (lf 3490127) (lf 3490127))) (node (node (lf 516111) (lf 95661404307496) (lf 516111) (lf 516111)) (node (lf 63228026200147) (lf 14764728356) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577650871) (lf 81371108376588) (lf 16577650871) (lf 16577650871)) (node (lf 3359103) (lf 990900781618610226) (lf 3359103) (lf 3359103)))) (node (node (node (lf 10134560903) (lf 95668451147822) (lf 990907380030652486) (lf 10134560903)) (node (lf 61026049810471) (lf 117653516058682) (lf 61026049810471) (lf 61026049810471)) (node (lf 1585337444088922144) (lf 107759388057668) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249009904) (lf 828743699055067156) (lf 17249009904) (lf 17249009904))) (node (node (lf 1224988445433233416) (lf 131952334995552) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16711622809) (lf 1117012562409160794) (lf 16711622809) (lf 16711622809)) (node (lf 8121032805) (lf 747672307484426248) (lf 8121032805) (lf 8121032805)) (node (lf 3457327) (lf 14764294180) (lf 3457327) (lf 3457327))) (node (node (lf 10330320810210796666888) (lf 819738701508034584) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 99740291233316286277107722) (lf 115455096930316) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1990771) (lf 990893082218528776) (lf 1990771) (lf 1990771)) (node (lf 3375457) (lf 9002893904764476096550) (lf 3375457) (lf 3375457))) (node (node (lf 8191210140627507527822) (lf 113254932627496) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8929206034056095482002) (lf 882796792805621798) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303956283625) (lf 891803990382395404) (lf 141303956283625) (lf 141303956283625)) (node (lf 878301992559493136) (lf 7305793459875714990136) (lf 878301992559493136) (lf 878301992559493136)))) (node (node (node (lf 1677860873) (lf 10939269178) (lf 118760812675146) (lf 1677860873)) (node (lf 11289920815357227327522) (lf 113258019799104) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1990887) (lf 1098987173548294214) (lf 1990887) (lf 1990887)) (node (lf 3244301) (lf 8560117993903508357140) (lf 3244301) (lf 3244301))) (node (node (lf 3422773267) (lf 819734300642836496) (lf 3422773267) (lf 3422773267)) (node (lf 1441222253865320480) (lf 1004384089891045384) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7181262891) (lf 7305577260705321746440) (lf 7181262891) (lf 7181262891)) (node (lf 3359035) (lf 909834881834975268) (lf 3359035) (lf 3359035))) (node (node (lf 101715631349897) (lf 1080947480969609240) (lf 101715631349897) (lf 101715631349897)) (node (lf 42336231399437) (lf 860288693830090772) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846315699) (lf 891787500258377736) (lf 16846315699) (lf 16846315699)) (node (lf 3178861) (lf 1098976173398310954) (lf 3178861) (lf 3178861))) (node (node (lf 352291) (lf 112156629106728) (lf 352291) (lf 352291)) (node (lf 9076798002144061571270) (lf 1098969576328912934) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056315) (lf 891820483057057804) (lf 2056315) (lf 2056315)) (node (lf 107212584779800) (lf 990902981044551736) (lf 107212584779800) (lf 107212584779800)))))) (node (node (node (node (node (lf 155653) (lf 107212585041944) (lf 9002956965054864048184) (lf 155653)) (node (lf 1315106069458231330) (lf 117653516222504) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 16644776150) (lf 122608700391466) (lf 16644776150) (lf 16644776150)) (node (lf 16846250203) (lf 107759387836428) (lf 16846250203) (lf 16846250203))) (node (node (lf 684626317392527492) (lf 136352529055802) (lf 1044946171472969802) (lf 684626317392527492)) (node (lf 1089971177395601554) (lf 8322187328) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1925283) (lf 120959836610634) (lf 1925283) (lf 1925283)) (node (lf 3408145) (lf 972885281584218132) (lf 3408145) (lf 3408145))) (node (node (lf 12013707411) (lf 1116971880478474256) (lf 12013707411) (lf 12013707411)) (node (lf 680003) (lf 105012487602184) (lf 680003) (lf 680003)) (node (lf 68726792478797) (lf 8559955857719852957704) (lf 68726792478797) (lf 68726792478797)) (node (lf 3375425) (lf 107759387836452) (lf 3375425) (lf 3375425))) (node (node (lf 7969714099905612644488) (lf 4295295004) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 121509793849541) (lf 945837291984273428) (lf 121509793849541) (lf 121509793849541)) (node (lf 66528306159701) (lf 8560199052099731406856) (lf 66528306159701) (lf 66528306159701)) (node (lf 3285391) (lf 891820483057057834) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597579) (lf 13087244316) (lf 891820485607211076) (lf 1597579)) (node (lf 127005875364007) (lf 95663954591790) (lf 127005875364007) (lf 127005875364007)) (node (lf 138003407855819) (lf 1004410481391730744) (lf 138003407855819) (lf 138003407855819)) (node (lf 974943) (lf 134154915053580) (lf 974943) (lf 974943))) (node (node (lf 42333143932939) (lf 131952334995520) (lf 1099005866923688040) (lf 42333143932939)) (node (lf 101717107957927) (lf 963882476215369804) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443580645) (lf 115455969452114) (lf 16443580645) (lf 16443580645)) (node (lf 3440925) (lf 972892978165727252) (lf 3440925) (lf 3440925))) (node (node (lf 10268876933) (lf 927820694518611984) (lf 10268876933) (lf 10268876933)) (node (lf 5839118407) (lf 1044940126038065160) (lf 5839118407) (lf 5839118407)) (node (lf 7449927727) (lf 747672307753074696) (lf 7449927727) (lf 7449927727)) (node (lf 3424585) (lf 14496399396) (lf 3424585) (lf 3424585))) (node (node (lf 18143888187405) (lf 136347495432220) (lf 18143888187405) (lf 18143888187405)) (node (lf 16174932113) (lf 107758515421220) (lf 16174932113) (lf 16174932113)) (node (lf 8121147447) (lf 1098953083654602760) (lf 8121147447) (lf 8121147447)) (node (lf 3506553) (lf 134154915053610) (lf 3506553) (lf 3506553)))) (node (node (node (lf 107762072748165) (lf 6442999848) (lf 1044956072983199812) (lf 107762072748165)) (node (lf 10920724715757726105608) (lf 1080963973643763766) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 794719) (lf 1004413780731969604) (lf 794719) (lf 794719)) (node (lf 8658067577) (lf 81371108507668) (lf 8658067577) (lf 8658067577))) (node (node (lf 9731956871) (lf 1080977173353726030) (lf 9731956871) (lf 9731956871)) (node (lf 35737953443865) (lf 1117005965339394126) (lf 35737953443865) (lf 35737953443865)) (node (lf 16040911047) (lf 134155184103540) (lf 16040911047) (lf 16040911047)) (node (lf 3309863) (lf 828753594659684388) (lf 3309863) (lf 3309863))) (node (node (lf 12282159239) (lf 927825091356852248) (lf 12282159239) (lf 12282159239)) (node (lf 180324605132808) (lf 105015708942348) (lf 180324605132808) (lf 180324605132808)) (node (lf 1657386792662171752) (lf 6789203534629336137736) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3391829) (lf 7305739406784581795878) (lf 3391829) (lf 3391829))) (node (node (lf 1319055) (lf 95663954444328) (lf 1319055) (lf 1319055)) (node (lf 102158438020456222141603906) (lf 12818677796) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13872528070710259515496) (lf 101158828146700) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 3539327) (lf 9002920932959310135346) (lf 3539327) (lf 3539327)))) (node (node (node (lf 11208417415) (lf 107214597996598) (lf 1044956073117417542) (lf 11208417415)) (node (lf 1071961176664227982) (lf 6443139130) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 942183) (lf 1004413780866187334) (lf 942183) (lf 942183)) (node (lf 3260675) (lf 7305712375291212873748) (lf 3260675) (lf 3260675))) (node (node (lf 9731956873) (lf 1117024659922944112) (lf 9731956873) (lf 9731956873)) (node (lf 11585104751532957843482) (lf 12818571276) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 108807751488355205487820840) (lf 118756382703624) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3277107) (lf 97863783039012) (lf 3277107) (lf 3277107))) (node (node (lf 84122774184073) (lf 918817891968090136) (lf 84122774184073) (lf 84122774184073)) (node (lf 129207314784459) (lf 14967078924) (lf 129207314784459) (lf 129207314784459)) (node (lf 7986896947) (lf 7748515291257270468616) (lf 7986896947) (lf 7986896947)) (node (lf 3514795) (lf 8560235097389424853030) (lf 3514795) (lf 3514795))) (node (node (lf 2214797329) (lf 136347495383080) (lf 2214797329) (lf 2214797329)) (node (lf 1531287650685190164) (lf 945860936248999974) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 136905641107641) (lf 14764294156) (lf 136905641107641) (lf 136905641107641)) (node (lf 963859940119330832) (lf 8560172056890246201400) (lf 963859940119330832) (lf 963859940119330832))))) (node (node (node (node (lf 548883) (lf 4496621596) (lf 1098997068683182136) (lf 548883)) (node (lf 1368103) (lf 8322187304) (lf 1368103) (lf 1368103)) (node (lf 136354006220952) (lf 14967078954) (lf 136354006220952) (lf 136354006220952)) (node (lf 14020102025499227619436) (lf 1044943972181000204) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 83572548509830) (lf 5637668899) (lf 118761349546066) (lf 83572548509830)) (node (lf 2007219) (lf 119853210615872) (lf 2007219) (lf 2007219)) (node (lf 8929278100447367282850) (lf 1044946171204460618) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522833) (lf 9002893894868871446548) (lf 3522833) (lf 3522833))) (node (node (lf 12013756563) (lf 9150404794865009737744) (lf 12013756563) (lf 12013756563)) (node (lf 1728707) (lf 882780300131205128) (lf 1728707) (lf 1728707)) (node (lf 13429734148749317144652) (lf 74769609555976) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3506497) (lf 1044943972181000228) (lf 3506497) (lf 3506497))) (node (node (lf 7969822190145161560200) (lf 6442778652) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12322920488879339945998) (lf 120956211945492) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13724936103172250681444) (lf 990907375869902856) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3482023) (lf 1044942872669356074) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409359877) (lf 4295295011) (lf 990902981849858116) (lf 1409359877)) (node (lf 1035927981061849222) (lf 918829987938271278) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 9224371956933029675210) (lf 945860937456959544) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105591) (lf 127550597431308) (lf 2105591) (lf 2105591))) (node (node (lf 9887797105876965343236) (lf 136347495456832) (lf 134155183489132) (lf 9887797105876965343236)) (node (lf 7010591510958326464662) (lf 8043744298613848326220) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892455) (lf 127557845901416) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 120960775782420) (lf 3359007) (lf 3359007))) (node (node (lf 1677910023) (lf 1080943082923098128) (lf 1677910023) (lf 1677910023)) (node (lf 98531217821735768159698950) (lf 1098983321566609416) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194319) (lf 972868788104249352) (lf 16175194319) (lf 16175194319)) (node (lf 3244363) (lf 134155183489060) (lf 3244363) (lf 3244363))) (node (node (lf 270351) (lf 113256140750876) (lf 270351) (lf 270351)) (node (lf 131955221430416) (lf 111057050353700) (lf 131955221430416) (lf 131955221430416)) (node (lf 16712130791) (lf 882786895388639244) (lf 16712130791) (lf 16712130791)) (node (lf 3375485) (lf 9002839868166017318962) (lf 3375485) (lf 3375485)))) (node (node (node (lf 2617368583) (lf 10939760680) (lf 9003056050843736145988) (lf 2617368583)) (node (lf 10920940896786378424328) (lf 927841585239539766) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1827035) (lf 118760409915460) (lf 1827035) (lf 1827035)) (node (lf 8658034801) (lf 6789149498030877360148) (lf 8658034801) (lf 8658034801))) (node (node (lf 11745222791) (lf 131954482479188) (lf 11745222791) (lf 11745222791)) (node (lf 11511056563710617518104) (lf 131948912312404) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 15503777959) (lf 127550597431391) (lf 15503777959) (lf 15503777959)) (node (lf 3162411) (lf 120957419438116) (lf 3162411) (lf 3162411))) (node (node (lf 1253401) (lf 1116976278524985368) (lf 1253401) (lf 1253401)) (node (lf 1663051) (lf 107758515421196) (lf 1663051) (lf 1663051)) (node (lf 16175194345) (lf 8560090965708674318344) (lf 16175194345) (lf 16175194345)) (node (lf 3490135) (lf 8560118003799113007142) (lf 3490135) (lf 3490135))) (node (node (lf 1269903) (lf 927841584031383592) (lf 1269903) (lf 1269903)) (node (lf 102158438020456222074355730) (lf 134155384815652) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13872528070710125199416) (lf 14495809548) (lf 13872528070710125199416) (lf 13872528070710125199416)) (node (lf 13086916643) (lf 118759202062386) (lf 13086916643) (lf 13086916643)))) (node (node (node (lf 1122313) (lf 107214598209590) (lf 9003056051943247773766) (lf 1122313)) (node (lf 1974417) (lf 112156629106752) (lf 1974417) (lf 1974417)) (node (lf 106994141370981130044981282) (lf 120959568175174) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 9002812830075578630164) (lf 3326211) (lf 3326211))) (node (node (lf 1319057) (lf 684626312492679184) (lf 1319057) (lf 1319057)) (node (lf 516151) (lf 14497079391) (lf 516151) (lf 516151)) (node (lf 131957033582820) (lf 1098953083653816328) (lf 131957033582820) (lf 131957033582820)) (node (lf 3408183) (lf 909828284765110308) (lf 3408183) (lf 3408183))) (node (node (lf 119309428007063) (lf 1080947480969347096) (lf 119309428007063) (lf 119309428007063)) (node (lf 8634058124478226456770) (lf 7248535564) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577896691) (lf 882780301003620360) (lf 16577896691) (lf 16577896691)) (node (lf 3228003) (lf 1098997067475222566) (lf 3228003) (lf 3228003))) (node (node (lf 6509830161) (lf 117653516058664) (lf 6509830161) (lf 6509830161)) (node (lf 12618104422856248573974) (lf 120959098208294) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136904835801273) (lf 891813885987192844) (lf 136904835801273) (lf 136904835801273)) (node (lf 89619862355984) (lf 7748524324844804292664) (lf 89619862355984) (lf 89619862355984))))) (node (node (node (node (lf 1204357) (lf 13086752796) (lf 1044936275868319800) (lf 1204357)) (node (lf 30239724199943) (lf 136347495694376) (lf 30239724199943) (lf 30239724199943)) (node (lf 12765696389844703002650) (lf 1004410480989077554) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1056891) (lf 120959835652108) (lf 1056891) (lf 1056891))) (node (node (lf 5033271307) (lf 117660831105088) (lf 1098999269451268178) (lf 5033271307)) (node (lf 2007189) (lf 131948912312384) (lf 2007189) (lf 2007189)) (node (lf 7047258181) (lf 1098989367538212938) (lf 7047258181) (lf 7047258181)) (node (lf 3326229) (lf 8560181044298291658772) (lf 3326229) (lf 3326229))) (node (node (lf 15944596496403) (lf 963849490866372624) (lf 15944596496403) (lf 15944596496403)) (node (lf 97926681115943859833552900) (lf 909801897895477256) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1957999) (lf 891787497707962376) (lf 1957999) (lf 1957999)) (node (lf 3227973) (lf 120959835652132) (lf 3227973) (lf 3227973))) (node (node (lf 3959660571) (lf 100061195714588) (lf 3959660571) (lf 3959660571)) (node (lf 13893197967) (lf 81371108990996) (lf 13893197967) (lf 13893197967)) (node (lf 13724936103172250566740) (lf 1044953869933412360) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3277173) (lf 108858899480618) (lf 3277173) (lf 3277173)))) (node (node (node (lf 2483134469) (lf 112163272884264) (lf 972892981386952772) (lf 2483134469)) (node (lf 57727112241189) (lf 1116988373153349678) (lf 57727112241189) (lf 57727112241189)) (node (lf 9224371956382669815962) (lf 120959098355768) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056439) (lf 828743699055018004) (lf 2056439) (lf 2056439))) (node (node (lf 1171471) (lf 112155823800355) (lf 1171471) (lf 1171471)) (node (lf 9076653868811560468630) (lf 1080976068271931468) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047274535) (lf 134154915668084) (lf 7047274535) (lf 7047274535)) (node (lf 3178789) (lf 1044956069761974292) (lf 3178789) (lf 3178789))) (node (node (lf 5838659591) (lf 783709901133414424) (lf 5838659591) (lf 5838659591)) (node (lf 1035941177349128326) (lf 81370235961356) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911055) (lf 9002758780282980319240) (lf 16040911055) (lf 16040911055)) (node (lf 3359055) (lf 801731996492840998) (lf 3359055) (lf 3359055))) (node (node (lf 778267) (lf 136347495694364) (lf 778267) (lf 778267)) (node (lf 1728595) (lf 14496292900) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 118757188075532) (lf 16577880247) (lf 16577880247)) (node (lf 3473789) (lf 9002893911361545863218) (lf 3473789) (lf 3473789)))) (node (node (node (lf 4765048839) (lf 107214061174830) (lf 8560199086184591867974) (lf 4765048839)) (node (lf 10994736881380117200906) (lf 100063880314934) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 193520556818464) (lf 1044942878508122180) (lf 193520556818464) (lf 193520556818464)) (node (lf 8657969217) (lf 8560036929110215540756) (lf 8657969217) (lf 8657969217))) (node (node (lf 1187857) (lf 117660831187030) (lf 1187857) (lf 1187857)) (node (lf 12416639129) (lf 1080981565830070358) (lf 12416639129) (lf 12416639129)) (node (lf 8121032807) (lf 134148204101727) (lf 8121032807) (lf 8121032807)) (node (lf 3326251) (lf 101158828195876) (lf 3326251) (lf 3326251))) (node (node (lf 31338296188949) (lf 819738699360550936) (lf 31338296188949) (lf 31338296188949)) (node (lf 99740291233317385855918146) (lf 111063492804620) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 17248952553) (lf 7453313342881852227592) (lf 17248952553) (lf 17248952553)) (node (lf 3473755) (lf 7748515307749944885286) (lf 3473755) (lf 3473755))) (node (node (lf 1564823) (lf 1116992771199516712) (lf 1564823) (lf 1564823)) (node (lf 981902380672499858) (lf 860288695038050342) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905775456473) (lf 134148203511820) (lf 136905775456473) (lf 136905775456473)) (node (lf 107212047712272) (lf 1098999267303784498) (lf 107212047712272) (lf 107212047712272)))) (node (node (node (lf 1677795335) (lf 1116992774085738550) (lf 9002956974950468698186) (lf 1677795335)) (node (lf 63225878470707) (lf 113256140750912) (lf 63225878470707) (lf 63225878470707)) (node (lf 1876163) (lf 108864469827654) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 7748461254658811691028) (lf 3293449) (lf 3293449))) (node (node (lf 3422724115) (lf 79169132396560) (lf 3422724115) (lf 3422724115)) (node (lf 1441187619047669792) (lf 105012487356424) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1925227) (lf 6567707497755597504520) (lf 1925227) (lf 1925227)) (node (lf 3211577) (lf 101162317971492) (lf 3211577) (lf 3211577))) (node (node (lf 101715094446217) (lf 9150503878454858579992) (lf 101715094446217) (lf 101715094446217)) (node (lf 8634058124478159274122) (lf 81370236092436) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880275) (lf 972886380290555912) (lf 16577880275) (lf 16577880275)) (node (lf 3211625) (lf 9003056034351061729318) (lf 3211625) (lf 3211625))) (node (node (lf 1335331) (lf 8322023464) (lf 1335331) (lf 1335331)) (node (lf 135804250415303) (lf 91266713378854) (lf 135804250415303) (lf 135804250415303)) (node (lf 9187586568371679461560) (lf 1044936275599491084) (lf 9187586568371679461560) (lf 9187586568371679461560)) (node (lf 819744752580083736) (lf 891813888537444408) (lf 819744752580083736) (lf 819744752580083736))))) (node (node (node (node (lf 1204359) (lf 13087014940) (lf 7748524331441874059332) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 819750795330633774) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121510733439131) (lf 122610311905330) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007735) (lf 1098993765584617484) (lf 1007735) (lf 1007735))) (node (node (lf 13624270987) (lf 10939531328) (lf 127558114541672) (lf 13624270987)) (node (lf 65424633258023) (lf 131949717749824) (lf 65424633258023) (lf 65424633258023)) (node (lf 7315693605) (lf 120960372695122) (lf 7315693605) (lf 7315693605)) (node (lf 3490073) (lf 972888580119150612) (lf 3490073) (lf 3490073))) (node (node (lf 10182728842672787832836) (lf 1116971880478670864) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1026932878448541828) (lf 122610043125768) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584210991) (lf 120955406155784) (lf 7584210991) (lf 7584210991)) (node (lf 3162439) (lf 120960372588580) (lf 3162439) (lf 3162439))) (node (node (lf 14698111123) (lf 5637668892) (lf 14698111123) (lf 14698111123)) (node (lf 131405532717255) (lf 12818137124) (lf 131405532717255) (lf 131405532717255)) (node (lf 2023543) (lf 120955406745608) (lf 2023543) (lf 2023543)) (node (lf 3375481) (lf 1044946171204288554) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630814725) (lf 13086916648) (lf 120960776175684) (lf 4630814725)) (node (lf 31338833158153) (lf 918834384642506806) (lf 31338833158153) (lf 31338833158153)) (node (lf 14832845004) (lf 891820491177246788) (lf 14832845004) (lf 14832845004)) (node (lf 2023647) (lf 945837291111481364) (lf 2023647) (lf 2023647))) (node (node (lf 5301739535) (lf 112163273048140) (lf 5301739535) (lf 5301739535)) (node (lf 66524816023607) (lf 113256140800078) (lf 66524816023607) (lf 66524816023607)) (node (lf 16040927463) (lf 127558315901032) (lf 16040927463) (lf 16040927463)) (node (lf 3309861) (lf 9003056024455457079316) (lf 3309861) (lf 3309861))) (node (node (lf 12282175639) (lf 783709901133512728) (lf 12282175639) (lf 12282175639)) (node (lf 4765294601) (lf 105014500835340) (lf 4765294601) (lf 4765294601)) (node (lf 1974385) (lf 909801896485928968) (lf 1974385) (lf 1974385)) (node (lf 3162451) (lf 1098969576328478758) (lf 3162451) (lf 3162451))) (node (node (lf 778255) (lf 95661806960680) (lf 778255) (lf 778255)) (node (lf 50033483997203) (lf 14967078948) (lf 50033483997203) (lf 50033483997203)) (node (lf 2039929) (lf 1098959680723648524) (lf 2039929) (lf 2039929)) (node (lf 3383707) (lf 9002902918560800620594) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208302727) (lf 107214061436974) (lf 120960776192070) (lf 11208302727)) (node (lf 11142328850567594852366) (lf 119852807749690) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 843877) (lf 1098986074036666436) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 909808493555695636) (lf 3162371) (lf 3162371))) (node (node (lf 1224996691971784716) (lf 131954482479200) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 136351858475160) (lf 1117024657037197408) (lf 136351858475160) (lf 136351858475160)) (node (lf 8121098345) (lf 828737101985054728) (lf 8121098345) (lf 8121098345)) (node (lf 3506479) (lf 127550328487972) (lf 3506479) (lf 3506479))) (node (node (lf 10330428900450345598996) (lf 8855256894083166552088) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 99740291233317385788735498) (lf 14497079308) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986913395) (lf 8560117987306438590472) (lf 7986913395) (lf 7986913395)) (node (lf 3408225) (lf 8560181054193896308774) (lf 3408225) (lf 3408225))) (node (node (lf 2214830105) (lf 5637619752) (lf 2214830105) (lf 2214830105)) (node (lf 64327135158341) (lf 1004410480183771174) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303956283609) (lf 118758396182540) (lf 141303956283609) (lf 141303956283609)) (node (lf 89619861864464) (lf 7453367412465659838520) (lf 89619861864464) (lf 89619861864464)))) (node (node (node (lf 2751602697) (lf 13086752826) (lf 1098997069891141706) (lf 2751602697)) (node (lf 11289920813158002606098) (lf 117653516222528) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1892547) (lf 1098987168514957382) (lf 1892547) (lf 1892547)) (node (lf 3260685) (lf 828743702544842772) (lf 3260685) (lf 3260685))) (node (node (lf 5570256915) (lf 79169132494864) (lf 5570256915) (lf 5570256915)) (node (lf 1597507) (lf 105012487553032) (lf 1597507) (lf 1597507)) (node (lf 16040943819) (lf 7453151213295266594824) (lf 16040943819) (lf 16040943819)) (node (lf 3391803) (lf 945863679390810148) (lf 3391803) (lf 3391803))) (node (node (lf 119307817394313) (lf 1116976278525444120) (lf 119307817394313) (lf 119307817394313)) (node (lf 59928551710733) (lf 882810540257738772) (lf 59928551710733) (lf 59928551710733)) (node (lf 16309182643) (lf 9002902895471056437256) (lf 16309182643) (lf 16309182643)) (node (lf 3244397) (lf 882806686598234154) (lf 3244397) (lf 3244397))) (node (node (lf 417827) (lf 1080976068271767592) (lf 417827) (lf 417827)) (node (lf 9076798002144061571222) (lf 1099000915765919782) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615707) (lf 945863679390810124) (lf 8389615707) (lf 8389615707)) (node (lf 927848735823216664) (lf 8560199078488010473528) (lf 927848735823216664) (lf 927848735823216664)))))) (node (node (node (node (node (lf 155655) (lf 1080971123154092056) (lf 120960776077368) (lf 155655)) (node (lf 10773348921001831055364) (lf 6443139112) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14564376728) (lf 122608834625578) (lf 14564376728) (lf 14564376728)) (node (lf 138004951548122) (lf 1098986069003108364) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 684626317392527492) (lf 112163272884288) (lf 9003056054142271029322) (lf 684626317392527492)) (node (lf 1515699) (lf 117654187327552) (lf 1515699) (lf 1515699)) (node (lf 1990851) (lf 120959835824202) (lf 1990851) (lf 1990851)) (node (lf 3440913) (lf 990899680093700116) (lf 3440913) (lf 3440913))) (node (node (lf 14161191059) (lf 79173159026704) (lf 14161191059) (lf 14161191059)) (node (lf 1614019) (lf 860285394489851912) (lf 1614019) (lf 1614019)) (node (lf 68727060930661) (lf 666607518889443336) (lf 68727060930661) (lf 68727060930661)) (node (lf 3408193) (lf 1098986069003108388) (lf 3408193) (lf 3408193))) (node (node (lf 7969822190145161576596) (lf 113254932480028) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 14832738501) (lf 118760074805268) (lf 14832738501) (lf 14832738501)) (node (lf 68727329415253) (lf 909801898767892488) (lf 68727329415253) (lf 68727329415253)) (node (lf 3375473) (lf 909834881834975274) (lf 3375473) (lf 3375473)))) (node (node (node (lf 7158066364012550996100) (lf 107214061027368) (lf 9002902928456405270596) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 1080959575597252654) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410684874907) (lf 891817741928415288) (lf 120410684874907) (lf 120410684874907)) (node (lf 909407) (lf 127558113624076) (lf 909407) (lf 909407))) (node (node (lf 15944059559941) (lf 131954482479168) (lf 134154915053676) (lf 15944059559941)) (node (lf 101717107859607) (lf 981896874993287244) (lf 101717107859607) (lf 101717107859607)) (node (lf 15638241477) (lf 14765719743) (lf 15638241477) (lf 15638241477)) (node (lf 3473693) (lf 990907376675209236) (lf 3473693) (lf 3473693))) (node (node (lf 83572884127876) (lf 79171280338960) (lf 83572884127876) (lf 83572884127876)) (node (lf 5839052807) (lf 105012488142856) (lf 5839052807) (lf 5839052807)) (node (lf 7449731119) (lf 6789149491433807593480) (lf 7449731119) (lf 7449731119)) (node (lf 3457353) (lf 134154915053604) (lf 3457353) (lf 3457353))) (node (node (lf 1279039888305635348) (lf 8322023452) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 16174915729) (lf 122608700391460) (lf 16174915729) (lf 16174915729)) (node (lf 7986798647) (lf 81366276538380) (lf 7986798647) (lf 7986798647)) (node (lf 3539321) (lf 1099005860212703274) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1105927) (lf 13087014952) (lf 120959433277508) (lf 1105927)) (node (lf 10920940896786378440740) (lf 1116992771199598646) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 778331) (lf 945863686705791044) (lf 778331) (lf 778331)) (node (lf 8658067569) (lf 1098959680723779604) (lf 8658067569) (lf 8658067569))) (node (node (lf 13892722831) (lf 117660831105108) (lf 13892722831) (lf 13892722831)) (node (lf 66524816023593) (lf 113258019946574) (lf 66524816023593) (lf 66524816023593)) (node (lf 16040911015) (lf 134155183489119) (lf 16040911015) (lf 16040911015)) (node (lf 3326247) (lf 882796790993436708) (lf 3326247) (lf 3326247))) (node (node (lf 14429642887) (lf 83568521183256) (lf 14429642887) (lf 14429642887)) (node (lf 1477237857080344584) (lf 101161445556236) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 1657395039200723052) (lf 7453286321284087955464) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3359063) (lf 7453313359374526644262) (lf 3359063) (lf 3359063))) (node (node (lf 1564833) (lf 100059450884136) (lf 1564833) (lf 1564833)) (node (lf 102157552558725185994768402) (lf 7248535588) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13872528070710259515448) (lf 107756703219724) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 89620398759960) (lf 8560235103986494619698) (lf 89620398759960) (lf 89620398759960)))) (node (node (node (lf 13355901063) (lf 100066497396790) (lf 120959567495238) (lf 13355901063)) (node (lf 1433745) (lf 131948912312378) (lf 1433745) (lf 1433745)) (node (lf 843843) (lf 945864779774967878) (lf 843843) (lf 843843)) (node (lf 3285391) (lf 7453286327881157722132) (lf 3285391) (lf 3285391))) (node (node (lf 1187983) (lf 136350381604984) (lf 1187983) (lf 1187983)) (node (lf 1564735) (lf 122606687084582) (lf 1564735) (lf 1564735)) (node (lf 136905372803303) (lf 120955405959176) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309875) (lf 1098976173398310948) (lf 3309875) (lf 3309875))) (node (node (lf 119307280507029) (lf 927825091357048856) (lf 119307280507029) (lf 119307280507029)) (node (lf 120410282221707) (lf 127556167467020) (lf 120410282221707) (lf 120410282221707)) (node (lf 8255332435) (lf 972885280778911752) (lf 8255332435) (lf 8255332435)) (node (lf 3539297) (lf 9002956955159259398182) (lf 3539297) (lf 3539297))) (node (node (lf 4362346521) (lf 112155286831144) (lf 4362346521) (lf 4362346521)) (node (lf 1761367) (lf 1004418176765280294) (lf 1761367) (lf 1761367)) (node (lf 141303956185305) (lf 118759201587212) (lf 141303956185305) (lf 141303956185305)) (node (lf 89619862126608) (lf 882806689282687032) (lf 89619862126608) (lf 89619862126608))))) (node (node (node (node (lf 77978150488493595035746308) (lf 100066497314844) (lf 1044956072177893432) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 117654187327528) (lf 30239724216359) (lf 30239724216359)) (node (lf 16644776088) (lf 127556167467050) (lf 16644776088) (lf 16644776088)) (node (lf 14020102025499227619436) (lf 108858899480588) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 83572548509828) (lf 10939433024) (lf 1098997070428012626) (lf 83572548509828)) (node (lf 16443138197) (lf 1080983764853276736) (lf 16443138197) (lf 16443138197)) (node (lf 1876069) (lf 111063493083210) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 7453376399873705295892) (lf 3178773) (lf 3178773))) (node (node (lf 14161240211) (lf 79169132642320) (lf 14161240211) (lf 14161240211)) (node (lf 1613893) (lf 1004410478170505224) (lf 1613893) (lf 1613893)) (node (lf 13429788193594314408012) (lf 801715503818375176) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3522881) (lf 108858899480612) (lf 3522881) (lf 3522881))) (node (node (lf 1269787) (lf 136347495235612) (lf 1269787) (lf 1269787)) (node (lf 12322920488879339913230) (lf 122610311659540) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13724936103172250681428) (lf 8560235080896750436360) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3506545) (lf 107759387836458) (lf 3506545) (lf 3506545)))) (node (node (node (lf 2483101701) (lf 10939269160) (lf 8560199085085080240196) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 927837187193028654) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8191345281055680184474) (lf 118760075100216) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105583) (lf 1099005860212703244) (lf 2105583) (lf 2105583))) (node (node (lf 9887797112474236461066) (lf 136352529055808) (lf 1099005860212736104) (lf 9887797112474236461066)) (node (lf 9076653869361651925158) (lf 963882476886474828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7449944167) (lf 14497079404) (lf 7449944167) (lf 7449944167)) (node (lf 3408159) (lf 1044953870738718740) (lf 3408159) (lf 3408159))) (node (node (lf 3691192343) (lf 1116971880478933008) (lf 3691192343) (lf 3691192343)) (node (lf 127008023044231) (lf 1098953083654496264) (lf 127008023044231) (lf 127008023044231)) (node (lf 16175194287) (lf 990883186613731336) (lf 16175194287) (lf 16175194287)) (node (lf 3260747) (lf 127550597431332) (lf 3260747) (lf 3260747))) (node (node (lf 778273) (lf 6443139100) (lf 778273) (lf 778273)) (node (lf 131955221430416) (lf 115461539381284) (lf 131955221430416) (lf 131955221430416)) (node (lf 16712130775) (lf 891794094777597964) (lf 16712130775) (lf 16712130775)) (node (lf 3391869) (lf 7748515314347014651954) (lf 3391869) (lf 3391869)))) (node (node (node (lf 4764852231) (lf 8322048040) (lf 1098986069003436100) (lf 4764852231)) (node (lf 32438747488267) (lf 9150512902146787754038) (lf 32438747488267) (lf 32438747488267)) (node (lf 1827031) (lf 122610043617348) (lf 1827031) (lf 1827031)) (node (lf 8658034785) (lf 7231871355800711905300) (lf 8658034785) (lf 8658034785))) (node (node (lf 13892706439) (lf 136350381572180) (lf 13892706439) (lf 13892706439)) (node (lf 11511308769138242404392) (lf 136347495694420) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 9076870068535266164902) (lf 1099005865245966440) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244331) (lf 1044926379994693668) (lf 3244331) (lf 3244331))) (node (node (lf 13745439023113) (lf 83571205537816) (lf 13745439023113) (lf 13745439023113)) (node (lf 58829174317131) (lf 108864469516300) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175194345) (lf 9002812823478508863496) (lf 16175194345) (lf 16175194345)) (node (lf 3359067) (lf 828753598149492774) (lf 3359067) (lf 3359067))) (node (node (lf 1564827) (lf 100061195714600) (lf 1564827) (lf 1564827)) (node (lf 133605361377491) (lf 105014500868134) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905775554793) (lf 14764245004) (lf 136905775554793) (lf 136905775554793)) (node (lf 10939433027) (lf 1098997068280528946) (lf 10939433027) (lf 10939433027)))) (node (node (node (lf 22541129293831) (lf 107214598307894) (lf 1098987168515063878) (lf 22541129293831)) (node (lf 16107552912) (lf 1080976068271767616) (lf 16107552912) (lf 16107552912)) (node (lf 1892581) (lf 120959567388742) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 7231952420594004721684) (lf 3350935) (lf 3350935))) (node (node (lf 1204243) (lf 7526956208386795044880) (lf 1204243) (lf 1204243)) (node (lf 516143) (lf 14967078975) (lf 516143) (lf 516143)) (node (lf 136355080093924) (lf 666607514057605128) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424567) (lf 118759604289572) (lf 3424567) (lf 3424567))) (node (node (lf 88520954912905) (lf 1116976278525181976) (lf 88520954912905) (lf 88520954912905)) (node (lf 8043708269824413548682) (lf 134153237331980) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846332147) (lf 9002893888271801679880) (lf 16846332147) (lf 16846332147)) (node (lf 3260771) (lf 1044956070969933862) (lf 3260771) (lf 3260771))) (node (node (lf 6510092321) (lf 6442975272) (lf 6510092321) (lf 6510092321)) (node (lf 119311441748167) (lf 122610311807014) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302812360920) (lf 909828284765110284) (lf 9445854497302812360920) (lf 9445854497302812360920)) (node (lf 89620398440472) (lf 972886383511781432) (lf 89620398440472) (lf 89620398440472))))) (node (node (node (node (lf 1335429) (lf 10939432988) (lf 9003056044246666379320) (lf 1335429)) (node (lf 56628540203047) (lf 8322285608) (lf 56628540203047) (lf 56628540203047)) (node (lf 12765696389844702937114) (lf 1004411580500721714) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1056887) (lf 1044946171204288524) (lf 1056887) (lf 1056887))) (node (node (lf 2885804043) (lf 119852807749667) (lf 1044950569519480914) (lf 2885804043)) (node (lf 134152768077972) (lf 136347495694400) (lf 134152768077972) (lf 134152768077972)) (node (lf 7047258149) (lf 118761350226002) (lf 7047258149) (lf 7047258149)) (node (lf 3375385) (lf 891794097328144404) (lf 3375385) (lf 3375385))) (node (node (lf 46731190509587) (lf 981863889644290064) (lf 46731190509587) (lf 46731190509587)) (node (lf 125907840311429) (lf 945830694914506760) (lf 125907840311429) (lf 125907840311429)) (node (lf 7584211051) (lf 909801896485879816) (lf 7584211051) (lf 7584211051)) (node (lf 3260741) (lf 1044946171204288548) (lf 3260741) (lf 3260741))) (node (node (lf 6107144219) (lf 1116992771199516700) (lf 6107144219) (lf 6107144219)) (node (lf 16040714439) (lf 122605479493652) (lf 16040714439) (lf 16040714439)) (node (lf 16712114419) (lf 118756383490056) (lf 16712114419) (lf 16712114419)) (node (lf 3309941) (lf 945866977925742634) (lf 3309941) (lf 3309941)))) (node (node (node (lf 4630618117) (lf 113262784528424) (lf 990907379896434756) (lf 4630618117)) (node (lf 31338833174537) (lf 95665833902126) (lf 31338833174537) (lf 31338833174537)) (node (lf 14832845004) (lf 120958627864632) (lf 14832845004) (lf 14832845004)) (node (lf 2056431) (lf 882786895388770324) (lf 2056431) (lf 2056431))) (node (node (lf 1140973579) (lf 112163272949836) (lf 1140973579) (lf 1140973579)) (node (lf 1515577) (lf 1117004865827766348) (lf 1515577) (lf 1515577)) (node (lf 7449927719) (lf 134154915053663) (lf 7449927719) (lf 7449927719)) (node (lf 3195173) (lf 120956212051988) (lf 3195173) (lf 3195173))) (node (node (lf 5838921751) (lf 819738698689249304) (lf 5838921751) (lf 5838921751)) (node (lf 1035945575395639430) (lf 122605478772748) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911023) (lf 828737101985300488) (lf 16040911023) (lf 16040911023)) (node (lf 3440975) (lf 828753594659717158) (lf 3440975) (lf 3440975))) (node (node (lf 188431) (lf 8322285596) (lf 188431) (lf 188431)) (node (lf 50033618231379) (lf 14967046180) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577781975) (lf 120956211331084) (lf 16577781975) (lf 16577781975)) (node (lf 3506557) (lf 7453376416366379712562) (lf 3506557) (lf 3506557)))) (node (node (node (lf 79187223900077411688054791) (lf 927848737299611694) (lf 9002920943954426413126) (lf 79187223900077411688054791)) (node (lf 1433647) (lf 1080963973644025910) (lf 1433647) (lf 1433647)) (node (lf 1585337444088922144) (lf 1044942872669577284) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8657838145) (lf 747678909252026388) (lf 8657838145) (lf 8657838145))) (node (node (lf 18143082815497) (lf 1117010366271782998) (lf 18143082815497) (lf 18143082815497)) (node (lf 16711622839) (lf 117656066457686) (lf 16711622839) (lf 16711622839)) (node (lf 66527500754985) (lf 666607512983797768) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359023) (lf 107756703268900) (lf 3359023) (lf 3359023))) (node (node (lf 31337759285257) (lf 7527091320773662916632) (lf 31337759285257) (lf 31337759285257)) (node (lf 99739700883462732043010058) (lf 111057050353676) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974505) (lf 7748461248061741924360) (lf 1974505) (lf 1974505)) (node (lf 3490139) (lf 972885282792177702) (lf 3490139) (lf 3490139))) (node (node (lf 1826967) (lf 100063880069160) (lf 1826967) (lf 1826967)) (node (lf 1089988771729391762) (lf 1004403883113906214) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775456441) (lf 801731996492808204) (lf 136905775456441) (lf 136905775456441)) (node (lf 878297594512916496) (lf 9003056040948131495986) (lf 878297594512916496) (lf 878297594512916496)))) (node (node (node (lf 1140924421) (lf 100066497888310) (lf 120960776224842) (lf 1140924421)) (node (lf 63225878437907) (lf 1080977167783411776) (lf 63225878437907) (lf 63225878437907)) (node (lf 1876131) (lf 108858899685446) (lf 1876131) (lf 1876131)) (node (lf 3178765) (lf 972878684514353172) (lf 3178765) (lf 3178765))) (node (node (lf 5570207763) (lf 79171279880208) (lf 5570207763) (lf 5570207763)) (node (lf 1441222253865320504) (lf 74773166129160) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7315742795) (lf 6789068426640514777096) (lf 7315742795) (lf 7315742795)) (node (lf 3227961) (lf 1098979471933243428) (lf 3227961) (lf 3227961))) (node (node (lf 119307280490633) (lf 927825092565123096) (lf 119307280490633) (lf 119307280490633)) (node (lf 1679437) (lf 860278798225293332) (lf 1679437) (lf 1679437)) (node (lf 16577880243) (lf 990900778800037896) (lf 16577880243) (lf 16577880243)) (node (lf 3228009) (lf 1098969576329019430) (lf 3228009) (lf 3228009))) (node (node (lf 303139) (lf 112155823800360) (lf 303139) (lf 303139)) (node (lf 119311441649815) (lf 105014501408806) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854497302006923448) (lf 101162317971468) (lf 9445854497302006923448) (lf 9445854497302006923448)) (node (lf 878301993096364056) (lf 9002902921859335503928) (lf 878301993096364056) (lf 878301993096364056))))) (node (node (node (node (lf 1335431) (lf 136350381572124) (lf 972886384317087812) (lf 1335431)) (node (lf 88859811120685952419553314) (lf 95661807058990) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 138003542139083) (lf 1044940128856637490) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007727) (lf 14765719564) (lf 1007727) (lf 1007727))) (node (node (lf 13624369291) (lf 6442999872) (lf 14765719660) (lf 13624369291)) (node (lf 93694038668630720082395158) (lf 136347764326464) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7852564549) (lf 122610312167506) (lf 7852564549) (lf 7852564549)) (node (lf 3522841) (lf 990902978628632596) (lf 3522841) (lf 3522841))) (node (node (lf 10182981044251920580612) (lf 79173159223312) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 125357547602052) (lf 120959097962504) (lf 125357547602052) (lf 125357547602052)) (node (lf 7449960527) (lf 1044909887320260616) (lf 7449960527) (lf 7449960527)) (node (lf 3293511) (lf 1098993765584617508) (lf 3293511) (lf 3293511))) (node (node (lf 14698111115) (lf 119852807749660) (lf 14698111115) (lf 14698111115)) (node (lf 8781650092016033906830) (lf 105015306240036) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147507) (lf 1098999264485212168) (lf 8121147507) (lf 8121147507)) (node (lf 3424633) (lf 111057922768938) (lf 3424633) (lf 3424633)))) (node (node (node (lf 10000343173) (lf 117660831105064) (lf 1044953873959944260) (lf 10000343173)) (node (lf 57728185999397) (lf 927841584031465526) (lf 57728185999397) (lf 57728185999397)) (node (lf 14832845004) (lf 891820484734795844) (lf 14832845004) (lf 14832845004)) (node (lf 2023615) (lf 118757188206612) (lf 2023615) (lf 2023615))) (node (node (lf 3154239499) (lf 112163273277516) (lf 3154239499) (lf 3154239499)) (node (lf 31339772715033) (lf 963883576398102606) (lf 31339772715033) (lf 31339772715033)) (node (lf 16577798375) (lf 14765514860) (lf 16577798375) (lf 16577798375)) (node (lf 3326245) (lf 1098959680724369428) (lf 3326245) (lf 3326245))) (node (node (lf 14429659287) (lf 819738698689347608) (lf 14429659287) (lf 14429659287)) (node (lf 7047012361) (lf 122606686879756) (lf 7047012361) (lf 7047012361)) (node (lf 62129856946281) (lf 118756382949384) (lf 62129856946281) (lf 62129856946281)) (node (lf 3277139) (lf 801732000385220646) (lf 3277139) (lf 3277139))) (node (node (lf 86441664369572614215221262) (lf 918829986595848232) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 63228026216531) (lf 127556167467044) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528440393833) (lf 91262015537164) (lf 66528440393833) (lf 66528440393833)) (node (lf 3408255) (lf 7748542335944778924082) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13355786375) (lf 1080971124630487086) (lf 1044953874094161990) (lf 13355786375)) (node (lf 11142328850567594819598) (lf 6442975290) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 876645) (lf 1098986069003329604) (lf 876645) (lf 876645)) (node (lf 3187075) (lf 118757188255764) (lf 3187075) (lf 3187075))) (node (node (lf 1224996691971784712) (lf 136350381572192) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 32439015923739) (lf 131949717749856) (lf 32439015923739) (lf 32439015923739)) (node (lf 66528037642281) (lf 882780298318807048) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522863) (lf 7248101412) (lf 3522863) (lf 3522863))) (node (node (lf 10330428896601853558792) (lf 9150404799263056248856) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 120410416455883) (lf 14496292876) (lf 120410416455883) (lf 120410416455883)) (node (lf 7852679251) (lf 828737105475076104) (lf 7852679251) (lf 7852679251)) (node (lf 3440993) (lf 891803992932794406) (lf 3440993) (lf 3440993))) (node (node (lf 2214830097) (lf 117653516009512) (lf 2214830097) (lf 2214830097)) (node (lf 46734814781461) (lf 891817740720455718) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956283577) (lf 1044926379994693644) (lf 141303956283577) (lf 141303956283577)) (node (lf 79169334018064) (lf 7748515317645549535288) (lf 79169334018064) (lf 79169334018064)))) (node (node (node (lf 2751668233) (lf 10939433018) (lf 1044956073385853002) (lf 2751668233)) (node (lf 11289920815357025861650) (lf 6443139136) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1892515) (lf 1099000917913403462) (lf 1892515) (lf 1892515)) (node (lf 3293453) (lf 9002839851673342902292) (lf 3293453) (lf 3293453))) (node (node (lf 5570453523) (lf 918813493921382416) (lf 5570453523) (lf 5570453523)) (node (lf 565315) (lf 122604673597448) (lf 565315) (lf 565315)) (node (lf 16846250187) (lf 7748299118475156291592) (lf 16846250187) (lf 16846250187)) (node (lf 3506491) (lf 118760409694244) (lf 3506491) (lf 3506491))) (node (node (lf 119309428072601) (lf 83571205996568) (lf 119309428072601) (lf 119309428072601)) (node (lf 59928551661581) (lf 1004410478975811604) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224480056519836713138) (lf 7748542312855034740744) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3260781) (lf 909828284765110314) (lf 3260781) (lf 3260781))) (node (node (lf 1368227) (lf 1117004865827602472) (lf 1368227) (lf 1368227)) (node (lf 9076798002144061472918) (lf 105015306240042) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615675) (lf 118760409694220) (lf 8389615675) (lf 8389615675)) (node (lf 963859940656201752) (lf 909828287046959160) (lf 963859940656201752) (lf 963859940656201752)))))) (node (node (node (node (node (lf 548871) (lf 1116982327987077144) (lf 1044953873154637880) (lf 548871)) (node (lf 10773348921001831055364) (lf 131948912214056) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 136354006220952) (lf 111063492804650) (lf 136354006220952) (lf 136354006220952)) (node (lf 68727732084845) (lf 118760543928332) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 79174032212100) (lf 113260637044800) (lf 120960776290386) (lf 79174032212100)) (node (lf 16443187379) (lf 1080981565829988416) (lf 16443187379) (lf 16443187379)) (node (lf 1990819) (lf 122610312101962) (lf 1990819) (lf 1990819)) (node (lf 3457297) (lf 8560172037099036901396) (lf 3457297) (lf 3457297))) (node (node (lf 12013723795) (lf 783705504295010320) (lf 12013723795) (lf 12013723795)) (node (lf 1630403) (lf 860288693024784392) (lf 1630403) (lf 1630403)) (node (lf 68727060930637) (lf 9002677715489687502856) (lf 68727060930637) (lf 68727060930637)) (node (lf 3440961) (lf 118760543928356) (lf 3440961) (lf 3440961))) (node (node (lf 7969822186296669536392) (lf 5637472284) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 120960038027460) (lf 118757188689940) (lf 120960038027460) (lf 120960038027460)) (node (lf 68727597867109) (lf 9002920909869565952008) (lf 68727597867109) (lf 68727597867109)) (node (lf 3441009) (lf 118760409694250) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1089541) (lf 107214597963816) (lf 7748542345840383574084) (lf 1089541)) (node (lf 1035927981531652258) (lf 1116988373153087534) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 138003407855771) (lf 1004411580903374904) (lf 138003407855771) (lf 138003407855771)) (node (lf 115457138689183988937637950) (lf 14764834828) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 42333143965709) (lf 136347495432227) (lf 127558113656936) (lf 42333143965709)) (node (lf 135802102669479) (lf 112156629172300) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443547845) (lf 14765719647) (lf 16443547845) (lf 16443547845)) (node (lf 3490077) (lf 8560235087493820203028) (lf 3490077) (lf 3490077))) (node (node (lf 1237015) (lf 963849491537641488) (lf 1237015) (lf 1237015)) (node (lf 47834057990151) (lf 74774039224328) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175194347) (lf 7231871349203642138632) (lf 16175194347) (lf 16175194347)) (node (lf 3539273) (lf 127558113624100) (lf 3539273) (lf 3539273))) (node (node (lf 1279039888305635340) (lf 112155823800348) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 16107815116) (lf 108864469516324) (lf 16107815116) (lf 16107815116)) (node (lf 7986667575) (lf 747678904554258444) (lf 7986667575) (lf 7986667575)) (node (lf 3187075) (lf 7231952437086679138354) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617319431) (lf 131952334995496) (lf 1098999268511744068) (lf 2617319431)) (node (lf 10920940888539839889416) (lf 100063880151094) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 778327) (lf 945863680263340100) (lf 778327) (lf 778327)) (node (lf 8658067553) (lf 747678904822841364) (lf 8658067553) (lf 8658067553))) (node (node (lf 11745222795) (lf 10939531348) (lf 11745222795) (lf 11745222795)) (node (lf 66524816023577) (lf 117654187327572) (lf 66524816023577) (lf 66524816023577)) (node (lf 16577781959) (lf 134155385667700) (lf 16577781959) (lf 16577781959)) (node (lf 3424553) (lf 909818389160312868) (lf 3424553) (lf 3424553))) (node (node (lf 14429905047) (lf 83569326489624) (lf 14429905047) (lf 14429905047)) (node (lf 180326886850568) (lf 122607894986764) (lf 180326886850568) (lf 180326886850568)) (node (lf 1657395039200723048) (lf 7748434226463977652232) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3424599) (lf 972878685722312742) (lf 3424599) (lf 3424599))) (node (node (lf 1826977) (lf 100059853537320) (lf 1826977) (lf 1826977)) (node (lf 102158438002440724053245970) (lf 134153237332004) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13872496543863466164280) (lf 108856349065228) (lf 13872496543863466164280) (lf 13872496543863466164280)) (node (lf 13086556195) (lf 9002956961756329164850) (lf 13086556195) (lf 13086556195)))) (node (node (node (lf 13356032135) (lf 107214598045750) (lf 1098999268645961798) (lf 13356032135)) (node (lf 1974447) (lf 136347495694394) (lf 1974447) (lf 1974447)) (node (lf 942187) (lf 1004418178912763974) (lf 942187) (lf 942187)) (node (lf 3293443) (lf 7748434233061047418900) (lf 3293443) (lf 3293443))) (node (node (lf 10805715081) (lf 684626310076760080) (lf 10805715081) (lf 10805715081)) (node (lf 532543) (lf 107764958093380) (lf 532543) (lf 532543)) (node (lf 1117024664621465828) (lf 1044909887320064008) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326259) (lf 882806686598234148) (lf 3326259) (lf 3326259))) (node (node (lf 101715094462601) (lf 83568521379864) (lf 101715094462601) (lf 101715094462601)) (node (lf 129207314800843) (lf 127550328922124) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255332403) (lf 990899679288393736) (lf 8255332403) (lf 8255332403)) (node (lf 3162467) (lf 1044953871946678310) (lf 3162467) (lf 3162467))) (node (node (lf 6509830169) (lf 113254932676648) (lf 6509830169) (lf 6509830169)) (node (lf 12617996332616565440534) (lf 118760074952742) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 141303956185273) (lf 1098976173398310924) (lf 141303956185273) (lf 141303956185273)) (node (lf 107212048171024) (lf 9002893914660080746552) (lf 107212048171024) (lf 107212048171024))))) (node (node (node (node (lf 1106053) (lf 10939269148) (lf 120958627971128) (lf 1106053)) (node (lf 56628003282983) (lf 119853210615848) (lf 56628003282983) (lf 56628003282983)) (node (lf 1794139) (lf 134153237332010) (lf 1794139) (lf 1794139)) (node (lf 1711438235534573684) (lf 1098987168514752524) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 1006739467) (lf 13086916672) (lf 1044956073922723922) (lf 1006739467)) (node (lf 1515669) (lf 1117012562409111616) (lf 1515669) (lf 1515669)) (node (lf 7315726437) (lf 111057922941002) (lf 7315726437) (lf 7315726437)) (node (lf 3277077) (lf 972886381095862292) (lf 3277077) (lf 3277077))) (node (node (lf 14161436819) (lf 918813493921579024) (lf 14161436819) (lf 14161436819)) (node (lf 5704884293) (lf 891817738707189768) (lf 5704884293) (lf 5704884293)) (node (lf 13429788191944845590604) (lf 828737101985251336) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3547567) (lf 1098987168514752548) (lf 3547567) (lf 3547567))) (node (node (lf 1946378259) (lf 95661806960668) (lf 1946378259) (lf 1946378259)) (node (lf 13893198023) (lf 1044940126843371540) (lf 13893198023) (lf 13893198023)) (node (lf 13724918087124272316500) (lf 9002956938666584981512) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3539313) (lf 909835981346619434) (lf 3539313) (lf 3539313)))) (node (node (node (lf 4630585349) (lf 4496818216) (lf 909834884116725828) (lf 4630585349)) (node (lf 31338833174565) (lf 95663954755630) (lf 31338833174565) (lf 31338833174565)) (node (lf 9224371956933029675162) (lf 122610043519032) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105567) (lf 747678904554389524) (lf 2105567) (lf 2105567))) (node (node (lf 9887797112474035109892) (lf 10939760704) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 9076653869361651925142) (lf 8855401037858544992332) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7986815079) (lf 14496399455) (lf 7986815079) (lf 7986815079)) (node (lf 3440927) (lf 118757188796436) (lf 3440927) (lf 3440927))) (node (node (lf 5838675991) (lf 79173159485456) (lf 5838675991) (lf 5838675991)) (node (lf 1035945575865442498) (lf 1099000913752653832) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943823) (lf 8560036922513145774088) (lf 16040943823) (lf 16040943823)) (node (lf 3293515) (lf 1099005860212703268) (lf 3293515) (lf 3293515))) (node (node (lf 221207) (lf 117654187327516) (lf 221207) (lf 221207)) (node (lf 16107815056) (lf 115455096930340) (lf 16107815056) (lf 16107815056)) (node (lf 16712130743) (lf 909808493555515404) (lf 16712130743) (lf 16712130743)) (node (lf 3416479) (lf 972885283597484082) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2617434119) (lf 13087244328) (lf 7748542346939895201862) (lf 2617434119)) (node (lf 58827831894059) (lf 100062001266742) (lf 58827831894059) (lf 58827831894059)) (node (lf 1827023) (lf 120959433171012) (lf 1827023) (lf 1827023)) (node (lf 8658034753) (lf 7748380189865518874644) (lf 8658034753) (lf 8658034753))) (node (node (lf 13892968591) (lf 10939760724) (lf 13892968591) (lf 13892968591)) (node (lf 11511308765289750265880) (lf 8322285652) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1908841) (lf 1099005860212703327) (lf 1908841) (lf 1908841)) (node (lf 3260715) (lf 91266713174052) (lf 3260715) (lf 3260715))) (node (node (lf 31337759301653) (lf 783709902341521432) (lf 31337759301653) (lf 31337759301653)) (node (lf 58829979623499) (lf 108858027065356) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974511) (lf 7231952413996934955016) (lf 1974511) (lf 1974511)) (node (lf 3391835) (lf 9002839861568947552294) (lf 3391835) (lf 3391835))) (node (node (lf 1826971) (lf 100062001020968) (lf 1826971) (lf 1826971)) (node (lf 120410953375891) (lf 860285396503117862) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905775554777) (lf 127550328438796) (lf 136905775554777) (lf 136905775554777)) (node (lf 734170311808974864) (lf 1044956071775240242) (lf 734170311808974864) (lf 734170311808974864)))) (node (node (node (lf 1140924423) (lf 1080963977066709046) (lf 990907380299087946) (lf 1140924423)) (node (lf 1466419) (lf 1117004865827602496) (lf 1466419) (lf 1466419)) (node (lf 1925349) (lf 122610312069190) (lf 1925349) (lf 1925349)) (node (lf 3408135) (lf 7305739396888977145876) (lf 3408135) (lf 3408135))) (node (node (lf 1543675923) (lf 684626314640162832) (lf 1543675923) (lf 1543675923)) (node (lf 1564855) (lf 14765514847) (lf 1564855) (lf 1564855)) (node (lf 136355549880550) (lf 6124985639985762959368) (lf 136355549880550) (lf 136355549880550)) (node (lf 3473719) (lf 120958627545124) (lf 3473719) (lf 3473719))) (node (node (lf 101715631349909) (lf 83571205734424) (lf 101715631349909) (lf 101715631349909)) (node (lf 8634004080183119200394) (lf 134148203995148) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16443662547) (lf 7453376393276635529224) (lf 16443662547) (lf 16443662547)) (node (lf 3309923) (lf 120957420011558) (lf 3309923) (lf 3309923))) (node (node (lf 10805780625) (lf 131948912050216) (lf 10805780625) (lf 10805780625)) (node (lf 135804250415315) (lf 1044940128051331110) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302812360888) (lf 118759604289548) (lf 9445854497302812360888) (lf 9445854497302812360888)) (node (lf 107212584583192) (lf 990900782021263416) (lf 107212584583192) (lf 107212584583192))))) (node (node (node (node (lf 1597573) (lf 13086916636) (lf 1098979471933669432) (lf 1597573)) (node (lf 56628003266567) (lf 1117024657037197352) (lf 56628003266567) (lf 56628003266567)) (node (lf 121510733439179) (lf 118760075051058) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056879) (lf 120960372588556) (lf 1056879) (lf 1056879))) (node (node (lf 5033287691) (lf 119852807774272) (lf 9003056058540317540434) (lf 5033287691)) (node (lf 1499191) (lf 8322285632) (lf 1499191) (lf 1499191)) (node (lf 7852630117) (lf 118761349439570) (lf 7852630117) (lf 7852630117)) (node (lf 3408153) (lf 9002902902068126203924) (lf 3408153) (lf 3408153))) (node (node (lf 15944596496389) (lf 79171280175120) (lf 15944596496389) (lf 15944596496389)) (node (lf 125358017388738) (lf 1004418174752014344) (lf 125358017388738) (lf 125358017388738)) (node (lf 7584211047) (lf 945830694041714696) (lf 7584211047) (lf 7584211047)) (node (lf 3293509) (lf 111057922768932) (lf 3293509) (lf 3293509))) (node (node (lf 3959644171) (lf 112155286831132) (lf 3959644171) (lf 3959644171)) (node (lf 13893165199) (lf 105014500835364) (lf 13893165199) (lf 13893165199)) (node (lf 16712114405) (lf 1098997065461956616) (lf 16712114405) (lf 16712114405)) (node (lf 3342709) (lf 118760812396586) (lf 3342709) (lf 3342709)))) (node (node (node (lf 2483200005) (lf 5637472291) (lf 8560235113882099269700) (lf 2483200005)) (node (lf 57728185999399) (lf 100061195747382) (lf 57728185999399) (lf 57728185999399)) (node (lf 14832845004) (lf 1044940129259290680) (lf 14832845004) (lf 14832845004)) (node (lf 2056383) (lf 891794094777729044) (lf 2056383) (lf 2056383))) (node (node (lf 1140973575) (lf 963882476215304227) (lf 1140973575) (lf 1140973575)) (node (lf 35737953558569) (lf 112158508318796) (lf 35737953558569) (lf 35737953558569)) (node (lf 7986798631) (lf 127558114336872) (lf 7986798631) (lf 7986798631)) (node (lf 3227941) (lf 1098999265290518548) (lf 3227941) (lf 3227941))) (node (node (lf 10268893331) (lf 83567178907672) (lf 10268893331) (lf 10268893331)) (node (lf 8486466157489704943750) (lf 12818087948) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040714415) (lf 882780298319052808) (lf 16040714415) (lf 16040714415)) (node (lf 3457359) (lf 909818389160345638) (lf 3457359) (lf 3457359))) (node (node (lf 778263) (lf 819750793317302312) (lf 778263) (lf 778263)) (node (lf 63227757764691) (lf 14765514788) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577781943) (lf 1044916484389896204) (lf 16577781943) (lf 16577781943)) (node (lf 3539325) (lf 7748524321546269409330) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9597689991) (lf 107214061338670) (lf 972892981521170502) (lf 9597689991)) (node (lf 25841409253391) (lf 1116992771199860790) (lf 25841409253391) (lf 25841409253391)) (node (lf 1585337444088922144) (lf 107764958199876) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249018097) (lf 9002758786880050085908) (lf 17249018097) (lf 17249018097))) (node (node (lf 10035172900632860393480) (lf 119859854671962) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 136901614297241) (lf 1080983764853325914) (lf 136901614297241) (lf 136901614297241)) (node (lf 7047274537) (lf 74769206706184) (lf 7047274537) (lf 7047274537)) (node (lf 3440943) (lf 111055640805412) (lf 3440943) (lf 3440943))) (node (node (lf 84626873552489231146975240) (lf 819738700702728216) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 99740291179273090748661770) (lf 115461539381260) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2105585) (lf 972878683709046792) (lf 2105585) (lf 2105585)) (node (lf 3318163) (lf 8560172046994641551398) (lf 3318163) (lf 3318163))) (node (node (lf 1564815) (lf 4295442472) (lf 1564815) (lf 1564815)) (node (lf 1089990970752647314) (lf 882810541465698342) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905775325369) (lf 828753594659684364) (lf 136905775325369) (lf 136905775325369)) (node (lf 819744752043212816) (lf 1098976173398786098) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 22541666230281) (lf 107214598537270) (lf 1044953874362597450) (lf 22541666230281)) (node (lf 11289668611578869858322) (lf 1117005965339246656) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1925351) (lf 122608834936902) (lf 1925351) (lf 1925351)) (node (lf 3195149) (lf 990893083023835156) (lf 3195149) (lf 3195149))) (node (node (lf 3422740499) (lf 1080943082922541072) (lf 3422740499) (lf 3422740499)) (node (lf 11806492703664705568800) (lf 860268901815189512) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315742763) (lf 7231790284410349322248) (lf 7315742763) (lf 7315742763)) (node (lf 3277113) (lf 891820483057057828) (lf 3277113) (lf 3277113))) (node (node (lf 119309428007061) (lf 83569326850072) (lf 119309428007061) (lf 119309428007061)) (node (lf 59928551710789) (lf 1004393986301149204) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846315731) (lf 8560181037701221892104) (lf 16846315731) (lf 16846315731)) (node (lf 3342697) (lf 909824986230177834) (lf 3342697) (lf 3342697))) (node (node (lf 319523) (lf 963882476215304232) (lf 319523) (lf 319523)) (node (lf 135804116164807) (lf 1098983323579875366) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854496202495295672) (lf 1098979471933243404) (lf 9445854496202495295672) (lf 9445854496202495295672)) (node (lf 89620398735384) (lf 972888582535069752) (lf 89620398735384) (lf 89620398735384))))) (node (node (node (node (lf 1597575) (lf 10939760668) (lf 990900782826569796) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 918829986595995694) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510733373595) (lf 105015306715186) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007711) (lf 127557845188620) (lf 1007711) (lf 1007711))) (node (node (lf 111061010333835) (lf 13087014976) (lf 134155184308340) (lf 111061010333835)) (node (lf 93696104730989123407855638) (lf 927853679062138956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852564517) (lf 1044950569250971730) (lf 7852564517) (lf 7852564517)) (node (lf 3375389) (lf 8560199058696801173524) (lf 3375389) (lf 3375389))) (node (node (lf 10182981046450943836164) (lf 7896125277042280857616) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1026932878448541828) (lf 120955406639112) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449960495) (lf 74774038741000) (lf 7449960495) (lf 7449960495)) (node (lf 3375433) (lf 14765719588) (lf 3375433) (lf 3375433))) (node (node (lf 119857170497674) (lf 6442975260) (lf 119857170497674) (lf 119857170497674)) (node (lf 16174932173) (lf 105015708942372) (lf 16174932173) (lf 16174932173)) (node (lf 8121147495) (lf 1044909887589253128) (lf 8121147495) (lf 8121147495)) (node (lf 3449251) (lf 1098989367538040874) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221568645) (lf 119859854393384) (lf 118760410021956) (lf 13221568645)) (node (lf 57727112224777) (lf 100061195796534) (lf 57727112224777) (lf 57727112224777)) (node (lf 1810636) (lf 1004411581708681284) (lf 1810636) (lf 1810636)) (node (lf 9445859000902036996286) (lf 120956211462164) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3154239495) (lf 113262784577614) (lf 3154239495) (lf 3154239495)) (node (lf 66524279136297) (lf 981897974907617358) (lf 66524279136297) (lf 66524279136297)) (node (lf 15638257863) (lf 14764834911) (lf 15638257863) (lf 15638257863)) (node (lf 3162407) (lf 91262283989028) (lf 3162407) (lf 3162407))) (node (node (lf 12282159251) (lf 83567179005976) (lf 12282159251) (lf 12282159251)) (node (lf 7046995977) (lf 12818137100) (lf 7046995977) (lf 7046995977)) (node (lf 70926084186217) (lf 120955406204936) (lf 70926084186217) (lf 70926084186217)) (node (lf 3293523) (lf 9002812839971183280166) (lf 3293523) (lf 3293523))) (node (node (lf 1319067) (lf 927837185984806952) (lf 1319067) (lf 1319067)) (node (lf 50033618214931) (lf 127550328922148) (lf 50033618214931) (lf 50033618214931)) (node (lf 70926621122665) (lf 2818867212) (lf 70926621122665) (lf 70926621122665)) (node (lf 3441023) (lf 972888582132416562) (lf 3441023) (lf 3441023)))) (node (node (node (lf 11208351879) (lf 107214061666350) (lf 118760544239686) (lf 11208351879)) (node (lf 11745419407) (lf 131948912050234) (lf 11745419407) (lf 11745419407)) (node (lf 942181) (lf 1099000917779185732) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 81371108556820) (lf 3219847) (lf 3219847))) (node (node (lf 1224996691971768328) (lf 136352529055840) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 67623924949035) (lf 136347764326496) (lf 67623924949035) (lf 67623924949035)) (node (lf 7584161833) (lf 891787497707765768) (lf 7584161833) (lf 7584161833)) (node (lf 3162419) (lf 120958224842788) (lf 3162419) (lf 3162419))) (node (node (lf 10330428900450345598984) (lf 819738703387082776) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 129206509478091) (lf 14765514764) (lf 129206509478091) (lf 129206509478091)) (node (lf 7852679219) (lf 9002839845076273135624) (lf 7852679219) (lf 7852679219)) (node (lf 3473761) (lf 7748542329347709157414) (lf 3473761) (lf 3473761))) (node (node (lf 4362346525) (lf 119852807700520) (lf 4362346525) (lf 4362346525)) (node (lf 64327135158293) (lf 1004411579695415334) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641238745) (lf 1098969576328445964) (lf 136905641238745) (lf 136905641238745)) (node (lf 107212047908880) (lf 972885284000137272) (lf 107212047908880) (lf 107212047908880)))) (node (node (node (lf 79790579942186610048679940) (lf 13087014970) (lf 120959835930698) (lf 79790579942186610048679940)) (node (lf 12282388627) (lf 131948912214080) (lf 12282388627) (lf 12282388627)) (node (lf 1990891) (lf 945866978798223434) (lf 1990891) (lf 1990891)) (node (lf 3326221) (lf 7305793440084505690132) (lf 3326221) (lf 3326221))) (node (node (lf 10134659219) (lf 79170474672144) (lf 10134659219) (lf 10134659219)) (node (lf 581699) (lf 860278797419986952) (lf 581699) (lf 581699)) (node (lf 137454927306954) (lf 972858892499451912) (lf 137454927306954) (lf 137454927306954)) (node (lf 3522875) (lf 120959432949796) (lf 3522875) (lf 3522875))) (node (node (lf 119309428007049) (lf 95660598951964) (lf 119309428007049) (lf 119309428007049)) (node (lf 13758980293) (lf 1004411578487455764) (lf 13758980293) (lf 13758980293)) (node (lf 2007157) (lf 972888579313844232) (lf 2007157) (lf 2007157)) (node (lf 3309933) (lf 118759604289578) (lf 3309933) (lf 3309933))) (node (node (lf 1466531) (lf 113255335444520) (lf 1466531) (lf 1466531)) (node (lf 9076798001593970114710) (lf 105015708942378) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 120959432949772) (lf 8255135803) (lf 8255135803)) (node (lf 963877532842246168) (lf 972892980581646392) (lf 963877532842246168) (lf 963877532842246168)))))))
set_option maxRecDepth 524288 in
private def p27833 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x131431f427b83f609ea8aec30b020a0f528adce3f07ba3c6a8acc30b07a919ce3ab8672a2af07bc0c45155906a1fec1618888a2a70c1c25f8332a2a307f42608226a1c3151c36ad0e10da9453e05c825c8cdb12dc2b1829b08d608843368770a29b07e40488252a0bb417481e833d2039417619f833b20b9452e7098dff06ee389a8a4c6330c5217d28a3c6450c1d451609e83faa1af0c0427c90d72279450e1bc9044a28300d489d513f837e07240c1513d83f20264129513b89320c4a38bc7570e2d44e607a803707be43cc874811c8d231d5c34851378aa6153431f51358592163a349c7010d2544ce6c58d9d07b6359a898cd8b07be3672302c47708f21812897c46f08e2181285cc4cb217144b628d82ed0172096a895c64905ed115e221865108ad44a624d84f703f2024488b8251224f436c3595125860e113c2268336a247026412846df8f4e1b7a0e0c1c1047608d476241c19e8208c4773418b8316127c24d904c83173c0c24b8f04830f061c0e0818aa243043c1ec429f85d60a7a857c2e7215d08a60fe806704c208a288fc7bb0da944763ad86a18f5e1a8288dc13d031144662a390e10e6544260fe8228a17307f485c50ff8362036a877c19508293ffe28d85468ec3146c106825c8e7b110c0f690af08ae1ca638586cb8ec61d82338c5ff03320b8218dc041063519a61f080f3023d197616182bd1475081e24a82068bef1ad4104c7a90ce1008e0119007094a3f7c2519009221237ba011c0231aae3bb411f8669091a17dc80490b70d66197439482091fee37bc80284f50602024c1bd8359081e44522fbc0230cca355a2f9c5f70c5617ca334c02d1dd9082610480231aae11cc23786691fbe0dfc1b7838f067a3fb235fc77b0d6d19a6011833f1aad199619f8fde863308fc85b42098046355c6f780291efe07e4010801921de402c246847308da3bb4804823f09ee42dc359865d0ece40141048fff0606157423584b106310826239847121fd0816239846d0665008e10290ef099e008c2544205a1de402c246847508e611bc35f8eed03ea19a47ef803f2012009488c8e75006e446c1048f470966081435986b90cba19943b390050e7a0c0427a846a841343bc80586bf08ea11cc77686691fbe446473a8037201207d4246846f08da08a47bf825509ee082435986b90cba199436582510132401439ecff707061cf288dc55d0abe3ffc0878fa88e7b1cf41b851199efe3bb40fa90ef20161afc23a84730cd23f7c01f802502063ea42af80ed091a402488c86b30cba1b7c13d8297020a3ffc3b3830308da13dc23584b304563d1a88ccdef222f07d40198208a22b0e1421e510f89ea142a334c6690d7e11cc23683391fda0ccc1c78def06f23fda334ceed00760bf40fa90ef2016443c01e8e7521ee1c5c33486bb21e5443e776803b0d7e43bc805848d08ea11cc012910f22271c5c33486bb222300ec880510f85fa43dc1898e7507b604147ff510d89ee142a35fc6bf1dda00cc6f747138e261dee3cc877a8d7f1afc02d8f47040b07dc2468eed0466081235fceed0036011402e8fed20121acc32e87670d7e016c7a381f709620bfc877900b091a11d4238823304420a5c7bf84f708d6157c1418fa8a1df3bb42538fdf00760bf4804848d08e611b419c833f1fda355c02e833307120e3c7fb837709ea43bc7bf84f501320d5c85b872909be19743bc850aa2170df46f750ef8d66197439484a71fbe0bf4251900708e611b48778ff706ee0ce419f8fed1aae0174199838906ae024c6f750ef894e3f7c251900708e611b419c833f1fda355c1c7805d06651cf639e83df200a105c7ff473d8e7a43bc80251099dda00cc80581f5091a08241be82fd091a11cc23886b30d76197433487290e2e0c4c87b83db1cea40147ff810507ae103c20b8ff7012613d41ac51078b72051c157510581d2021a881d0b709be142a880c1f5041143fe20b83d6a1fb1ca43d3871086333fb41c783328047008c008831921f70e1480250f980320044043416382da058c0ec50f7893a00e41f08312a1eb0f7c07a811ea1e7127c10450f183c206f422a86ab0f761d62877c40f082e3ffc181855d01ea0f22876c0dd21d71eb43d78682a1d31ae4347c7830d1d439e39487a70ce917362e685d90c7d023609785a102be172434d87630f45022e046800f01151446273850d8ba6179431f445d8a22117428640ff820203fc0ec50e58dbe1e9c3c850e3889e14dc1ce46c582760b4c0c0466d8cda1b1238ec7570e3943863dd8784a1bf1e9c394431f860a0c7a38dc65d0e35432e18290caa1bb13dc27a8ed6a1b71e9c36550d9860a0c623b9c13d03b11b8e332873c8cbf197c3b946e18cca1b8a360c6c10f521b8286bc35721ab1cbc36850d38a1e434639487a70ef1433e287850b219b19142a350cb894e0c7a864c55509d51cbe334872ea18f0c1418e50c58f4e1afa366c7990d99430e06f90c18ebe1a1e3c58686a17f05040a280248287050c09f8024a17b04e409b8024a17702e406e50b980ce08aa0dcc1b9036217f417186110df21eec3d542f985ce0be27fed0b91ffa0df47ed50b986f60de47f24d7386720cfc6b950b783ea081285ac05f00c60762859d0b3216a00a40168da4a16b42cc676803319a942ce0158031006e335a858d09d06fa3872857c1ed05ed) (q (ReplayFast.packedGroup 6 0x1d6c37c86a10f260b8c17081a5034e184430787bf012213dc2af80f3014e142c3bc90db0dbe1ac4128827b0b4a148c3b551dd82760aba8edc0bb071a0cf42a351d98f1e15128ebc61123ab1aa43db51d382760ac28e8c4c1239f016c88451cd898244228e5c17f0115472632482f8a38f14641c551c580f603728e1c4cb0669470638087b4a37f126c8ded18723771afc287436186c2027a2a4c1190349150e2a486170a8546e60ef91b78ca60be28dac6890e1546ce32a82f8a363137c328919b1ffd46be34380dca35b1e242a351ab8326069a8d4c1a7223a11623c7c70d0f1d1a5e35086968d371a6c38551a786460d1a8d2c059010d468e0ca85fb23430ed4209519f89be467628c8546a33711648ccc6cb0f19465e3998680a32b03a4045519389be3ffa8c8c52504b9463e2609162a31b037486b8546a2cf069c06f86870d49453e3718714a28717ec209514188b244ee30891398f261d6a895d18921820372891c76b0eb1016602b805903b143fe33386aaa1e706d406e50f1a1fe069a861d0c3231143be0de876ea1af1a2c3c740838032020a3abc5fb0ead42ee05d80dc9297191c22c47c38f1215123e0c6ff0ec91efe30784970c211b4e0fc86d28f7b110c878466d83ee19b23ddc1fd22cd115632684548e7b0b9c39e47b986f6450a3d7c37d22811eb604c90d68f530bb48a747a7927a252a3cfc2e722551e660fa91388f170bf489d476389f2448a3abc44521dd1d5601b90f2840f07d41034669807219a213bc1fb04ed08060fa820084b70bb412d425383f2094a128c1f904a10d6e180835a8e1f07a485d42a185d60a82110c1f7044108760fb821c843f07dc10f421b83ee086a12ec2ed04b90d5e1808356853b0bac14e420383ea080a13ec1fb04f909e60fd827885ef0b9c17b42f585ce0bd2179c2e705e50c4e17e8312878f0c0c1e3432b85fe0caa1e1c30307850f2e18183ca878b0c0c1e24415888a10521c5c44907151c36387870c8dff1c3c37f46dd8e1e1b72364c70f0d911a76387869c8d171c3c34541bd8ec606f2353c7630d4d1ce63b187388e031d8c3aa46898ec61a2234dc7630d350036380800c8d7b1c0435e467f8e0219fa373c7010dcd199e3ab86668cfb1d5c33e473f8eae1cfa3c4c78b0f111cde3c587368e4b1e2c39246d98f161b623a3c79f0e8d1c8e3cf87228f271ebc3d6474f8f5e1d3a3a1c7af0e851bee3d786fa8ed71eec3b5466b8f7619aa3a6c7bb0e991d163dd87448e671eec39946f98f761be2374c7bb0dd11e0e3c187928def1e0c37b472b8f321caa33cc7990cf11bce3d486f28d631e9c358465b8f4e196a39dc7a70e75189e3e186268ee31ef4313476f8f82189a3b6c7bf0c4d1dae3dc862688d71db423547698ed611aa3b3c76908d51ac63b3846a8d5f1dc423546ab8ede11aa0dec6b1037919be35781bc8cd71aac0de40558cde0152006c66b0019199e333800c8cc7198c00646618cc2003232dc65b00190b8617482e085c70ba41714413888a104a1f4c44707d10f9e22383e687d7111c1f5438d88920e321aac30106a90d66180835886a70c041a943c986060f22228c44308a1114e22184529d0707b4741431d860a0c728b1c1fd22c545162269144a2d70c2c8b5518b894a3c0a8c4c1eb08ad42be32a90aea27b13e489e51218af6448287bc2fd21ed461e24d91168ce30ba4338431b860a0c6a8c2c4a5218d458602090d884c70bc4131439d889e0e72215c44b08550c5e182831686e70c241b9436d86120db21b5c30906d50ab617782ac85630bbc15842b385de0aca1e8c30b07a108ae0fe822a844f07f4113422d83fa08b21ecc30b07b10f4e18583d2844b07f41124335860e0cd21ffc44d07fd0ff622683fc87f711341fd42ab85de0aaa157c2ef055d0a0e0ff828286670c1c199432f860e0cba198c30706610dbe184836e86e30c241b843d786160f5a1fcc44d07f110ce2258432885f112c217442d889610b2218c44b0861032e18380ca9d470b5c75149d386164582244c48913a5441e1779106a307056c819c75d0d331e7c34c4f6b9dce0f8477a4229899608a2356c6ad0379393e7278f6a8d8f1e7c363474b8de21d8c3a546ed8f3e1bb27b2ce4d1ec93d563488794866f132426085ee8197019c2658336818f032c06380249ea711ec00f91089d470bbc2d7813b055d3a0e221865508a9394672883df07b63a0a728cea307c240ca1eac30b07a9393e7aa83e11ca139367268e4f07c23d4a726c3df07b639328c0c1df22ff064c0d2503587be40d28bec3e107be40da8bdd09303c21d940d286a98e1e1aa28bcc1ed22d945de0f78180a2b7456c77f44598886116218ec03f063945d62268402a2e714a4293848aa2e30bbc09d82aaa2df1d743cec79f0f39424e22181e108a924f6849916f127e0aec49e516f858e0b044e3509385920afc1628952950f29fc54383b51519411e01e808292bb3adc82383dd21250f562bd83d4929725744a54f659cae3d941ee8f5887ab043c1ea516d8886195422a872905f1274e23d801f045525b60df81c903011b4e27b809108d609443b887010da525764ae82c30572274a4aec9f1057a29120e3c1c703aa06024a5c95d12960adc4b6516b820a0f5a8b4c017003e020a8b3d15f22c545962268406a2c7016c1155161889611341e8515f8992) (ReplayFast.packedGroup 6 0x1acc35d86b721be19f43bd8359015e143c0ca81df23922f8e91281a497bb16ec2064bcf8d7619f40574bcd81d2021257fcbcf179a2fdc1f083df17d62f9c5eb8be325762fbc5ee8471070a4364918801315fe4a448ac4bdd979e2f345fb83e117ae0c5c5e78bcd17ee0f845eb838517d52f365f58bcd17ce2f3c23684a3094e2fbc5eb83dd17c60cfc57f833917ba4ade1f6928380ba0cd25e6cbe725061acc86f8bcf257a2f5c1ee8be30ade4b045f7833917ba0fb41e8840f082e2f845e6830f0133026427c8358a553129c95e5285812602ba5e9c3ed08092f3e95b8b97006e0b0417792830d661aec35c86df0d221e0c08f811d250a2f3c5fb829117a60ae41638a510b2e4b125e7c2c103be4aa42c8858f0c920b1c17b8bd30e0e0a143768bcf229609ea962d2c515fe4a145cb803717d64a0c35d8717063a2f5c18992c786ea10fa962cb97006e4adc9629283972e00dc9419100a58b1aec348811d02aa0a445e952af85fe12c435850eb882e10d2160cbeb05822f5c5bac385087d0b0659d8b9705822fbc24a8b75006e440435b877b0d761c5c33e86b321b64adc0fa82fd179a02443338bf5254a44a43d7837d229a02fc1f0850f2532142c05585fd03460cfc06e90eb228d2dd65ba828f255d4b0e35c87830b154abe1498b9705822fbc5e9823d0c6218f45fb85ef0b8227c2160cb9725060b049578bf6a583128c1ee8be717c6177c95fc56f0b314af61c28316a55f2f9c94ec4a30bbe166423c84ec85832fac9548b97253a00dc88086b90f061aec38b8691255e43dc5eb92bb05814aa62af92a9179d4aee1c292ba85834a7495b82ef058228fa95bc0f501e62f8c9598bce8583163c5cb8037023a4adc1608bd2a55f2e5c94e803722021ae43c186bb0d220dd49578285179e03cc2af92b725770f845eb92b9894a0c5a95bcb97006e0bbc2c7811d0b764ad60a582daa55f15fc5cb929d02222f4c14a92b317c61e640aa8aff255e2cea959c2ef2563043c2bd8282a55f2fd41ba837d17ae4ab625292ab807e0c7a954c2ef0ab21574141810f17c54a7659d8b7517ea4a945cb829317ee127c1448bcf230e4a7435b877b0a162f348c386bb0cfa1acc86d803322524534048929905ba146c05581dd0f52069435386daa54f01048c252a589ee2f32951d29701554a761be8bd7094a4a72950c2f124e54a7e2af80f3253e09ec37286df0d221e4408e82c70b1d4a7e15d82b91ea944d62af80f3253e09ec37286df0d221e4489a811ca53f0af415f8f55823a3d542c7529d86ea0df418d8bd6a53748640575299812202ba94bc6790d6d4a1e94390b68e971d2c9305295823a43a4103529388c2138a948c3ed067a2f72947c037251b047487490b6a5170fb48ae528987da12fc19a52878b1e1e0c35c5285972e4a0e24d8bf4a503129c18e527f8abe163a3cbc58f0f2e49f635e9100a4f7034c91052798e960faa93bc4a5063949d617880e924e71554136527185de0bc4937c05b044949b628d8544a3df0ba42fe876a8af347bc85b45758af215d2909c5fd0c2144e6346811c8e93030490947378c8e078489c438b83d602ec1c584588c2f02ec3a487450e6e1d641c6861724c517de2fb90b6a4d7191c89c51b5a36a0bda934c1930bfa0b82933c5b70565499632a9262a44707ac911526383d61162930c5a7026a0a8292fc6bd0d5d050e0a1802504fe0aba92ec7890d4946760f081952351452e160812d0b460a828a0c4dd233941fe0a383fea05717ec8a047b9a2961ee4815837d20fd0426086810903b1496e83c8e2106f240fa92cc4df068d495e01f8088a16342c481d51f18c9a079c8f8525580f248721b0c0c906c1494e17191b38df61c123e1c1ed236513c6283864503c2252c3e1914089df13bc23684f0a42f07ac90b50f183ba1a2435390f0a49f029c927525183ba194490b524f83ba252c926d0c101b5492e0f591eda3da0372924c0470441491e03c815ea48b07844a552438bf6184291dd23b03490e2e1c592418e6e1d7a91fc1e7227147de0a383fca273116489c860ea283191c8a04735a3ee1cd291ed19701b948ee35386fca3af064c2fe91d7034d1f0e3af861d0f8548e68ea860e8ecf197c3b3520f871a0e2c258920f06b1433e33a867d0d621dfc28b90cf095e1daa91bc253008e48d633386d080b300f402c8024a46744e422c5231807e4362917c6990e0e0bda90dc1e10232486c849522d8f12150a915c74f0eb548a603b80dca44f0be40d392258d4e1c2a911c0bb01b5488629d826c82570ffc1fc813d081904a6095812904f61b84331521f8a361d8436a8544a43b04b40af518d89be01ec8c6521ba066058290cc67f0f01485e9019188a42b16c431f52138a4a0e2a2bac5750c7d484632f86b4a41f1cbc355520d806a02ba905c65b24131acc88052078e460d1a902c1dd0b4a252a901c75f0f121a1c3ac911f0172146c7ff87a904720372900c1930bfa0b8a8ffc4a7218d1dce2268772a3fb192417c861123f71e4c38251f98e4a1d7a3b6c76d23ef1d1c1f551f580f203728cdd19b0a8947ce0f5807923e31164819815e8d0b1a6434251ef8d7a1c628f6d0c108b147ae88f8680a3d307440c051e785ee1a6c0af51e582860ac28f1c0c1071947860ef916ca3bf0c8c2d3813507d516962fe819305d2191c0f084430eb2))) (q (q (ReplayFast.packedGroup 6 0x13562ae80f509aa27d411f90b70d661aec35c873b0d221e0c1e383c9023a163c1f2840f029616ec21e84091c3927d64fa8dbe9b830a8c1154dbf8aba03d43a08dc7078d27d607a8693023a05541428dc28dcf12cc92444d58aba03d418189f5047208fc6de8dc11ba208ac0fd829704f636fc36f86e709ee1e4435784d50b1d27d62ae80f513ea0474346868f0e761ae41e382071b8f0f9419a8bdd867a371a4fac0f513ea372c6f292f125d2103c21e8e1c93eb052c2ae80f525ea1cec3c88bdd0b1d003607a848d08da009c007800d1ba633ac11f89f51bce15a485b86b30e760f1c1f28335067a383a4fac0f51ba608fc57f82851bed003607a848d004e0c0c0068f311b4608fc79881f513ea368a97ac3c701470f94202400d88da009c007800d1a42461c359873b1b3a028c6a68f19a5d20f16207843c814703d469091871b3a1acc39d81f506060a146af823d014610f420783c507ca0c9419a8d7a9e1f024c1bd865b00de02aa006c48d08da009c00792f5001a0dec78c8ae3067a3c3a039c14b0809003607a830311660cf47878333071e0e2478c809309ea0d5c3988693001a01cc08e52f581ea009c979c30303ea08fc4fac9f5216d4bb61bd835697ef0cf47dd49f58d761a4408e80730147028c4fa4be7891a2fdc97690ad1e5e428c7168da1230e2f9c07a8027230e1aec348811d0296055480a840507ca0f1c2b482851fa94bb607a848d004e15749768f211b264bc41e4840f087a426a976c48d25d94bc63a086930d7a047403e90b6a1a707d42ae80f50606196c006868d0f221d0408e858f078e052c86952eda58210fc79352eb8d260472960c55d01ea07d43cc875502961acc35c873b0f060f1c2c790d387ca41fe2dd840897ef3ae475d8e411b6e15748c386b90f06163c5fb85bb07ca100c7564bf78aba461c359873b0786103c21a8eb2967f2f9c3aa4b318b7241fa571c46f08da0e3c199801906dd294e04984f506f6434c1ab4a37806600b466e4a1b894200ec85b46698cd22d224c9c49f0abe42dc360c27b0dbe1aca10ec9930d6642dc22f845b04f61b0410e4993a18a1b7c9604669966e02345a08b31167e03cc57184a100760bf416081f705e24bb44c98b4305222db42af8669046612cc5fb90b70d661aec35c86df0d621a443c1827d023e164412781db25d628824c9c2c103ee0b9417782f1053208bc51b8a1b147e42dc16e8257049a1aec333899314a6013c0ef92efa39219ac38152ed81e6128401d83dd07c22d5c5af8b5b16da15bc976829116854bb61608299045e42dc35990c50dbe437c13d827708ce118c10e8221049a01140298b4d07da0cc41e88389081e105c1ad8b52a44f077c91352eb84f609f414c82dd034e48943cf4669894200ec16081f70eaa157c07986b30d761ae436f86910f0609ec13e8669023a16442c7829905360b740ed8643034e17243ce86a2a5d303f42b483c8a5cf4a443b752e585320b3a96fc70d0f49025632782f6809707dc04a804b00194b0610e846304f502360468b368e270e3c1d5408d811a128424f828b18b50d3e23c847109d9025e18987130a1502361448b31011a2d241a782c1007608bc85b86bb0d721e0c34892b305de2d945ab80f507ba04740a58b5b012e2db42ae893d0b1d025e0a582ef0bbe1e9a046cb4905120d3c59882c100764acc0fb8ae316ae2d0c1438b6d0eaa15741ef80f506060b040fb82e50d661aec35c873b0d221e0c1e383c921ea04742c785910b4204bc2fd819503b6190c2e4808d0f46011c38081bd0cb6025c20a4c3b808e055403f4b9784d613aa1a7c28916622d2401d82fd058212cc11992b3040e1acc35d8717172e0f8487b833f06721cec16081f716ae2bcc5a680f50aba017435883c707920f941a78331071e2d4a5cbc03b058208cc10386bb0d224acc1778b5716da03d41ee8571067e04741418af30296004c00d8bcc96770bc41364b0984061afe35f850a85830b0458482ef05e24b72587c00f08da431a584c2c1161e2c2459d82c1172e30ea587cb0f16770b0493892c116763322870c09306ad2cee96092e325be2d9424d8b23005a2cec1ba8c0d230e024435986bb0d6e436c33e877b04a202ac285850f0a36191487087a8a5c713dc60652e18efe19f496552df85824b045de8b97174e49c419e8afa98770cf461d52dd844e11b411292db801e431a587cb0f058131c62b7915897c313d46384b3b85822cec5f052d98bbe139a96bc091180131c629d850a98a7314c24a84931741314e62984a117792f865f08c7105814b5632f84e2a5a703f432d52d1a5663262967c2ef02060a0a966c03d02ea0212528c2b714a14b262e08203242348442714b0f867e2c3a638cb972592314c638927106762c8a965c09101554b269648b0f161349c45844b0f972e0ce49388b0ea5932e5c19e833f18752f8616082ef05e22f842368226a58b13dc35852c196760b0295dc00f063d4a9617787a6a52b11dc1b74be197c20b02948c449018206f25fbc0f325292fd61c48bef81a614ec1d54beb893e3332051c6b30d76196c34880a3023d2f9e39f86ba97c30bbc178831f001e08925ebc6670d752e5e17782f10996019c1164b3b85de0bc48a84aff806e055494a42c197d62bfc1608b97087e0dd41c2838117ae2fd459d8be1094200ec95291870126) (ReplayFast.packedGroup 6 0x1048634fa5889a113c3724f1986f20c4a787c1771dc717bc8ba4eb5a2260c4a74ec44d0896113c1b6836b004211fc1ec4e95a5d61c6272fc67d0d76461a71cc6bd230d37de1c18df69c6f0dfc6fb4e29889a10126fbc44b089e0db41b5801108de0c7a377c44d08961bba6dfc44d0896113c197833108ee00641b94579807615e41894cbb997636e622584389b5f112c21a4dad83c2341666a845899f7113c1d34cf3979a0bda678c651231233568cc854697eb194c17a4be78caa1cf25e6d1ad0e112f0606983ae96a347ec3074b3f80b600f40b98bcc8f2b1134225872c8e7f15bc4e9472d820a0f4a203c5e3080d1bbe18591208dd72d440658b3c8dcb017419846d187d60cf42e4456789ea025e24c809684fb159c2fe827c8ce3019c8e141338886162422a916f0b8902fe32b85f480ab1ac404881f921b6453412883030e76196c1e483c7026602fc10b83290ce21bec02a45658aca15a417046c3807e1b0c33183851b391b0e361803f004e1b4468f849f07be157407a86110d661aec35c873b0d221e0c1e3811d0b1e0f940a585bb08123652368c6c307be198c01f84970da24b041c28d908da3198c01f83851a351b0e3318385008200fc680468d8e7e1b92331c04b062d18460fa8754809700fc02080270022003c1d984a7062a1294006804b08ba10fc898445d801e0044013804b08ba0f7c21f8e2888bb003c008802700960f7c22e843f1e5511760078011004e012c22e83df087e42aa22ec00f0022009c02583df08ba1234308823f004e42dc35b877b0d7619f435990df0cc60f0627a837b03720f0426a4663887e4202308c33d07be2b8c21f90668b7b0e240dc445d88da42b47978e2d08ba368226ac09306f602aa22ed1870d6607d407a8027060611747b980470cb602447d2445d801e442412a91291f49012e025843f1d650f1620683cb0cae18fa025c46d0606012c6828ced1a0e33540fa855d19fe34048c386b30d721adc35a90df0f061dec32f85bd078a14ec1d383890372135467d43c588de12341e2837b19f60dc41b7841f08b916f61198cef221209548948cf089ab12345718cf909621ac428084db0b15117657c8af7091a2b8c1c98cf90962138c2dd85c1081a33d421ec17d02d607621e2c45d0a161624949404b891a11b402583c508de10f421f8e9c887b0dbc19e838f087e3a421e5c40d0b5a10121e2c3cb1d7a390c1e284f91cbd0f1618c86b321be3ad40fa855d01260c0c35884b11d2a0ccc1c483c506b50f2e1e5843f1c7d0f2e1bd84f5012608fc85b86b30d761adc86f867d0ef606e405583c197ea142a025c46d1b7236946dd843d0d6636d4025833d1b59012e199833507ca012c1c78dae80970e2439d90df0aba13d421a840f06b600241e5400d88de123423680270022003c1818be7001a012c1e08db91b4a36ec0fa855d087a1acc39d84d51b5e13d435884b11b5a0cd41f283c3081e10d46da44d586e2103c1e1833d07ca0cd46d6443d847e123485b43c1891a11b41e08ebd1c8610f419e8e94887b0cd41f2823f0aba42dc359873b0786103c21a8eb4878311bc246846d078239142ae833d1c6e0ccc19a8ae307120f9471c81b90e5a1b8c1e1840f086a38fa1e0c43d07823a841b7838f067a3a5a1e0c23f216e1adc3bd86bb0cfa1acc86f81f50606024c27a837b1e1e16f41e08358887b08fc85b86b70ef61acc0fa83030aba10f42de833d09a916f627a837b0d62140e268850a89ab157411f90b70d661cec746833507ca0f0c20784351d3910f62ae823f216e1ae43c186b30e760dc420783c307ca0cd419e8e8f080616ec2c741b9812613d4976404b891a34146768d0719aa15748c386b30d721cec3c1858f0b82340467a82851e3233ca006c46f091a11b40138011001e003402581b9087e346a0dcc55d01ea06e419283c9081e10f4672432583ea2cfa0dcc55d03721d0439d86bd0f22081c270858e837306e42ae80f5078e0f241f2840f066a0dc46bc8d850126365419290d28373157407a92c1230e1acc39d83c9081e10f46c8404b8aba03d4237848d08da0c0c26a8dbf009607d411f90b70d661aec35c873b0d2219f43c183c7079204742c783e5081e052c2dd840906e210f484e8f0f20e9012e2ae80f5091a11b4025873f067a4ba2051c4f506ad012e3ca855d0b1e16ec025868d0e7637da025c7950aba163c2de85c10b76012c2c8860701ea0c0c87a811d0342052c0a681b90dc6028c21f8ede81471b940fd827b014609f20dcc3c725d20f9419084091b8d028e27082eb0c861b0c05184b3008e087c2358663017a140c3de8aa681471b4415086eb0dde1bec36c82e309ee024423582510cc612b405f825c8097157407a8303178a2f0477192f304f609f405187950b22163c32185fd0b7616f46fb87410d2643d408e81a30342053430887b10f6a1bb40de81b90096170415040a38aba03d4348873f023a0f1c791814b01454bce2ae86e50dbe1cfc3c8858f0b7637da978c4f722994ba61e383c907ca103c19a84371e1136fe236848d1b7e157407a92e90f221e5439d8691078e04741f28155066a0cf41428ee8a5d311b42468dbf0aba03d42c785bb0b8237dc3a08693023a052c142840d004537de2ae80f5078e0f9419a84031b8d374e19e8f0c9b8f0cf47834dbf81ea4bca4fac33d20bd)) (q (ReplayFast.packedGroup 6 0xc641d68ba507c22f2a1d6c3ad0632032c39f833918910eb618c83dd17490db619e8b0c8633032c18c847113a6129c1b68b7707590ee61c290d886330c74065844d08960c641d683d3002645ba1d6c111067a2c5c1ef8b2f21ea2c6a18cc11119520c6487a836d998e0f7c64e4319889a112c48f83d285471c7435d41d580420dca065c0cb089a113c55240cb899e2ed40ea8b11005a08fc226844f05460c645f283df07ba0ee41b680cb17b6129c96d833086db36e46374319880e1134225830b22421cfc1e989d3075a0ee400d84791326449414b8bdf045a1bac12a8c7722523012151c40708220754588802d047e125485b86b30d721b7c39d878315fe4a342698b7f0296053415183ad06322f941f3836d13261cfc1dc43e7889a280a1b6c74b07cd0c662b4827b078e49842d3927885470a8c244831907720db4397858e880f03d4079840717ca15ec1d644d397be0c1c0ea8b11047e00b424a90b70d721e0c2268aff251a2dfc0a5840b0b76178c1dc836d0b1d07560748fa517be016c0ea847908ee1134225844f099e0ebc1d4853b06ea021c63b80110026009c01e803f06e60f6459a8c3f18c62f941ee8566880f113422580ed01ea0f645f2436d889a112c2ae855f17ca44841d641d5a2262ea488981d509a630fa0eac1d5075a101c5bf823d092a1bbc5f283032226133c01d90b70d761c5c375836d07ba1ebc63b44d383aa0eb42038411099e31a222dc3df0b1d07568898bdf00b6075431d826f08b60abc115445ba2262f7c8b191cf17522f5424a825517be301437580370122440435990db0dbe09442338c14880f444c61343ad889a113c4fb4319889a101a0e3c4b1096612ac26781c70822134c2818b9517be116c5888319166a22e41d6445b82fe2df218cc4b10966135c1dc84ab172a2f7c0e38ae5095e12b422d8463089a1104225802b15560c6435986bb0d721b7c39d86910f0630542df8be518ce0f4a2dfc0f507be0f1c08e83c90b1e164409785bf0bf61db226bc4b109a6140c08884b321ea1042269c4b10966135c26983e107ba2fbc1dc44d3896212cc20881c709a60ee42f18ae898cf006c1154c15852e0a8c60a80f304f52ba625884b30822071c19f91fb1621134e26b803909a62aaa572c44d089e2ba40658ae489af12c42598411038e133c59a8aab0f2a22e401d8be507720f6c269c45b08c6134c26b9286984f2f7c02d8dc097df1cfc5f24bd1806e04724fbcc1501962f420e3c1c7096212cc20841c793ee2fbc08881c71c512f96226844f17ca032c6334bef896612c45eac4cf176927de7148bd50dde12c47d28c67252627dc6138bef01ea116c0a5811d0d1e1ae426b90b7155531a6317863b25023b8a613c4b109660f741ef850325020ee25f7c03715552f565ea8e2903aa18ec15784b1096612ac0e38fa522c62f7a5eac4b30962133c0888bb5864e1baa5cac44d089e0cba588c44d089e2c440658b0096ff11342278c2701962f52375c44d089e1baa555c44d089e2aaa45cc5e311712df602d9256966b0c9c59a4b3f86723132594c4f50d612a7e0f590c28acb07e424792c4864f32ec54f83270aca38dc5be4a9f86da0c9c65d8bbb1bee2e945da929306720cfc6df8b1086db0c9c65d836d172a36fc63b833d16524a4c658436d864e0db42278b8d070233ec3c0c26b0751159654f833916fd0db66348327006632ec24a844b089e159474e836d06d6006423b846f224a1e048c384f7089e1aec35b867d0ef64b2c5f7850a8f030df418d8033092a07d461f850318920bfc3c086b3216e2be411e8233167d1e0627b86b10ad21574609828d18bd15961ba8c6909ee00cc65d84950aca4a6433f867d0f021aec8814565864e31a41ba84f7006632ec24a844f06fe1594285853b18fa1aec33e8bc1259531f6019849509be42da2b2c4f7012200cc24a81f50ef21dfc3c090db0cfa1af49788251259642dc57c81930172077411e8233167e037417e86810672135c37c87951b7e319c2b286b098d30c9c60583811b5d2fee29d83ae9733437c0dc43279b720c9a59fcb0d18462cfc5ed421f8966011c11c821e96ef0e149184af9892a0c62557c03d22092aae25984b1154b2e640658ba8954705fc2054327864e2e3254fcfa5067e2be24fbc44d089e12cc2588b7701962dfa48fc013218d22e60bb9164916f05d48ca48b38176492a397c44d20fd140e226844f096612c45ed80cb187d1046226844f17d2032c63443b9889a113c5fd80cb18f90c9e19383b8877b03a41d743b999520eb6317863b1e1e38a21a8cbed019631ba193cb8d21a6321c628838706f200d465d84930e7e32740498301089a112c22783ad15462a9454f88b306260ef41df83510e22196c3588045064e470a1d6c379006a32ec249873f193a024c180844d1952330427a850308220ed41dc83bb155a22dc1d68aaf0a161de4949826b0cb62c844fb806d123d0eb627a8aed06021104227853b0ca211441d687590ebe034c3c490cf09a9140e27a84930602113422588b915560d641db90df0e5e1de428186aaa52711340ba8404a3f705fc8b250f5894e0c7487a8e28a22f125488b51c38956449463751118942444288ac44b222946b64f482b9139945be1c2831e8e57198439581b8a26345bc2e4511380ba449287ac1c70bc645d2869c4a72103) (ReplayFast.packedGroup 6 0x2ae627084df15714b169628239047e3afa962cedb04623ce294bc55d0b15470e2bd91c2a52700dc67b529183de442a441c4a1187521fe24c818a90c7220c43f886305762f9a87ad23b21e92f363298bcd23714a360c99226a21706040c3813d080543d688590f48b8f193c2e382f6a50f04241e94cd588ae136c66a527989b6151a752cea507b63a12938c195080d495e24a8c3a8a8b194c2a25199a332150a081c1030249495619d8e0aa49b19448cd523f8f1e46da91dd10b03ca077c49c52338bf6065420947c1a48a1f0490050bd8392074404f90bca3f706bc17051a983d646a28fcc58924d541ee711837b20f546a605391a88b8f4b7c2e351f78df649a28f3c0530441476e32184589d6b168487746238c463ad2893c64f224d47560f281db11e5035e06b8458a39319342d08b46a387043c1eb51839abe0cec7f3517582220a528b7ce07067a387a8b2c42b033d44c671e80331b65449e3218a96a24b00cc2e551219fda401c19c8fdea22b194c17b4b95972a0d1a889c10502490a76096829c97bf19343278a928187193c5ef4069818601a2885c1ed03c2079c49b510389860cba6c8d05b21360cf46c850f592d2076c4cf436f89f60dba831d0630676410a5f7d0bd17de0092368c2c70da1433e163815aa0ff0c8c83f8458a18712ec275507fa482478a78cc1df05ed2fbe09081808afb0b4c78c43cd879a15f22e2c1df0f3e4b7c2e246d1825e16840f2864f0f3e2fbc38387470f3a1b420adc11903ca1e7c383870b0d321a9c0ad491fa3de1c0a337c91f0cdd308e0fe81ff0559056e611815aa0d347bc2fe87ab0c1d417e93481932475417638586a72301156629985588b8b190c2c485c4a0670464229903302b1408e804910b1fbd406621c83869ffb0aec0584f5b861e3f8a78cc28123b91856785833b1e01172e24d90b6871b02ec1c645c78b9618542e34f0f9ade414c19f901887f30784479414187fa05041fc4e0d83ce04b47064f0d81820e3609a838c9def183c8ea81a49dc748cc909438d8646169c1c64eb58dda0a7a74ec7551ead38a627083488d2f1a5c0ab4e0da306114a6fbc147056537d609a83e88e6b0a0c14a438d8e6a0e326f6c3b507d105060a083d69b7f003c1994767886210ac0cd9158869b0d343b34bdba0ba2f6a6d7c33f067a3bda6bdc03b062535ce08581d899f73ff46fa8de906ee37b2658c6070ed531f66cf8d8306f6339a63bc3770f1531a60a382b098cf40fc19c905e98c700b40198ce898bf38ac674833d1c1931366cf9049067641a206bd0c101ad1ba637482a09893420c71583792091310e3658450987f077c3cf474f8e9e1c1261dc03318764b2a056c033015a30ee94b90b6984f365481f833b20bd05862f584ee82bb05840d4815c984706bc0d2491f8dda247a60ac3e108d527464f782bb13a1304e031822a929325244f782b913a130167738d0f067e3bc2601cf811a6a0cfc7bd4bf1a026357419f8fe497df07948f34be99e0637441bc8f1697cb019c8844bdf85ee4b7c2e44bdb9b2635cc6b24bd59af6368419c8d6c979701941fa8334976b19340f3845897533cb478683391e05020e0088082974b346477e833b1e0d2e568fc84588e4b1c943d04b7f867a0cfc8114b7d8b8242925a3d13108b12cfe2f1840c8163168c2e440ad816200040564b3d80ba454a59acb351df20dec6e24b3586fa0ddc6e44b2f80ba0cca58dc0f301951cbe016872e9613126c5844b17846a30ea099c6430265159e1bb85669623191c91f4b0d83c649523ddd2710f75140e0f5850288d712842354b01806642da57fc037216d2bf601a8f1895f30bb49484ae983d645b222ac44308a91d86176876095cb00b457c46e784721b9a51bc03b146d2aae0ef91c88f5f0bf43d7476383f21d8a18cc31917e12a967688e2f07c23b12551c09109ee0942501c41706e127de2dc91f6897b12ec25e863e93a708bc972491f8b460a7a423c4e109b6211a473c065066122e626183328fff01840ec47fd87c23aca3b6c2d5044d1d5619f833b1eb51d2e1608233045e30da397c2310bef17dc03f471d889e03140ec46eb8ffa1ffc245462f83be07a40f288e68b7f146405d870b0e121a2439c878923b603722acc52f0915140e05c924d231113e605d85190719135e2b8859889a70e04244c09d083e0dc2235c03b1d69104628c8cf0875b06541d6440783c206921d6c1e1034d032e2af827a80e701cc06591151951032e0398b3f01950db68bc8a1280e7101c20880cb075a2e9424a836d01da00dc39f8c4901ea1134039928c86db133c59a929306d9104620884a7099e420459a4411822243d21d6c407075a104408890f5075a0a446114411899e0c9c59a88b9168d0eb611e8241174a4a0457e4319899e0c641938b3c8633032c18c833917b50c660888be921ea2fa4065862f089a18ec2678e29080617bc0bf833d1601071e0fa8755224e1d8a076c319019603b419c836c81db032c19c80ed075a00dc24a8319189a1044611823d216e071c2dd9174838f1ad432f8495038e113c271853b0779104622685e3154503b61d6849503ea0c6406582ff038e1134225844f080e2f6c62f83df18920c2c89083d313a6304c076802108f2156423f837318860cf45869163052e09ec370846b09f2300a203c33901950f9e14b822a875b)))) (q (q (q (ReplayFast.packedGroup 6 0x452c4c99269227a302a1a8c31b16422d8c01984a1216e1aec38b83510c76113c3308cc70e7e32741ee832719522cf42ef8a168cc30f841ed879517190d463d78cc086370c6c6438e370cf10c6e3308cc7093e2d8c019831b00e608c45f684c106a219e67e38c5086a31294864431b81260c041a8803303ea113c85b8fc70d661aec628865b0cfa1bbc5c68327094a0c6c06993a8863702ac1ba831a8cc319841a8c44d089e011c02483508cc32d8c3308679190e0dec660467999820df471b8c508cc32d8c60580910e7e327418186610dde03f45c6828d1835198601981f5089e199c33086bb0cf22b9405580d319764ea62aa83ae9f8f1134227833f067632ec0ce8c6e8f2b1e5464e46ef81ea03cc3774073997608cc0398cc71cd63f1c07684e10f2d3f1e1938b629cd7157c2ae86ef98361bbc64e43c981ea0f7c2ae83c89ccf3f1c73583db1ccd3f1e1f083dd1f8d4e9e03c8158a74b0a4c1488184a7470a2c883419d897e0cba0cdc19d033518369cf860ca743129c2cc45c5857617129cfc7b7273b1c3417c539b99460f7462c5399897e4a0a9cbc475090e166291cd2390a914e5625383168337066c0124a2d84ca28b29c9c2d9030d4e460e58432a71f1804301848aa71b1af4892538b8892110c55d538987da31829c3c09104a14e1600d8124a70708f485b538189ee46ea9bcc449088a4de213cc55f04f14dfe22284470aba0f0a9bec01b22b1453e222844707b615743c5914f07850d4e224844509ea0d4a9bdc23d15fd4de60498354a6ef041401251578ad209ea040c08122ad4dd627a8358a6e714646d6533f88024d52337c0c1267d03c607880ef01e619ba9b8c2ef0b5e18fa9b7c06726dd4db62d685eea16b42d41164f839f063e2c19e8d369b5f37f470383391c3d18569b68daf0c294dbe2658332a6db347468883391a254dae2da83fc8f2f127c3cb45738aee15cc31f536987b63c6a2b6c4c1045515ae2b6856b0c7d471625292bca32307a48e24c2f81824642616cc2f185a07629b3c1a50d421c14179473d8ca61cf29b2c5ab0b52122a923c2f7036a1c1c34c9246961b07a415c922f161946d60f491b4a6c70b64277536185ae474a9afc4d521ce06e29aec1e900ee46d68da80dca48f078c923535b8c96498c3ae875f0f3a1e242e193598c42151a9abc2c1176208cc65553558b5a0ff29a9c51b017246329a8c32f22064d3e263863ea307460c7fa534d83fa098a2dfc5bf05e9018603083308b7f07a42df534b83d20be293cc64b24f14cfe2928749267e0972874c13b0301046e01b90b721d2046a9a4c1e90b8d4d1e2b783d0a68b11e4273476b8a361daa997d32f20954d0e28c8544a683017404351fb9412136c503429f8e0e1c0c37686f923f60a7a66ac64b19a94cfe39c86da80e701cc65d51d98ca6476417a533d89420f7407a928ea67712fc275533983ea08c40238bd797ae08026d6c6511b594186851833d20c13eb607a80f31f594c8e16182b712b14be6328864715354b0626f8542962f00ac58b521f89424be2893c64d224d47560f191d497bf192c5ef51e38a4a478a2bec5b30af931a62dc8c6897cb132c5f24a6f87be4b02524c2ed243d04a6096812894774c8c5248a3b14dd292615b82c5149128ee15f8a3aa66f051c20248b9872a22e2981d303047a08dc76453039e4208bc7b34973a6064cdc4b98a6ea66f0b141648962a66b08dc11e8eca9e9f3d3c1198ef4a6673d2480682331ddd25ce1618972897712ec25284ea8493092436387068d37057c34d82f2a5eb016c97a5331813a10940cf4dfb87be37ea997d09707ba3aea976d17d209538ee71d92ed1c8938ee1ed83e11c754c5e82582331eb14c16162897a939b0aec4e649df832a064c4ef4a57a62e0adc1628a569a5b34b4982823f04623db23b0c0c10ec113162628226a65b290415e89689487290c15e896aa65726ec3a489e6a65313745e6532780fa25aa992cce7046e33624e4c94113ca0ae44e4532393fa279415d89c8a6434c8c77993211a3d4c8e9919321045e34c2991cd5d04623d32990c23b046a3b3a98fcd931a5608cc68c4d3da25234f298ec9e517ce27e2980d3011ee23cb41188d9ea6034c0468f82331a614c0611f93008a8b15148db531b99b60cfc6f453198a8a0bca98bca95057e290298ac9ed139e0aec509531383da07844c1531180fa057a987ccdf0672339a835c33f067641aa568c4e109be2b422a2c78f0a8934b66968d1b04663662986cdcf04623772985c23b04623d3a87fc05321fd4c2666c823319cd4c1e6e782391b794c1679382391d954bae7b2823125d54c0e4a089fd058e2792763cf1504723b1a980cecf04723cb297fce6d1cfa0f6c73952fd892a42b2766cecd1a4a347468482371a1d3496692823d045e34ba692cd251ab53b3697e8241046a08ec76652fda5f63b0c11c8ef0a5f708fc1188f4aa5f312642498f2ca5ef125424d84a120914bd626291089a4b08cc69252f3a5e60f841ee9002a5e73f9c1ef8fdc9ac72c6c79d4cfd9ac633dc67e83db1a0d358e6b183e107ba363a6b1cd6d07be358a976c3dd1e39348e6a082331a454bae7b282391e5e45f47204efb9df638d41ef8f04a5d3137c5e6472f808e1cba972cd571dda08c47a34a17881a100c09e83fe93a3274450b4d058ca2341296dd17913dd) (ReplayFast.packedGroup 6 0x115239fc5b91bed1bc620b91c288ff042420b928705ba0fc423f86f08df70e3c473400d86fa00349638fb08de3134c0ec46ef89fa10741b846e9871e4dba357c0e904d91ab607483b08d3f15cc1eb457184624492273c47908e2139a25ac41f086d08562aa84ee801b0dd48b08375001a085495c8e68842b0dec1ba8215067a00341bd8375096a11948b08e62896b4584732446595c60e3c18f800f00224a54199445d8aaa0ec2006c375001a004c86c400d896a1194035837502220dec22e92b90ae20c5c9ca90d9001a1a7c7de445d896a11941bd857108ca0dd4088837b2572117418b869f86ea2b8c86c804b1f8a0cf47db445d80d63ef418b939508ba43622b8c37522b21a7c1f685710d5a0b7495c8fc08d5b4ae47e7469f9f7e0b747e44571867a3ee416e8fb4896b0dd4238831688cb0dd41bd821488270dd491842dd882e0f5a10ac317246243642378d491a8a00440258a031a8d075e2d7936081fb078422b922b082503e615c921c80170e148b04007994a002c60b81d303ae18c40e281cd05de18f40038289050a03e2003c00b182e001c02a82ef0ae20a0c00983852195002e5d882c1038a07340e981d700160a3c616822f05320a4c659849f000e015402082030d66431436f80cb000a03f41108c950966444c65592770311002e5ad8b8501e62ec401b800700aa2bac16082ef042a00fc58c823104021acc86d90c5195a3024048912925e24ce412c846500160a64924421596b62ec45c2803705e232b48c3849b0d761adc33e877b1812024410a8375221a49ec055427981a609b210acbb116b6461c35990db04de001c02a8aeb05820bbc048912925e2096410a935700160ad48658294842b001c02a84a5063d001e0038cac81f330b40c285f10f4d001e18680f91966001c60b92b3011a0a345d88c9506fa2e141ee846a800f30245ad8bb1012200d41be84f701f232cc24c8aeb0582074c0eb82e5038a073490490db25e22a8c16e82df04ae09648c391bd0d761adc33e877b015e02ac285829103ba19148c68c2d0532001a07ccc09176200ec34f83db192a4acc60b855f09320bf416081f715d60b9427b91010d661aec35b90db0dbe1ac433e877b096a08540658279001203e416f8251041e2d6c1be9299000e143a10ac2c1042a2a8c5ad42198dbe07dc2af80f30d62196c10c80ca8d3f1a7c1be8b5a8d3f11ac5d8444d889a48522bac575050519e62ae80f51ea906ae12f910881bf00f49bb40d981b206ac06f46618c961c1c384879d0f124d642e4460b8b0e141430543e388b20f8c3a1875a8c7719240ca92268b2307a4274c0bb247a13e220ac4592456105225bd1b90326494a234d36d080a17ca227d1992311112e363824a888310641e8436ba5e64bfa1a8d1c3166105760ae81e5245d0c9e07e91568637125410142cd81fa264a165c63925ea0ac214dc5c11c1d094e25084951fc5085e24c8493093a42b2109cab913fa136c4fd413f88fa11d4274411b93ee2f9463440f785de04fc6b9804f8b5e0aba005c03304021aec35990db03ee2a8c16f800b009e09c414d82130cce21348348649105d013e4c089d5138e077c3cf864916a1001e01982010d66436c551825709ee126c35b877b0dbe431435e81f7187644340ee864501ee0884003804f06361aba07bc463096e09ec3b780f70379002e01982010d66436c55184f709361aec0fb855f00161ac410b8215096612dc33380f3130200cc10086b70ef6046c30491ef0d3e46044e3411b8936291c5e68508801700cc10086b30d7619f436f800b01960a6c165811b109a18248f7869f230220ba08dc8210152204430491ef03d21c0c3cf405585de0b941608ae703ee2e846008b4918ae4b5c01984f7230e44a435986bb04b2436c36f82530236316c02a815318420a3c5bd80f301960a6c109820d0cce0b2e405882f109a068c1798609123d054e27b91870d66436c12986b70ef61ae437b86bb0cfa1b7c894825704b2126c019822f02a5015608d8c5b17422d2462b91870d66126c60084f700664b5c16081f705de30449588289064e31145bd83030aba0f7c99c805482a713dc16e82df0abe0a6413d800b000a03dc33682cd02a6077c0ed82ca82a702a40f489908237300462b84f716924b5c5d091870d66436c12986b70ef61ae437b86df058244a412b8259093600cc0fb8ae705ca0bbc1458293052230445bd8c2105ba0b7c079822f053209ec23485630cb6013c16681a302a6046a166c1bd0e161dbc1668a47236e1422166c6490c860b32193c2ef25620a2462280f516f50c6e2b190ee83f3126c35f912483533abc81f83dd211506862928f0c8163193427082bf041a02c45a3879b03521ba208fc4f70a1d03b690c929880e707e4048865a809b01345dd405183ee43fa026cb63006601340398555089e0c6c1de8b20809b0c6c590844b089e0d44628804d190e01441b5846f255501461a88c51009a0dfc643404d809a126c660404d96c6024c18d8b2106a231447d28c6f05fe00cc0fa90b70d761adc33e877b00a21bbc333805301da4a040268cc681db03b493b8cba80a3024c2278327255a0dd405580d3075e2f84660404d9cd600cc85b86b90f061aec34886b321b6024c17f81f515da11043778667251e047c2c8879700a6014402681db03421ab40de86fb0de2)) (q (ReplayFast.packedGroup 6 0x3a8c379851d060a0c2c37f828b06d51dbe077876585123a8a37fc51d17ce2322379c8311ea51b768bc88da8b231474182830706163fac7ee833b1aa914763b7851d0b2203bc64a87648a3b1b743a481ed08ae1d7c3c486530de61dbc136851d19560e84289919b0a8e137c442451d8ede1b743a481ed08ae1d7c3c486530de61bfc28e8c2c8edf1bcc3b746dd8de603bc2c886dd03ae3d4c3b7cbbb04ca0eba3b2c6f30e92212415b88708dff1d242c880ef1ea6075c36e865503da0c2c1fd8825107a351c41a46f381de16443a482671ea6075c8bc86dd8e92211415b886c8b2332cc40185910dba1d222c8c591111e052c183830b166210122c8c0e90b211b7615c82c3104d16463a485911ea6052c15a80ef05720b0c1368cc10fa6209441383e500f2069c0e88b8d22aa227c8f191970e1d16460a58bbb10620ae4161915519821f4c19180790b22099c42446a98de61ad2290c33f1f2110ae860870e85cf0b9c0ca92ee834f16bc15840ef860e03bc1858bed08062cc4431874881df03bc46f81a71036205c21587488a3b21744618854885717f40f691f8834f208c077c48508e6166446f801f060a11ec185819301de2344470864d03c211643ad86a1034e20c442f842b10ee08b40d281111eca0834427442b81de237c46888e103c2193422c875b0d420c1c1858b31032612142398599034a04442018866834f237c07788e103c2193422c87650e1a42bc162884e81df1ed407781e1119103be0778c170f6a22fc43588df0c861b7442b8831034e146428e8521273a1ed43e588df0c8617f4215837505f61edc30787bf242616043b4877b0a15069e32185fd03260ba431390690d521c3437f8587034e45fc61f8c5724d11b762fe82e90a4a1dbc3658459119103be45e87b510d6237c32185fd0856064c17482fb17760e841cf88570fc2232c0ee80b90a361ef40db862720d21aa436e86ff0b0e069c8bf912d04ba49a4048803101de093c10c9138917b1ed443588df0c8617f4215819305d2076c5b188bd10ae235c45f87bd074202e43f047bd8f7a232246bc449197522f65b181db11be2eec41888bf198e112438581bd04ca32723dac48508e6166446f87b50c8617f42c4860f0f6e1c3445e82b5187e1d2245ec5890c8617f430787ab116b1be4934826f05291ed62fe88df0c86162430787b50d4e04448c08748885710ac2fe88b4885710ac46b85ff116910ae21585f9116b10fc46f83050612352445a87b903c247e445e4e3783ca4452435c8df060e0c2c4354df5876a37d2435c5a10b4621aa42ec5190a4a2172215c309061610fc21548df9966237a6fbcd671aea0ce46cc4d73867640b26a4c30506120e1c3dc88ba99570c1c1848caa9a8f149483f4d45860a0c1c1848f0e998f0b1c61f4cc1860e0c2c41e8b31104d32ee29292e6996745e43a44cad83920612655c0c5073932a63298546994b146428d88c11776216a64ec0bb0fc132567a981d697c72f8c9a548c38a36230a643c5fb0c92183a637d1b324d1073e0e7863e98b743942c742ad8b5e0ab262bc031253d31460fa80330126482a622c1f5093613d492f91008af312842bc4bed911e03a45f6888e914b496c452902906f637f2458c53b07120eba452c377114922b6016849b0d7e42da452c37d1c21227e41e83231069224e27a83770a15223e239830508f60c1c8648bda911318cc31485f0910b20cc283884e90f712e48f34867860a0c2c429ce5120823ac41ee908c9027146466a47498e9222c23fcc26b074d036e0f580da8e931d2440947dfa27611423a4c89f0e921fe43ef88ad0c86224c22181e108b21d648f7887a8ff320c4429851b0a4a22941cf88888fbf227c0f086471062007c182847b0616223c43d81930bfa116493587590eb61be435092690a92101c13787f902220f7c1f08ea305b23f741168867053239323a4c7df0e9231141d188a48e93227c0f08647110a20c4429888908b21d643ad87330d421e4c3a4887b23560dec90947df913e078432388850fbe11643ad86a1180221ea622c89f03c2191c442850708ae1d6c3c9921310f530b626f8546984310141e583fe906309944184c1b854e08aa60bc44308922302608d307047e4c32605c307061604b4097886d1662234a604c5192499300605391aa91270c1c18585a30b42219c59888929063099c41887df00f622945dd888901762f8444f4bed803e005c0434be9814e2a7a5ddc53717752f860f5912a8c2f0c8c30b91de97770c1c18480cf07392ec684783dd1d652e86806833f1ab12e3618383090a560e725c2d08720760f6c84f4b7da086359c5bdc33d203d22d61828309070e1ee445a4b63860e0c2c096812f10d5231606790e290d721ac59888c4966b2cd45f44b5b85920b144b74b4993ae27cc2d2c5a513052d1e31f84230d3d1c9639283469643165c2f94b1985622bb626385b9250502c62d180b095d733241be8b6495cf13845ca49fd937627f44f34ae3813a0dca55cc4c70b5a4a0a232c37f08c9280e4dd91e313cd27f692091e293f729fc5f38aca923f165c254484d8c7218b42fa4821a5ee487c781848f1e0120465be90a090173abc1f090a48f3f024c055479b91f60aec47c479593da0aec4e746638cc643621fdc13d0b5a10041fd40fd832a03f23a1c4570eba1c8c92c445583d6) (ReplayFast.packedGroup 6 0x11f40fe81ff0b2208344258259060a1cfc028c335109613dc2c8820f03fe1d54435823100fa3b847978e411e161f1440488070abe161c0798050860b2034974886e84af213c2c8820d03fa218c766884b056a096412b826b060a214416c88650de61f5a182c2b50b220bb40ff81fd10da1cfc16a830511221fdc45788a90fea19b4223812f23aa190c75a43058b2218bc179870b0d121b4433587eb060a1c3a368c5910f9e01ec387466b8c9219ac3f186d10fd121b63f9886510ea1f5c324866a90d707fc6a58d1d1b42340c6bb849b0abe03cc17f805090cf07fc0fe82d50559218e00e801504d6021a42fc18d03491f968bc87e490bb45e446c88dd17ea216e26e866090b31c243c4859109be20d242bce79046638ca427c55508ea213a42ac26b027e03ea428c1ff03fa0b4c8b8484f88fa13aa425c1fd10934b146918d0a8d37079434d4847846e3b6a422c73f05b50c66160831903b120fe1608bbd046e2e7a41ecf3504663e0241dcdd7046637ca0e7c1cd039d206e0f0881a906b146c654483383ce46c2418c4952705201605d91908aef201469244418aee1102414c10b0505209e24a937a810304e404048258caa4be2063c01704aa16440634823893e29ba40dc6471dc5205e0ed9032825307ec094454983b61522402c23b25f5200e0ed91da8ff7193c7fe46f38de621ca3fac8790326203a3f8d179101d1fbe0f084568fcf1c2c179466d8bfa21e2171c2e10cda0b8a3f0c47508fa2e5a3ecc035253119b6127866c8b7f1c243c48c2c8b23164413285be8fab08d476447d3827a4cfa2dfc5bf04ce16422dfc5910b7e0eba3e8c0bb23691f2e7a6901304663bca3e3cf470466401a3dec4df03ca0b0c093476f8e7e10223aac84709be238a3a4d22d0f411bf616284dd024d1bce03d847a8dd707f436ecc112612335a34bc1d104c519ae161935c8b7f033c29b934c8b2321642c8916d10a1164642881ed10b1147e75083db1d31055e0f1807702ad14760ed869722fd12168dc880c890314c4131447b8c9e46d2239c1db24d21bf4365894a885710ac93243e987da19c21dbc239047e3b221d2c5cf0bb618fa1d1c67115da474a1a6c3dd20010c8e29682ca861716ac2664309807e021a183c64916a20bd2182c84b00f61faa17dc39f087d09a60f081df03ba245a06bc1e1014e035a108ca0517ce27a20cbc40d13ed049e3298cf281df0a2c2f74017802e1d24659851d01de200c0f28c0b222a1c1c34c815f00fa2112077c1971966230423d8473024e14740778305060e0c2c1fd82d911a60c8c7ec8b9701d21dbc6a84197824e1d2465980170a3a0e8465288bb11c2141c8ec4127824e2eec00b87490ca632cc28e87e70b7e2302093d221002d02261ff840480eb0cf47ec401f9be60ce46f54017832e005c044807509021d2400f91790fcd007e1d18269003e08441068126842345e442d4127a2f2216c28e80ef060e0c2c4608c2f0dae1a64376926111a60fec2d683ff1006049c0f2815e832f1b743a440fb81d23b3200bc481002e1d2400fd17910d9005e00b801f01a6021c447808900ea120423d822b01de0c1418380fb0bc617ac5ea8211032e35dc69482331a25084644780ef0bd60c146b48d27046634420cbc0750112007c240847b04560ce469781f70422367c1858d8d07b615741848d83093a0bec27a86b10e222bf467340fb80ea005c00f80d3010e11ec28e8473060a0c1c6a78d51067243246ad40899966211203ac48101de0c2c04483fb069a2124413883d1076211403a83a304d220d40d0882480eb04d42d3844705d61f1c28e82fb06120c2c3e9861700ea01bc0f5883517762e3441280b30396114c3ae87590eb61d1c376866b0f260fac1f48df5054203ec25c83b7107e10cc41485f9109e065c32391ef0cce1efc28f86aa869b022400f848108f608ac1a683a50b221214035888f01de0c1418585e30bd605dc975459180f61f82242c51d00f61bac3f3820d0faa2f9c41843a580f61f621a6c26b00d6007c240847b045611cc182830709d61bcc11886148113007c240847b045614741828307061212141a6808904d21bac3de85911fb23fa41d288171065164600f847b045609a437587bd00d61644183888f0a3a03bc182833b067a3f8c2ef875523051bae28e8305060e3d0c19d8f40869b1214035888f01de17ac2f1801f090211ec115851d060a0c1c18586eb074609a41d286f30f7a1fbc4228827106620ec187834d1c1a0cf497647bd80fa1fc410687f48eab14743f78845104e20ec1ef8e0c869b01ac44780ef0bd60c1c00f848108f608ac18286f303ee178c2dd82fb0616351480d9021204a157411c84b3092220d4419834d09c51bce74e8755067a3d42375c80500fa2122242c6eb090a1fba240c0ef05aa1202375c07d00f21f4a240c6f30902022642488050a3a007c239830508f6005c183808909d601f43da8d4e89031bcc13580ef0902069c7a98bbb22d20c1c1858b310f96206c03e848580f61f42240d169060e0c2c598851d090a11cc240847b03a22e343e588230dd61f443fd807b0f79208e03e881b8a3a0c141838d4f1aa20ce42aa8d5a8f9745a428e83070fde1f4c44f87ca902f0ddc7f947cb80f235423dec3231aa11ed66a883391ab51dbe28e83070dff0cec19f8ff08de71dbc07781d705ae))) (q (q (ReplayFast.packedGroup 6 0x58a3b0ca2314e61d8452041538122054a3f9c4290d8313f41b94427884e073a124c24905ed0d9604986c0813f055c1b2809e8fe3070c8f447ed85de04ec0ec47eb8c9a07ac03d8ae68fd3048409180c68fcb0d9c301939107391f8e92191c122851f862508d7a8fb7031c13147d780c6017c0ec47cf8b5a10042f847cd9d4a3ada3e4c5fd0e6d02ee05d8519231901969a28598809b013403240df809a037a1d2c04d07491f160268b468d3f013434f450d809a143221ec04d087915d6026857488ff013423f40f7809a03da2b9c04d0ae515ae026856a8f7701349a8476b809a42d23aac04d23491d2e026937082c701340b144bd809a12f2387c04d226d0f1602683c4821301340844059809a0162379c04d22bd1bae02687ba8b9b01342e64511809a144207fc04d01fd18fe026863e83b301340ec40038012000c055462f81d218ba36ac55526c519be106866e8da34a8c88b46c1a30e00cc95146ab88f211c4275469189721ac2026cdb9009919e635e91108cdb15742b2466b85320c9a321c5eb02ee0b6a317c1730115168687b80391d291646131826c8b170b14528458784ce28aa102d0d9062e003c1024559847a08ec63e45338c7218b4299852f091617c228ec74b107d142632391f289870a449d1448b8b2e165400e448582aa19e2241c0f507ba0f1a23ac00d2702449218cc0b917c10c160ee8c00802b0c1400a8840860b45e400a882c85bf146c093406580ca1ffa159c0a721e10a7e066802484e307ac8fc4259832a078420a425789361cba127ca73144629040d08a84841f18e431685ee83ff07d45eb41f3898213aa06fc4c3269d005e00b80de8337005c9c74157802e066a0a1c01726c904fe00b91e48263005c85e40fb802e2fba061c0170ab102a600b814280b3005c02c4071802e45ca028c017217d009600b8024803b005c2454015802a0a4400e8015056a01440ff81fd00e202a47688f3f1bbe3dd45fc8f3b230e126c27b86b30d6e436c3bd92f104e60b7c06188a9060e2392061c59103e6168c06187c9115e1ac4321852320d1030e2c882ed0c9e0bd418387030ed61422054c01d052e005403882db02960ad4028859103e607f405480c3111a2334467887d0f9a205432782f50b46161c2c085fd0e0e1c0c14f86ed223e1be407982a1240206d4098824d049e097429186ab0d22199c5e880311b79030e00a801d00e20ad407d85a30b12207c45781df09c2030a07dc8a917ce2372054c01500e20a3c15a805103fa39547178da71c8e13dc8c386b321b64bc405480fb1152207482e825881f7461c35b877b092e16442c48509103e22bc28d93288153223446688150c9e417417a4071802a01c415a82d9015203ec8bc881881f703ec5f3880081f704648bc88c681531fdc4078119111901c62dd801d002a0ad402881ff03e607f414782d91caa395c7178e491b4e391c8c384970abe00cc72f80910d661ae486d878325e2162c138860901521f243fb880f0cb604b4038851c8153007400a82b505ea1c1c38586990d4e46043f680a9025a055a00ec015003a0b6400e801500a216ec0ff81fd10ce0a3c14887f3101a095c09f84751d8238bc07d8ed0803b0054028820f003a0a44147813e841f014400a8291051e095a00ec015056a007445482590e061be438581fd03fe21cc39f88d5088e1644176820f00662144403812f03ca461c472881d11021aec0c992010cfa06f405c87e9259609ac28388e2841f005400e8051041d09665fa82f311c607a413587e8841f07f40ff8ec110e60a3c1488851103a38bc768880701f703cc2af84970232316c065401d802a01440fe801d051e0a4443a8257027e11d4768858910d1007600a80510b2209540ff81fd0e7e0074136853b051e0a444288257027e03ec12c820f08163b2212cc0a70fe2206209fc1ff03fa36f46ea8da7027e377a12bc1ff03fa3b3c79e8e551eea04fe079813f0c21083e0ff81fd0936461c35986b70dbe1dec8868f331ac6391a09fc55f0d8103ee3f287da803b07f40ff873f00a20074241847d04d604fc07d813b03de0acc31c80e901ca0c641078335073a134c696420f84d6005415a8bdf10ba01442c888a3110e30bc36a914081f709ac00a82b5041d00560fe801510aa095a00ac05103fe00740fe8015055a03ec12c84850b4208ec3178475060918be00e81fd002a021c698448584d621bc432885909091686028859104aa07f43eb826d10c601ec6844475893600cc8c386bb0d6e21d4406886510c219f43bd8aab0e061be4900847501a609ac965850710dd11d62c882550fae11d4136425981f607f40ff82ad00a2164412a8ec31e6a375c7a6849b04b2034c8c386b7101a09b43bd8475814e0c7e29d910c84b307f46eb8ec31e9a397c2d040fb80a211d40fe801504b203ec7618f351bae3d340198e5f063d16860fe8ec300663cd423a8015063f4b2c1ba837d063e3d0207dc259056e1f6c0fe87e101f50c160438cd884b3034c12bc01d002a021c0fe884f1d99083e0fe81ff0e7e1644176885d114622bc40787f71152224444d851b0c9619b422385a12246200a028c257109e1644106825503fe00740fe847d04da03a4766930110961bac1478291012242cc10788650e7e0b544288050841f1644425825903fa3b34148828f041a0c1442882d5003a) (ReplayFast.packedGroup 6 0x44ca066c0cd2399131e3ea92e4856331a419788e7098e0ac25a8cb6316a234aa6a2c5371a892d8e11b82351b252d4612082351ecd19966ab8665200d230e5b188c3047a2d426a3cdc71a31351606782629a734c9412082351bb934be00793849a5308ec11a8eca9827304c1fe4593852617ca2c6c07d1ab9117e2c9845f0b192d4611d8d928fab2d443ea4d258a3636b2691cd5f26163bd2689c5ad017d051608d822517ca089c0a2936a9a17129499d47d58faa3462684cc511e213406821846b1e4d33e681e846b1e4133de71d8efa99e7127c85645298f26451a085c93b2201041e083810a899b14a42664ce18c7a18c42fa47fd8ffa24fa660c63d0c6217ba654cca91981109e2138c1a99b313ec1b847fd97ce251a27ec7fd208513ee27d84fc91031d2c4404cc796860df461c493b807624ea654c4e119522a62660cca913dd1ff63fe90a8997718748fe4b2f871e4a54597495f85860adc4af49df93be45ea4eed15910a522164428a4693b31f044eb40a98b5e02a22dbc5b7239d272e88386f11661272623b846f09d526e624585f0936f40f475683e12145239601a88e4927700cc01b8daa857326dc15c893a9287250c4e582b913cd255e4ee89d91a8e26e24a2d2cb21ce026215ec94512ae28fc15e8966815b1254056465d8cba2722659c91117ce2492655d09b20760ce482d4ca989be136c4f84ca58c0a1bca09fc5b3027d327607982ec992b44c40188dca98a31d8c86a8098890b0f7c24242e783be0b9a3f2c653233d14be29787e48707105c1c1846f06e2008423883d68de7082c3794c23899218fa5f1c2c326cd235e0ee8be28c97076c91c42ed86023142175c2ed11ad0b9e22282e681e30bac078460b8c96182a054cc230151271e72e83e11f4501c600a80708b17162c51f82bf1501255616991d28c2f23ec4e389eb0c2e279a414c8290529197632e89549197449c3238a9c8593325446582c305922a5264ac9ed14260b1c4a34c67a0f6429209fcc23027d316e7f08fef0676356262bcfdf1aae0cec7f64c4da0ce0cec6ce49cd941227344f4410b821607624a2d1ad1289311626a9219221d25564b182b712a9278e02a8cbd06fa2d7a4abc2c3056e255a4c8c9a3057e26424e2cd4f06fa357215dc9d7138a0aec4f14a47948e25ba442c8851299056e4fa8a15128e28144f6815b131513fe6e5837b1e2101c603884fe86cb0dec1b24c2d985a33841bb8ce8985b0df41bc8d8492bb27ac4f389c7034226ea3e6c95d10ee40d43e64c1b82121a7a3efc6470fbd305e2068006982309bc9344c0b86724032226c44d0c7d30063eb9108886b106421a4bef856a2f9a5f6c32123c50ede98f83b71ece08c47904bd7a23e30ba5e8d2e122192f3e32782f49777048c0908024971b0a2c99b804e96ff0b045bf8235045e2bea5bfc2c1160e08c45cf41c18382353a58ccbe516312d8e7769007047e355a368c0330da12d4611d822f1a55149e29385290916083a5a3c20b044e1bce16086f295db0c046224ae7883a10d2566c23f04623d82400c1cd100129be1ea885294d30a4c3344a4793e60af45234a519ab2403411f8eee9433484410349f5928e27b415c89ce81ff03fc09249d594d245e4553498d8076370a472c0391b4921be4378a808b6b16d426648e39e823b9c1198fe291c308dc11e8ec491bf08bc7b9483b9076370a2fbc02d0bed23762c489e891b726344c082bb13052366119887a91ab4a042f748d3832e102a468cec71a29233e23684790b3112160158484919b108421c48cba60a25a22f6c2910bd90fd650a917913e5013602683f503b12326314936d0f75231e9b7832f11ce499a461cf2104823462460cd9513ea428245fc227044a11b495d48bd93f245e44f248bb93aa27cc15d8a18829316b40a448af8b6647723b5c96d21d21daa2d0c3e10b4113fe27f801c915307140e9818091470d7c27f489f93c217f450a45c98c96172243fc49d094221fc798476b89821daa07dc12301f5226e0aa933c8be318e431685f081072054041433798ce4282116c3370bde16bc11648918ae64562447c04d066922363eb82248b8b168c2e2487d90fa4c3c19f9254910f23a415c88f8910b0ae44ea48818de608aa43ecdf91c020cf466e487983e20b6c15281d890ef1f341f0895c889b11342da801c81af06c406b487587c2388a138c40d26da1012099c1eb04e2186c0994873a2de338a438c07912d121be5f38acc879b066c1e6486d87ba0f8470d486b82124562434cea907b63af2433cdab1b760f6c6d848659fc20f84808486387c240ea06fc0df066521864308e871a060cec749486190c20cfc19c8cf890c333dc19e8e7e90173a44742833b1a0116ce2db85b3003913f627e863e8bbb202c81f45d18ba2177431f485d9dce3bc419c8ee890b33c8477e83391e0d21562eb85e90c7d21460e181d10fd20602425cc4d10832dfc6b583391af114867c188410a4234e2420c3390676350241fc3ed0661050e32b848b028617ba416c16502e2076240fd31b1be520762648c1a8c5318cc31485ee87eb0fd4198481982f2059c0ec481582d205ec0ec480f8de608b2406c9bb13ce351c4f54809901237442478dce9013125424d8e2a900f14645e64803979e0802400c63708611ffe24f8afe8f3f00cc3cf47f789ea07e23fac09d0136)) (q (ReplayFast.packedGroup 6 0x261c50381e1102521fe2fb8cfc831721fc0c549a7934e2a9c6d68aa8804b07f403380249d6b4b6c5084eb39b36419419e90a6853f13ec14f434d9fc20d3473b4a518a4230ec30a4135826a2942214c42906e12b8e21c8ae29cbf31a40eb84029c1b10a466c4d25a6e6279a37dc26b01a634b4732847d9cbe3832226c44d07fd04c609c86fb066a11f4098468f9cc645e44c189bb1a4a27ba33dc86110fa20e44258521092e4b2c33d867f0d1e1c6408e83131f593aa61178f569cab11ac42e45a78b4e0dec8164ab393522acc5358e5514553a9603384cb07420cca571c26b07420e1c4e48ae29d3b0edc4ae4e998ce2098c6a291029d2b33cc4f54e939c4a429c1be90429cbb39749994e85a01a356419e8fee9cff39ac79684971e5d39ae24a8491091e3cc2732ce651c4939a613589eb19e6426a732cf27214e0d9483e4e639316270c4f68e551421397e5f38ca893d727ac706ca1313da28445e789cf89b619824aec1a117ce25720d0c9c3141a273c0d08a0093d74c4c5f389eb13e232a48e44cf389c2137c706466f94e629043378a228b9742dc2e58cf29cbb3c9c1178f6c9cab146c5e64cb18a7a32c2728ca1113f2141c50a4e4d921e2f9c4904db983d636e2611cd6b1ac20dec66e4abd8886111c2248abc81af035c8d4486d919e4afc43644c5844e13143028c229c93070c0e887e903091dae991932c826b04d46cc823d1a3504968e8876a8203040409240a985aa02a2723c65123252e362aa81608fe702743f9461b85aa2e32171c61b05c511d624d847497c7077c5f148c9998223223b5c8a90ed538ee52b931490ef0c3443b445f8f06117a401c0331005388e0778cf7047e33f2706cadb17ce2a62226c62b08990fe60f583f89c0b0e443324ca59c12389419e8ce4818f031c1364909858a0afc4844acd807e23446528acd0d85365e159870a8613016c1844539a172231429c4c09a0c2365a10bcc09042e3c142488f009bf7017445c4df9817211ea6facd6f1b060ce46b04df39b2e0f6c6c443d187a2214a6efc02f007233b23a4c4db0e91375e6d082311ee535f611f82331a6514e65f28225098a017c1ce429f8a7218fa064c0c9053d35b685c8d2c9a93146c28c89be8b4b12242d24d398a364762686cee11d8208e468645398de614e2652cd7d04623d7a604c217093e12548254c05994a4422601cf2b26d23bfa5eac7bb04d92df655d8a2f06ba1eea4e6c9cd22291d263a485c89693279c0f38c08961b3c146b682311eb1109e5f28227111a131426481c90396109c1ff410d821a4cc2505cd211e5e08e476849db814e03624e6c78f0a85236e16c9194889b18cc31c863d0899227e16991948f77351485c88c48c2f335c1208dce8b4f0de41be908285d724b405389b2826b08ec1208f2681df4cbc8be8ea707b63a1a06dc26b01de155460180db03ae1eec1338401106e04d41cf843f117a093e3dc830f071e2df209ac3f50c2e28344f089cf1202227c1278a011386262c0c985a7026a07a432482ea8c2f45e430b483997aa41ac812833d209520de135853b130e20e447f8837140a282c90289da90db066c219486790ce21b46fd8e0487530ea446d458b8b1627324c8c983014e23ea40fc75715150ea64c882c5056e265206dcc0301b61eec5868b4881b7036c2aa826b00ea300c1d4931d071e33ea06dc55504ce14ec1ba881f01b6300c1cf8b490562212c2908d490c292d261fa931511b645e45a492449807155476640db8aaa34e443e826b073e0ac406d481f8aaa14ec5f88375103e3b3460281f909ee300a06dc8bb11b61e6c98a80db218249122ffc5ff04b137561c0843e969320bc135853b10562d2447d4b118b66474a428c85104c52c366348402910f170424884848d2f1a5c0d347b5909621f437fc37d16f901d603a86ff0f691ff61ea836a8ccb0fbc3e245a587260762293d15906d503be2aa86650cae149c15685af01dd149e2aa852700aa1ff44428ecd0b491ff6583833f186d149e2aa86650ffa11a42aa866504d60054293857f1d9a27d4443888503d649ac2fc83a50f751ff6332855508d2155433280150a4e15fc76687bb074a17e43fe826b12860fd458889ed139e192458644698cae11a2306c6490c191696135853b13ea221c323926322f21692443c88711f5372e03c893e9b8f13dc35f409786fa025a4e2ccff07c2365a43ac8751b6521964328e768f4f271466d40759fc601d46a74097806a025a332c6650f4e31a420587ba8ccb155420686648fa301e43e84dc380f2251a2d2c82b0b49369e50a8be713e5352e7f08ce19be20df480745a5905e16944eb47bb8f7615545a8c26717ca2f6a501c26717c9250e47d8be712011eee5a886570aaa17d48a48ce1164216b42d5865717b61eec1c78d4a8573250c50191e305712d462aa826b1b4e2d446e183a9117a2f6c1c788a49b87369c2aa8b51073e370c1588bda9b87099c98a8bdb26260c8422987590e6645e45014db988a6430406dc0db244636c605c89be9b4f155433246bf89361afc8804c1393ee304a6bdc00f0669291e8b0818692bf0b4435490b6910b291c4af888498031bcc60042b1a6de0ac26bbc8e717b5358e0e281d30311352e31985a900e1352627b81f88f371e6c4814d2b897e223a694c5f10946430a5b1ccdb1be608fc6e147d59a52) (ReplayFast.packedGroup 6 0x16d60bf9194810f004c00d808689fb015c06844b587da16d221dc6c31b150bd685c85390cca0ffa152c9ef17ce284214fc98313b227ca0cbc2b508760a1436283a100d20dd4135865904ca039407582f5096a065c1c084fd053e1dbc67c429f854a0a9c0ec87f3053d065e03481970d8112d613582f500d2034c1bf840d09691b1603482da8d8301a413580d308160bd425a468f881a364a321c137047e2cd221dc26500d20b6c14280eb00d2065c13583a70cb20ad403480d308163a5473489eb096a10ec1db841f072210743eb86428cf70cf47044197832e2f9439f46438c7e0a9c40744b5a14212d470f46359a8234746c18d03038e36822dbcf27067a3c22155cf1f1c3a0d9483a41ef87e221aa0c4c643000d04c6537829481ef0aac2db91dc8103126c8dd912480d302040348006810303a4034863503de09940c4808101ee04ec2b6826b099e131c34740f78c6a01a40f781892236061c07b916107420e144738d9081ef18d403481ef0312446c07b83a11aed03de034808103de062488d813b04ca08947668187024604c407b463584d64d8c0748634896b12d4790463580d218d4147913e8c6b0394169826505b207bc0ec8139044a1dcc15a80690c6a07bc3b98069087e39a231ac3a11d3912d61b2907682cb44cc11d8c02826f30b461140fb8eb2279c5eb89ba81ef10fc13588bd07ea3acc728850725b5037e24d8e7e813f49dc46a406984d601a404f83a70802039413280e901be07bc07d80f71d46075c2d787ed07aa19c421f8137026a27242f291cd08fa10a400c863522c904de034809f080203ec0eb867103de037c07490e922c204ec36040fb84d601a404f80e501d2037c0b284b5026e10fc07d83a716fe20b409a89c90ba617943dc8429872210a209bc16503de037c0748265013e09ac8bb88a9026d12d60b280df01d209940728069013e09ac1d380fb08022dfc33d882d0d8a12d419685391d9a133c2868513156645e45368dad132d1b161d386c5026a133c35589c90bbe174c2f2915122ba11f42898c5b0faa269a362c18d022219c476684cf156645e4412917b132d19ee5bf81ef04d645dc09bc96d026e22343fc8ecc88fb10a41ce41658cf601a423e816501be03ec21f86c184d601a404f88bd074e039407481ef0f720e443da89c90ba6179421489e303b110a604e8429039d19ee1358069117a037c1d380fb071e198621f87b888fb03a406f9177026e01a404f826b01f6100402188bd02621fe443e843f0dfe212a07dd39522c2436418b801308e21cd204fc0df03de03a404f90e90cc2100a04fc069013e458413584ef01d2037c07d8ecd2172185403a823b047a162c51d830f1ad103ee034809f22c2044407280df04d603ec2c58a3b1c760ea44e8830f26261fbc02a875b105a1a8442f40fb89de0bd498e8f5b0421027e07480df252101a60f7806901d2037c37d867a80d31e340b2867b080211f413280e90742039406f81ef04d61b14267884f033a4544034812301f61b0404f8b7f15c620b2360c6c11cc51b1633d840108fa03a41d080df01a61b14766867106ea01d430a887d047608f46b49111026a1aec1c0867d0f3e37d2362c40104ca1b123c6c67b0802099407483a101be07bc8bb896d115204dc446826b0f1a1fe635585df0e691e361328ecd0d8919ee23e83a101ca037c0f784030cf60ac41a887ed16621d96086841b070d19ee13580df01d20e8423e84ef01a619ec1d487651d9a04d49b783810c2a212c43e823b06ca37d23b2ce3b074209ac4e891791952349233dc26b09de11f407483a101be19ec766936f00e919ee13584ef08fa03a41d080df0296034c409807505ea3a947f18f4b1ab63bc4188872e88fb03a406f81ef08fa19ec37dc76521d119ee23e80e901be09ac33d86ab254e177c8bb81370e6919ee074847d04ca07bc06f867b07421004362c26b03421b069898eb522f21944406467b9d9a2dfc446822712da11b4840447d86fe0e1407480df03de100c885847d0cc30a24883447d81be09ac27780d308fa38ec7329179195111f613584ef05ea40321f9c5e90bae0e7442a809d1c190cb6210843681bf0b6406f425786622c3c197416b81264dd206fc29101bd055e360901881bf037c13584ef02fe0ad40a580d301ca0bd421e82c11646332412b8bbc81bf0a140ab80df039a09ac277817702fe0ad40f7826508060b4c32c843f05ea109c27e816a82af055c06f81cd04d613bc0bf82b521b20c5c3318265001e004c23684032212196421f82f5211e381437d42f599e611f20b5cd2d0421055e3fc80df82fe099400a817721660dd413584ef056a052c069816b05a6089406f82f50086055c21c8387021a1f3433d42f584d613bc1c2837f0df5037e0bf826b02ee0e840b58659002a07341998aa901be010c0ab860482d705fc0f78265080607340b5826b05ea01a41698659084d0bd613584ef0d8a12a400d8019008a05fc00a840302ee0ad40a580d307e60fb41968659033e066c0e7851305ea085c711887f19ed0bd64c3886f13f62f7c330927905ea1e346218a7c8d8b003c0bf81ef04ca05ac0bb90c708da2aa403486c5044d2aa61bf838502fe09ac27782b51d4a1bea504c3d50529281e1b58f65045e33da4ffce531ec60f747ab498795a247ea1a8c351220d204e50289ff1412))))) (q (q (q (q (ReplayFast.packedGroup 6 0x269c7458413130e3aec19d8e97097e1ba41c78e5707560cbc118838107da21dc2bc49d19b763adc20989d11d420e0435649d19d7a39144d38e8b0076278c75d841314da06e41c483bc930f261c4d3c9a7257236ec4ec8d0713a23a841bf923093a3391475e8a6f224a1adc3bd86bb0cfa1acc86f80331d7612544e84a6f93b2341c07489d91a0e391475d82330612395a536c4950e62437c35e8779040e137c88749d99d7a3aec6dd8e45091e00a457286b30d761adc86f867d0ef60cf44ec8e9694230dd486c49fb86f631124f7c37d09322f42209c9ef1d16104c6838555067e3aea4f7ce611b763af42aa8ebb09ee27bc7228ebd0826341c29d88ad067a0dec4fd8e9693df27bc2098d07047e3912209c4131b76284429d8ebd1c8a07e427b8e609423278c75d8e45047a39f42da8eb08827104c7458dbb06fa3af24fdc4651d4127be2aa8eba93cf016c88249e393c649dc74549e38aaa03a475891cb13ce39f48e88e571d7a278c6dd49e784aa155427786ab01d2022c043830d0fde10048ac9399075e23141c08ebd1b761f343d7871121b6279a4f5c3811189279e5518e6093c7391411791250d721bdc10580e90116052c04386ab09de16ec0eb89d30506013a4ecc4651d4227461e089a7870a3ada4c3c33f1d15239e82b8d89067a4222470ce1707da38722d8c37b1d350f362d883cc889b0dfc95c40618ce235140308e9880a3014422641fb83f64b4a116c657045922e6808900107b63f82457d2e3199101962ef806481cf306c1eb80e7010d2206034826c901b24948bc89108e270dec887809325351b0647088e288bf01a4135893f13de2d244f6445b8aba116a1f4c20b18d10f2e326807b23d90d668a4884d11010cb68c386b321be13d40498359081e10e2166c1c303a20612080d0f708be1c52070ced704d6040479b83cb1f0a03840748d3b005a0cb44098f9b067a3e3c7cb880d0996019c1f48f9f1b8208ac7ca8f77052e0b32196c0e1047e0cb2070c0e10e263e6a070cf7d01c2396c01b83cb1f0a040479b80d3047a209c35d8673113634ec0aa833d0d8201fc7c78f95008a132c19983a10cc5226e02d8835807e4412360c33d0d823e3a070c3cb1f0a040479b87131f36038441a8d3a81c30f2c7c2804100d2301c07380e101fd20d619e8f8f00ce132c020833307424362389c3cb1f0a040479b826b10250f2e3898f8f06760f2a196c32d1f351c4e1e581011e6e3784034826b067e3e5c7cd83e902c23e547be823b0e2615e41ed840d0bbe3e7a389c37d1f39073e11d889a820303a410580d31a76073c7be81011f3e1c4c7c2826b1f2e0cec19f8f8f1f3612fc25192d88e271c4c35d8673162e434c72d4713846237848928f9c839f09ac38981cf1f351c4e69d833f1f0a1c4c7cb480d80d22cfc7cb45e18bc213ba1e5c0e91a750cb613581cf82c23e5a081c033047a203423391be820301a40698f7d10461aec33986b3218a3cdc58b8e5b02023e6c373833f05323e147bb8041020504067be80d310461aec3398f371f2e2c5c72d92a71f0a0cec7c784bf179601a460380e501d607647cc8101081a003c1e585e522a622e40e783a10659208e24f802d047642da389c33d1f1e1c4c1478e5a8e270a447cf88231f2a3e641f68385106a4af2360c3e91f2d180644f9162863f03a49a0404f809e3cfc772831f045e08cc7d588e71fa90c7e77288af0d661aec86f867d1fae261c7d9803b0e263f0c18f8d4d067e3f542aa86c11bcd144625f810525160fb41e984710c0206741ca8510863f1c4c7e188af0d761c5c77289871f660c7c1ba87e11fae1acc86f80e9134e3f5419c8fcd1f7601749668e6707da1b941c481b91bcd269e07488af0d761c5c77289871f660c7c1ba87e10aaa465427786ab010e3f3445b840122b2399a389c31f07023f4a18fcee51fae126c18f80d31bce003461d8f78863f3b944c38fb300763f5c24d88af0d6e1dec35d867d0d66437c6f383c11f861c4c6a6831f1f760ce47ea85550d590c7e45786b321be379c77289871f6600ec35d867d0d6e1dec7eb849b07823f0c006838f1ef20c7c1d54713867e0cec7ea8fbb0aaa1c4a4c3cde7134e261c9188d4c934f0e147e949879dca22bc35990df00661aec33e86b70ef63f5c24d83c11f8611947dd833d25723f52457cee51bce44947eb41fd807a05d4889404f9fae013c7bc82551dca44a46f3404f809e3f544c39195009e3f540fe8be51f760cf46a691cf24de11b423b88af02fe3f324c3cd4d17ca2fda027d1cd00c61304113804f11cf2e347e6404f809e0852472d12503f21ad423092d48107027404148a999b2008434f4883a32a036a1e8c9d717ce27820a0c14107a121fe9b780da90df01e447e485f909614846e38614909f0c5c41ad0d908da35ea409c4a503e50e36292838c901f1e3418941ef83de0762406c49f258642da3fcd333266a39723f9d159170919b6181866c8fdf01a41d847ed832a46820a4c74b02911f56135808a8a13191c3ea85088faf1d7c0da91ae8fab06d4925412f825e4c423e1c1e300f2193c163924723691e3e19e84f88f1b24ec4724781942a27844c5877398de2aaa3b7d23f10691cfe41a878f0f851bfe02a8b43173e220c5ff46fb9fbe15e4776406589460192362d0c101b10e9e3c083a68d8306e426a83891781) (ReplayFast.packedGroup 6 0x140018bbd15e20b045758cc9115e3054666828b183a03cc88886bf237e1acc32286df052209f428e8c37228e0a643d5821d04f609dc28d856323dd0016002808d015f16d4003408d815e0234002807300aa2bec57b8b2506fa30541488b2a815f0a3c002408d800a01cc334862f15e500160028b43000a2e7c0398b070006147402a8cc7187244942bc83390d66001c61290df01d201749668b7907ba30ac61983ed03561b942de8c28800b000c28e800500d201542498b3b0a7602343bb87750d7a1dec50d8b3717862e6c1be910c811b14ec16084b300aa124c17784e30b76170415d83a911761f243ca40058006147416084b300aa124c03982ef05e224f49528cc1000a0af401a808d040e1ad4187865f09c614ec13680d324ae03a4581408d85820a2c5ce829905162e741498b71000e015419c8ba7080a0f941f68bad064e15a43468482800b0b042598055011a29a459b803b040e1acc5b68b41218a0a64002407380aa000c039833f16c901ce02a800318a60cfc1608047005e0bf45de8231030603545808c0d15d6332435986bb0d6e02442bc90db00e619f43bd80af022a047a0c1c2c104622bac61d8c0c800701540c484a10076060c2aa828f03f62dfc85b86b70ef61aec33e86b30dbe436c0ce82890222133c146835b06fa08240018b030fb24b2c10dc1dd023d000e02a84a1007642dc35d837d0d6e1dec33e86b30dbe431486d800317fe1bfc06a811e84130df4250803b216e1aec33e8bfd04121f640ee92ca80070b0402382ef0532492410d846108c6148c0fc827b0012000c4018079179a254a1adc28900aa0b045798b41168619ac19d800716ae2d346979288851b0154250803b16fe42dc35c86f70d661b7c1448111099e0b040a58d6305260a345798b41168619ac19d89d316ae2d342dd84e725150a36250803b216e1adc3bd86b90dee1aec38b867d0d66431486d82c106fa1ebc146835b01aa082408f8bff181e274c14c858924921184287411f86fa443455192f10fb2047c322917f24ba3ffa1adc2c105ca0bbc5818ae1160e2c140a98b2a851b0b043978c3b16050826250803b216e1aec1be867d0d66436c5fe847525e2417c3ec41fb85e21aba0cec055030606242aa84a1007607ec85b86b321be1b7c86282890582307c5928c3906760a640038c7324920c9c2308463194209ec08283ed07a600240ce840f07120e3c1ad8c8c83f70b041188b3b01d22c920c4c18305de49d40fd818916fd07ee0c18055166e08243fd81fa84130df45e141fb85822bec0238035173607ec965849d0cee19fc1048719067601fc1898007174e052c1ed840507da2eb20fdc03505822bec5cd8bc7008e0244965828d0cea2e740fd833b175a001c5d3856f2515060e93a80550f1a19a417782f103062dfc3fd88930a7609b40348bca91270b044498231173627bc5e14893960627bc59241839126060c3fdc0d32541060e26781d3038a0bbc15a8bd100d2060c47d88f90bd6240c5e792df0ff52f461778bcb85b617ac00348939796062c178855504da01a406992750cd2133c02a82ef11261bfc1be89490cba0e846a489f521ea34125e5c2f10aaa09b403480d324ea0a445bf86ff254a177c00346ff80aa331c37f4893987233445e18b2517220f840aa88929783100c20283a70fde14ac1d245f5897a17d25ddc3ed18e1215e42b8e4a970b194c78c408fa59602ac047825a91db01ec03e88ec832f09ac277819696930dec8874b2980d2065c17782da96430c04594402b806200ac01c8cdc962f1104429486390c6427a571c38101d243e4597469185fe1a42559c5530bce139a4c9cd4924991c6e21f8d9a84bb146c12e41a785aa069a110c4790afa08aa002c993000a08822d3c01b002644121c1c383257912e624d927d0e81126602483750cc60c5c70c83831c49012624c837706f6380455985a70092002c6db404986ea387c95e92312552436433183a708da11c46738e2d001e004c70c838922b218441f283ed0d66382c462871b00920cac25c91091bb92b4611d928e956712641bd8e2491274a3c00285f68b4f12641bd8dce89333c544498ffb1c2a41f42d38c8906ea126c83b9161257a48c474f83a721b2198c2388d830ab20554009907107ae456420c83ed07de414c02485f701a60ec4295849891270a3c74f88931c2a41f42d383751e2a2acc83892311b0641dc95e92a9074e4364202846d210a0e2400783e507da184482988c50d66012438d832b097244247b04ab386ea198a449c0691c2a41f42d38c8906ea41dc95e90d90cc60e9c1d88471002641c4295915907ae0fbc20c84998aae18fa243c54f07610c9619283c883f70c0c0fd44138932224a1e6c487079906ae1c0841280bf017c0d5478d861a1e321fcc1ed21ea01a41fc46658cca22422d2c3810b490f3623c83cc955300741b1807094df0ac44fb49e3836246a24ecc0330d7d079e0f3894a8faf1f5c8f849d19642431a4d3cea91e01261e53681b890ef2eec82343ab9d62269c7458ebd07560df46dd4413871e0e9a1d5ce451b760eac06989d11a0e104c4d38e8b1d7a126461d8e608827104c11d823f1cfa058475d43ab87563a844d38e8b13a2341c19f8ebb1b763af44e88d07134e3a2c24c8093171a39f411d8b011d6e1acc86f8439081e4dd21d5c9d11a0e)) (q (ReplayFast.packedGroup 6 0x2b9435990df067a06e463d84651925020e59680e9165a2dbc22480830656333c93b8c5d198a0e0464981b90cf21cc2195c37516de00cc2248cc50702261c6494083810611746674083965a2dbc1958c5d06fa444435990df26f2324c19c8c7b196a2cbc04d808286572dbc019849b255a333c2e58c9308ca31ec151830917f10a8e2588449088e08cc02990b705460caa2e5d2ad199e2dbc22481b90e621af4184912504662fe207cc07901f21a140ac40e18122024c07045bd80d209ac521806904d60b0c15b895a833306643f145a58b82484441844d789ae08220afc07903c61d743af86990d0e057c2d0c1b501f1160e5179179144115d62898bcc8ad309ac03485690aea09944a88a31058638dc38586cb1d0628ba2bac265138115ce3658e828adf1e243f2456b8c8a475a2b4c265144114c62aa85e08a47126c8dd90b68a3b081c2e542e183260b82288c4fb1075082628e88e2815f0e9c10480ae8a1f0dd42da85110a1e48c428ec6c1134d143e28883750b6a48c4471450d8a1a143a288c5b509ad1436117823d1ee113ee286822f047a377226bc4fb09ae14341be850f9e5a08dc767450d9b9e08dc6de44fb8f960df441d44d7845e08f46ee837d1ee1000e0018bc0832f000c0cb44c5800617d225ec0031031039e00180e681ff000c07f448380061fd223fc0030a21020e001808286b3000c1ac4475800622a217ac00305e90fce00183f288c7000c26244278006109a21ec0030cc910c600185a487cb000c60043d3800622421e2c0031a550e960018cd8820f000c083435b800621aa193c00309f50136001804c85e3000c44742ef800621e2172c00310590b060018814857b000c2e842a580062152146c003111909f600183a484f7000c3e2427980061a7a13bc0030a19087e001843c843b000c2ba4209800611fa0fdc0030ae507be001856a83c3000c3aa41d980061c720b1c00302c5074e00184bc839b000c38741c580060f12084c003021101660018058837b000c2e64189800618fa0bbc00303b1054e13092f482a3000c0f7414d86ba231208fc419070d040e0f09245223a46aa07cc1e323e903c60f280f881ab25cc4aa8a3a817b14c44dc40af890e0e72056c00300d205ec3aa408f86ba0e72046c0f30b4102261f08d0280ff1c443d7405597321aca003c391074d000e0018089000e01540468007015a074c04781c500fd02b60018b7700a9023e02a800b000502369548cc080ff060460b4055811a2e245db8089000e000c318863d00fe23546608b1d0516015203fcbb70006023c25384d7250201fc58e408f811a2e240448cb7000e30cc5db88270d721e0c24a8cc30b820a5422d92d0811b0224003851d00060b0417282ef21a642048b08cc1091a11c41ba92cf176e30cc65b8b5f15de330c60c8cbd0b82040c0a982990c0e239451c8a45096e2652003c291000d01fe00190d31712015602a8c1916be03cc24a8003272a0b0402382ed023d01560448cb72552000a003c209000e01540578b2a80ab33445b680550112333457286b70ef61aec33e86b321be00b40fd800307820e146614055811233340018c9108ca0cf463c400780aa001c00190d90112000c1c28cb6800f02bc02a800700060ee458e4007841207ec02a802d011a001c1608233096642dc35986b90d6a1e0c32f84e300fe000c31b81cd218e4364238838506fe10c45c4916b193101fe00182c103ee0c0c2ae92970d62140486c83851979001e19e8007005a0b040238233096607ec15a8ae50d661aec35c86b5218a19cc33e87830cbe1b9c10f845b09c6035403f814b029a05440bb851b058208cc17280f1015602b40478191017a046436b86db037a49fc3114177969a2f4c5ab40f19422000a06ac53b05e209e2046c33d041200b41608047046607ec02a82b5043a05dc0888ae50bee1acc86290df0dce087c05c818901aa0b0411984b3000607dc5a6808d08ca4a3c5a985831641035601682c1008e07ec06a827b071211241d380f105da09da13dc111000606240dc90d904ef000c1c2811f823e320a0bbc5bb000e015413b8177081909de00183b9171108762dd82ef2569086e050865a841301545db83b90005015602a8bc300aa000c020803f004e06220fdc089092a2faa0c4c21b0112000c16081f716d233245928b9119a2011c3ff86b3067a31cc2328c8d0602024c32d80f301ea307c9598ca080ab01540fd843f00aa07ec001801304122004232818884370224160823304622c8a104c003062e11c433183d7193107ee29d8003004e0dd41c2837f176e1afc27a84f7180d0626001803f163a022465b833d18d5015615a82f104da034c0c48055087e22f41528cbd033b141c1fa405580060e141bf805519790626001803f01120b041058189087e0224160820b1a5906261c28d2c83072f9c4c540898112000c2528b97254102260038183254201a40e9863d097e02220c1c183254209ac00184a5218e113400988010d560f5a0c1d1c50005047e1bf8002811b03cc07a8b4125662d5a039c30101261caa02acc83176e0d945af4005894200d485b86bb06fa1adc3bd867d0d66436c61d821b0fb1000e001800516ca000c03980051646314c5de8055006a02345c7862f0a3a286c35986bb0d6e436c33e877b15d633246068c3b04364a62046c055006a) (ReplayFast.packedGroup 6 0xc4e2d685db04f60ffa151c00301060df465f41bd8672000e0418003037a0dd41bf82a285e32e045c981a516e50a8e02a92a9190a2ee40d28cbe83fb32040d28cae837b01549ca8003989e316404181fd04d60c4c1c08ba30066126c1788b0b21f2000c1c8836e80070e0413590f90dde2b8c61e8055037a3154151855718962f640c480030b721baa0dec4a30aa206f40e984ec85e30bc42aa8c5485e30cf40d58c3c83fb020c0fe8ba305e231042fb81a485e30e041d341fd810607f41ba838105e231020fec083076207f4189cc410bee0bc60d28ba283fb01a402a839118961034573827c834b11240dc90df0ef21cc435e867f0c4a06b40dd8619093644943cf918d221d04169bc90e72509020e02a8083166604148698b4a820b2d740d2810515e906965ae8055253a0cfc5b34105810622dc59940f985260152041cb6100aa020c9548b4a8107020c02a83dd16b22d7407c929d16cd03e602a833f06722bd45a78dfb07da110413e84028107020c5a5803901f22bd45b5810502b22d5402a844508862d741d38ac90726107c20e82c1081a0e4413e41058702041207cc083169600e407c8b4f035604165aa815916d503e6041833b1695020e9548055888a020c02a80f9020a2ccc5b08385238a48c459c8b6715ea2b94359873b067a2d3c86c8317001e11b419a83c916b20fb45ae410580aa03e4082838516c104168b080f981f201545b040f9820a01545a580f9166601545b5803901060f840ac8b55088a104c5ac8325167105661a990fd18ed03e602a8b6b167205645ac8b5d21d62d541a987310d7a03e20acc03b00aa2dac04183db08b9041602a808306ea0e045b58b4b16aa0d4c39890df0d7a1c4487b8b33020a1f8459c410580aa020c1ed8b5916ba2ce407cc05501060a3c5a281fd10462bd202ac08305e2125c07c8055006a0df48a7837902b231fc64d83810209056607c805501060bc424b837d06f2111c2218159062615c45c08c81034a2b1a189c035092e0df418987190d7a461c5dc415981060bc407c8055006a125c1be83130e321af43088bb901060bc407c8055006a125c1be83130e321af430883790ae22eaa082c443154d0156082815900aa0e141bf8c8480ab020c178810502b211fc226838325720c5c91890d9191611c4589801322b20cf42e583ed00a911fe0ac810501f2020c23f8c7f26fe1d0435e8c85070a45845c08611175511fe0ac837f08ca4ae49188663193e127458a4413888a110c20b8ac882b3020c5d182f101f2041462081590826311c1ba90eb189d117625c937e82b305646238413a6fe38e43a041598ae2313a082c0f901060bc424b8625089206b40dd861909ea0dec0dc873121be19fc35e8779020a05645d14377873e0e845658925231a2812082c37b088604141c28aa682b31e7c892918d0a1504165dc8449036d03e607c8ca701f20bc40418159020906de0dc8e390e6105660ac80558892312c1c2916107062ecc5c38c8100aa18420acc625089206b40dd8619006a10fc1c08c8103724d7c1958731231a1af450d8bb2820b04146258035192e0df48a74105870a198c64b40f981060bc424b84490b9a05641bb80f9258e04142218381156d04165298c4081f305641bb808305e2125c224803506fa453c1f08105036e11742b880f9082511766328b83067622dc58a41b7889206ac1f6845c820b111c2218ad481f3020c1f082f106fa05641bb8105036e03e400a812301920b9420d843881f303e40dbc44908862b1207cc1ad036e06ec221897d156e03e41d0892e86ef1734041837705e105662e6808305e205641bbcc4f06ee00d41be914f193607f458f833b067e31b465c855508fd17462e88c6d088a110c303835d07222b6413c83390bca32e2303c5d118da11242218abd15860cec2009195163d056604182f10b9a10fc311860707020dd40ac463195ae463450741598c6200d48a783e102b22e0463f81a583fa0fb4589833b18c1056601a8449036606b40db8443012606e49af87310cfe48340d286a30d421a643828aab12d221c40ac463198820cb45d146238c0e16243128449035a06ec30c844300d210044968ac3073e2b6c8c68a128c0f18940d681bb0c32111c2218405157a01a41cf892715a6463450645f786f60df462045f5858246522e6c2f116ea11362248bb9230e1acc86f81b9190a0dfc232844d246231b465c833d163d127619e8c6488bb294c63f441394a62e02178c2f118b232bc65f8385257a471486c92310cc611c46658013164e328c8ac83ed067a31d2178ccaf0106127422e8c750b9a328c1f685d1191e104c5c9915d197e1cb423c8405083605c417845d187da0e3c55e45cd88ba31d4041849d07b60de464781ab197d117601a8083093a0ce4665833b164e03a42e68ca307b64dfc371871506260dd422e45cd86762c9c041849d197e17341f081fd17251736222844306f22b2420b8c8e8b9731841c18c6c8ae31114221841707022ac20a8c41b02a1104e1f0837986f24de487e8afc86ef0f845c540838106334a195c1b921a2104a041cbc901060cac62e8377067631ea1bbcb6f010600b42248377192606e49af873100f64e321bbc1ab19890d4e1bb835286572dbc1958ccf094a15c42268c928ae3020c22481b90e6215540f986bd0ae22fe2195c0830892))) (q (q (ReplayFast.packedGroup 6 0x1aac4e48b1126763f7c7a384ab1fda07f42508053201209d4141c6b3230d09d627b809121b61ac432d92f104ea0a0c7d442f18426355c0748f7f1dda133c24a82f11bde084c6ab802320120c941ba92ab20450c9627b8eed0426355c88681f90ef21f1c86d805b154620d412a8be522410bc66f78f7f0a760ec426f900909ee0dd477680330426081c92b86b30d76436c33e929903ba43ec29192f115463f7c37d85fd01720bf426880dd0aca1a0c2c28528842701ac19d900908ea084c29d9007201612441928d57067a3fb42328ff71bde00a41bd84f5188a01ec1784475864a4aa48024213a012401c2f983251bde355c19e8fed08ca3fdc1bd90fb04250cee19290fb25710c966ab8fdf067611d41928fec88eb008c19d833f1fda4cec803414d875e05341d844678076377a22ec8ed10de2502226c4eb03a718140e9421b8062045410d44478092429a102c43f04090c265f28d2c840b0c24102866321210c261f6884e840b48c4331831708da4364007833507da081421f8f1a840b4e5433192b9040a0e2418b846d21b2003c19a83ed061245848598465087e238483781b906f61cc435e8a6d0c223a9a184cf1d212e386c6c78ae508ca1acc5cc907281db1e6c48480ec820b10048ac40ed9206246c15b890a80cb03b4886400396ee37c4074830924ee01ac940806516ee0414918837506fe403c00280310c221aec33e8003250a3fe2001c0050c221adc3bd86b321be127c01881a3201a30c47a487f91ff212cc27a836515da06e488780810ab642ec29f80030d0104165bb8eee80ff0e148074065a0220e1403292311abd01968e29015070a402c86c92bd0cc6004c238900322b20fb419e8ff4800b39ec71980651b5239e42478e77000a39b41c29231006633d457286b30d761adc86f867d0ef60f0473883830cc639ca032ce77000a471473640059cf636a40028e79067e33d40028e791cee01947388ae30209019667a80e9000a39e41be84f5067239bc719806503720e249b7885717f607e2032c37d006a29b2002c55500ca33d4186800480cb019427791952732100473a406589de46543e98e750d5603a4043830d088e019486f852700fd111e73b83af07620e241c081b91ce100160028e32820b0ce473740059cf600147368e75067639bc082844d08d5041625f836b07da0414223444d86fa36a2002c555094639b42678da91cb239ec002823103e6392a224c20d0f521884150402f806a00bc01d8cd6888f4a241f6801b07a61794201444596b6253416389f28887195446544418ed627d221bc5b9166206242118474883b47ac85d4413932e45e44d4415d8c9e0572204c1bf19590ffe7a7901487e308dc76843dd80b62aba1edcd811b360f3e1b28ce4830b0ec44f583ae802f01a400a813d223645140c2805d21f2005a003c37f000d0f0e06980e101550e563628454812f1c3404b40cd873a231406643918bde18a41bcc5af168d0dde2588d7486df40a43b18f8686a7153c0c443259406036a188c28510890c3e02b839c85eb38f41f08f2485e33bb44569008810b004400c848301090b960c4819b07490a8e27f8f2283fb0bf417f901c837b00b494941bb8fee36020d9c39309f906b61d3852f086d069617282c1008505663799108820b0e541974003800632c207cc00320d1035600191ee812f000c313408380061dc202ac8631d55000e0418055088a110c001830f1562112455f83a1125206b40dd86250c320e7c3184083888a110c56480558c4a11240d681bb0c32110c06a805506ee2aea02ac09701aa0e041ba80f901060bc402a809701aa0e041ba8003061a020c9cd83dd18fe06945d74055812e03541c0837500aa11242238443076605644d789ab073e0c94032810482b3015404b80d507020dd40418003006a15fc312861f035a06ec30c844303664e2c56783a1073e2494565918d0af2183c3d98789175605641bc84930a8106ce02a857f0c3e112430c844303662b1430787b70e1a2aac53941b380060c4404b80d507020dd41cf81b30832106c07c8003061a020c02a810b03fa1acc03290df26f2322c0de833f18c22c4c1cb839507da0b0413e84088367020c001803500aa15fc30f8449035a06ec30c8bab17662f149af806514a62efc307833f21d9035621f809788860d4c04b81b301aa0a8c4d441b384d6110c151892081ab0d4c041826b012e0dbc2958055088e110c0538aad07220f3c55381b30232329c4b883ef07e2155c200829109860bd406a8c348367110c04180a7012e01542bf861f036606b430c8ef7156d0e4604180a701f2110c5538b8b0722000a1b7c449088626ac55080a71245025e1a9853b0006020c2228447197e0dbc1ed87af012e1c44233873b0786326a1edc36f0892110c1a9839f1356000c02a857f0c3e06cc0d68619158a3bdc1c8c3dd19350dbe001830d06a611241cf8443070e2af49c583cf14e62b1422484431356000c55e8055194e130c2e885c514950d4e001844306de0d4c4d4830f13590d4e1a9806906de110c151839112e10f2603e89f8872303e40018b8b023211ac5dc436f86a601a42248443074225d45628449088626ac02a857f0c3e06cc30c864b15750d4e1d8835306ba0eba1a9c003061a0e1a082c083000600d40828c8b18fe06f49c443258106000c01a81051901) (ReplayFast.packedGroup 6 0xb466b8cdb19be12c496492a919d500b60b68499101208145ee802d040a14ec19e8deb272a383c14d85a506ae12cc32b83911bb10d7e1cc867b19c90ab62968b6283c3021c0f090f9033d07ce1af839c83a708542aa81d304da03a40f98599253a128c27584bf055a4ae4263865d110a309c28385bd1d69131e298929d18ad0ab60e9826d07424a7407481f322a2166429884cf098e43d475a8d491a0a110409389ec83e714c425181f305160ab22d5cd191b2a34f467141d38bb2128c2758265097e05340e9459b949a0adc53b45998a824a742988293030d0ace15987e683bf07a40ef88f68893146488c91c6860b00ac71a427791a60b6a08bc9ad14c629f42c8892523721c0c37c8acf24d209bc38586a7060a27542fe87050f2607a408b843922fe451c224811104ed045e53e892514c626b42c891b9159e1c2c35385fd0e0a1e4c32981e9022e16642cd857f0c1d09ce2b1920e822f26b48dc87030df22b3c38586a7060a275493487050f26064c0f485bb05aa0b6446d8449140a293c4bb8ac917c601dc1398c87022e1e5c68d459ba37222d43814599822245fa224c703223e1c2c34487070dda0ad416a82d9140a293c4bb812d00ee112485d8b7c8b2329fc8bc8aca8ae3184c30e8546865f0fb4197456ba152367419e906683ab10f421181d48ab727b469c89c28aa3170419e8cea85bf137c16f454b883207321c5c5190ca20e2a2a2d1790f010eae1f6937d25110e5e6388a08853303dc93740838bfa474c8b8859b04de47dc041404f9e62013c41a90a5209a46540a5817502f60eac14c933d21321504856833920da4adc1f684790dca0e5c1ad4299a14a46540bf9017047a1504856404f8a8a016c7ba805d20da015c8529195029605fc160854b202e08bc1d5818b209a2bfc99e86b32132431443d82970532013c2bd88288a972ddc8554545916e42922a0c555099914ce25d85f306ad14be24d92fc866333b41f08d20865f0cbc198847926f914b630b823d0476339a24cc4991c550c1e2fe8306871b375c50541dd91e225fc4c48981071a261208ec1dd014e0472293c9ed0f86251a291caab0e9e1d5a27fc7a9246e096a27ec64713c6493a276c817036a2f82272c1b5102d133600b84ee83db07b40f5891a898b0e3c1c344bb9022008a1e5c52d0fb50a6e14d8e0a836707ac1e540e381c606ca056c0ad232912e62d584c4867707dc34841bd8f1a0cea01dc03b037912862a584ba879b11c41e640e783f6039a24ec01515510cb61bd832c89270c3440741498292062221dc03f087511f60e5847c87e7072c1f94429a72e21b21ffc50d0f950fc600a8876864f0c9c21440f7827603da1dec3bd09260f8410443bd87fe0ef411e83f089270014249823d046e38ba249ce41045e394a246cd9705f1120e13e859888ff27044f48a05085623fa23acbb12085119694184078ce2036a1dec8df1e5d0e6671584991d250dbe47480a712610db665d854486af0db44f842cb955648942a442af84de09de2bf829484a3258c8bc8970838f48c452340ff808203fa0ccc18724ee17ca0b6d2b9246210fc09a88bc824b4e542f9411d8a0e15aa02cc6570d55009e3198289055d005e2aa80e9024a0ec42f385d90bca18ac32086ab011643e40439277002a009c088816d00b20ef400b818d07021fcc08e83f908b21d6c3509179080e266a08ec925135a235c53e402781d2155409283b106ea0ebc2f385d90bca18b40459277059a009c1fd9399073a0e04080ceab213e3c7c60a903a804f03a404581250aaa0ebc1c483b106ea1aac04383b322b21f4c18f933b071e009c1eb840f091a17642f2864101d2022c0a592770aaa16ec1368255023a1774080411d8332071c08e8d09138d047608e880e838f3b546288ef88333440435990db03320dbc4e3912910e90666235836e823b4374388871921b61a4c0cc8009023a36945518e308333437c86d825106ae3b5a080c1c71c863b74798918b1e2e314408081990f59071e2358e89205e41340e38f8c824b03a404582d9024a155413b8597218607cc16582cd0b210b2e149827781d2022c16c81250aaa43e40438015111217c43a5918f04ee05b402c81cb0b2109de074808b05b204942f888890e96463c166826324e504962aa86ab01d2022c0ba85df0bd605a41d781250a6e0b2c1cc88290be904962aa827701d2022c2f585df02ea021c09283fd843a0a52092c401273217ac2e9817b02ea03a44aa812503e6053489743bd8c5e00f488288b7077a34a409e42138b561394266402f805e28dc68880291b89021601b88b701d2005401b8213010a119402d887684270ff400a8533004e084a232c3fd08ca03a400a83930a66098c93985f288cb0a4c01b43fd8c5e00de859878d06762ddc1fe8037006636d21fecdcd006238fa1edd131006e325219dc93b1b8a00c471a42b9874e09ac4a480e901a6110487a84570eb21ccc15c83211a92264c6828339067a0cec1c28dd510fa37d41b286148677359c1bf83db1a35076607581d8864b3fcc19c9012861f19249cf8c8686170dfc1d342f1909a0c2a13ad1850be5084e882813d80ba0c3a00bc13d002e0ff20fec54321ae276a0d7c3f904d2267a0a7c1af029e101a011ceed1bde00cc0fa82131aae008c7bf80e9002a0bc48038555232a49dc04381f309d6)) (q (ReplayFast.packedGroup 6 0x486a062c9371066263a04cc04d04d62094062809917ce01f44d0921b0b210316026826b104a01a487a84590eb61a848bc896b134204940a788170b21030621f8d2c813301a41358be712d501360748069018a01344f68a9701320e84535850712d201f438d4099809a29cc0628a970c8a01a44b489ed0132099451180c1056a110426f807d1ffe1e1c3c28723223e469c61783e9150903065398a2300d225a407480e50b1a0304322806912d203a406984df00fa3ffc2248cdb0f0e0d9422540e594e6288c06085190c8a227403489691132267c87a800705aa173452087610cde04b4524820d0dae1b6c88f84f515f2141c37687390f0a06440ca829d054209cc2a3404d84ca013450a80c500d225f487a82c305be28d2026c099018a01a487a800701d209ac072898b01d630fc385873904ca270c2ad876f1ca2133c1d0804d14022fb45ed40eb80d2110415a80e51316026406290f5000e03a4135836d1ca20e841588a01100e133c0268bda81cb031403490f506da031403490f50a0e039416180eb07420b7c1328a2a81d7031428380e5033a0312072c0691272094455583a10e1215bc4ba4099818a01a487a82c901ca03ac4a3896912f61bf426e89cd0a32141c04c897481d7031407589ed152a137403480e904d613bc03e868e81d7031403482c921ea03ac26d812681d701a487a82c9222a146c0758265146503ae03482c9139d039603482c9142a26d454b8adf10b62e12062c26b152601a487a826b13622b7403489791d6a0b0c61f87030df21c1c34c80c500fa04bc56980f114aa0b548838c1114c9038608882ae818b01a413589791d6a01f416189b103b603a456d84ef09c2171c0ae8d5b0afe04440cb409987420942026c0e104d63ad400380e901a60dd41d083f5018a14140268a5110f901361358eb507ea19141d0826500d243d407580e506424dbc02681c9034e0ae404c845917ce27f2070c43f000e03a445e80e1049e0e9a070ca0522f227a204cc06902b501fe211811e800f01a400380e501d603fa008c97d22f225ba003c0e92166099404c801104d63ad40a483f50c8a001c20781d900d243d403f838506fe0e841ba80d31cca1344115898b13da2804421894713c2270c9468781061e0304070855f02520b9a115c6450bf645e49358983053e467407e92cb0cda19d2008c26b000e052420781d9070a0dfc07480d3002245e473281351a5a32a42f482d508c5076625284ef0bca1132008c07f000e0e141bf80e900d2034c008896900fa346c1e78d80802301a487a807f04d6034c0088add13620c3c291863b092e27ea008c06921ea001c1d08011236e194c2df4099800e0dd41bf838500fe03a48598098833b00443de409981a602642968f131db225146e640998d661aec86f867d0786384c04c8de282c3095c6c84149800e0e1403f837f01a60aaa0a3c3851b2101fe03f800707420316034826b1d6a117c8bc8947140207949a1407f80fe0ad4074826b018a204c99040c580fe03a40628d9f04763cb2062c0e900fe08f41208d1e80ff01fc003826b1d6a0e840348147018a117c98c91150a321c2c2b98a00828f251c39e893e818b079422f407f800e0dfc1ba80e901a6051c03f8d9f19d2347c6c280930da101fe0748007028e0e84980936f00fe374c796407f800e0dfc0a3823f21060314856807f02920dd4069879f0cfa1aec308828f1d7105266e8823f1c55051e03f826b02c203a46ca826b000e204c1c28f2904623dba092c06904d64c9a062c0c500ff01fc00340c584d617840348b3f01d23c8c6ca90a1047e01a40038b3f0a6242841ba8e2101a63c8c92b8fa08023146428d8a2c800f049407480c5000e4ae416a801103b20eda008c12504d63ad415a8265002222f2062c125257203a49ca91611651001e034840d024a0ad4003931d04d63ad4132801187ea0f4428385fd0fbe156a003c12505aa17a4074916121664e541d380c507124ae403480d3028e06741dc92bd001e0044009846d08de11c411586dd26be03ac0a88acd0862001c377814882a305441eb419d83b234b20a3c1d92601049695c80e900d204940ce8445028e10120cec43f25720494074816d040a09ac75a819d1d65111676681d984ca22fa092d2b9024a03a495c88c306ae09ac75a802300d24e5425d89730a0e11120a3d395040a0e9c06292b900d2441c0a38b31021e15ec20683d7041e0e7421281d889b7136c26f83568b9b062c0e988208b97190c2e2c049189116f66a38f2082cb059445c459981e6128a296c49b220113ae08783968907181424144c7a6da456225fc26b1d69128e0489235154512666e588fa87333c4c794837b1b99012e6058fee805b099c918802d02da0d7c0258d1f06f6346c68a83830cc6345a1afcc7d1b320e0c3318d8c8097099c918802d02da08140258ecd047a35742ab837b272a22fc09a8d530722272c201404b84ce48c4016816d040a012c6bc8d7506f635bc1c186631ae1012e24a8267246200b401990b70d6a197c35b877b0d7619f435990df040a14ec25884e30b764e548b0804b1aba3a1495e83b90782100c23880131aa6272c39a404b8a76125401990b7272a12c435b877b0d7619f435990df2592368c6ce854f0aae4af41dc83c10026012c6c3843d1b1d00b60b682050a760ab4404835f0932) (ReplayFast.packedGroup 6 0x69a177c22300a90ae61788264802b14d400a415fa1ea1cf422b82b902be259a175c765033d0b9e0be806885cb419c7848e910f3241620f9c01d018607ca16fc83d1da50b761bb8d9885af14ec6cd8d1b1b8e34fa0dbc6950d321d343ae8459152e207c4cf40d383d206da01dc46700760c1205ec0492141005600a80bc800f001c0694107800e041a0efc00703bd078600381e0859b001c24c42c7800e0dba08bc007022d0ae60038cb283db001c0f641dd800e0772063c007018d06be00381ae830b001c0c2414d800e0532158c01505c902be00380ae855f001c24342ab800e2032150c00707e10a7e0038e4c80a3005402840c9802a032214ec00705d50a1e0038bd484f3001c4c840ed800e03b213ac007128509ce003845c827f005409f426d800e43e2135c00705dd09a600a85b2828700540a14265802a122a127c00704d1066e00a819a8187005406140d1800e0342126c007075d07c600381f08473001c3ee4237800e23ea11ac0071219007600a801c8463001c483422b800e24b2114c00712210836003892a8403001c48c41fb800e24820edc0071201076600388ee839b001c48241c1800e23ca0dbc00711e906a600388ea834f001c489419d800e245a0ccc0071235065e003890e8323001c48e4181800e24520a8c2c706ad0426011886506d604240a840bf8cae02fc8a4826706f105c60978406810f09ac0b884650ce211e406d87d500ba100c033814b220a40fc8508f69010e00f411b8f2322b23abc99e908a82e3100c19b416f873e0ac20aec07b1bf1053e3eb8bb48293001c1d84141887234b209cca15141e148c4c5412f824e0212096c59b057e0b1451e41278faa2ae41cf80bf08021b92042c555246204b409380850b25049e09786570faa021405f8ab90b5216bc8a48d1304d6121c1d3853b08120b341ce90f9010e1bac4ea9159035210bc1b88f1f09e61fe45844085825e1f544ea840102ea195c1358487074e16ec29d808707a6049c23a87cd0b9e04e4410808522b608f40a081cb073a4a0c25580a88283052c03582c1019e23f44fc89bd0856257a09cc393064e0b02097c7d50cae09ac24383a700d6099c043812d0f720e3c1c987d3025e05d416083d3064e18cc2d785cf0dd61f34287847e825f42c4096c2fb074d04a60d68430824f2194638834c81d309ac07480ec824b195c46a410791f645e448040ff8a2e1b4a078cdf720c60cfc5bd40e994760ea40538dae81cb286c100831b00663802054c49514310106034816f02e20102034c0a91d4601a41d880e5075d0106869804104e902a614480a881cb0dfc5ea40a981ca02a416c819881530a1c05440e585161fbc1bf8069075e039416b8bd481cb03943f78069075e03a41bf8401020e06044b690e901e20f14250839c81e301a41d78139041e0e7419a84790e6903a61bf840102fe0c7493b820f08da0e7409e833481cb01a41d780cf1101034e8bc82f31316365c480408b85b2022a062c49f0a5d02a6253831d030d022e8e292a900d218a410783b9070a002c95e8013076211c432b874b0e69019e201802280bf001c0dc88b1221d0156003826c8043022402c80e51c9e026411f89b7004201548a8856d04c2006c02f85d50429017e26088531826022c559915880ab130402f885300aa0a9c4fb82d305aa2c5c0e684e70282001c20d82ee8043039404c823f136e15540728099047e26dc01085e70cb100861148067103a42e40728099047e26dc42980550312106413c8013004202a42774099938a3592044c0590b6a393c04484cb0c01022602c85b50112393a045c85300aa07ec0c484190281022602d881d0b6a214c02a889f24de458c12f84790282106c25e919480b3082c07f8231011202640628d6500b2150498b4059846203146b2818b046617744298055136e01641ea93991f5e40742af85550d5a034c359833b09ea0e04814405981d2177442980550116407459e83f7010e37f41c481b700b240a2045c555064203a427787d30115034e2ee91871bf9031611982310b6a2e346b440998112082c1b5802310ca0ef404c80c5038215342a9808701e101661cd82dd04f601641a7408981fe08cc118820b01a604944db85b501120e32092cb8d0aaa13344e240ff81fe03942da80eb047204945c68f00824b03942da80eb0472082c0928b8d0719049607285b501d608e41f08b8d1c8103fe7b5800481e30f4c13c83ef0a95039617a8efc81a702641de8a07042a036c13586571106021c3e7854d07a502661de809901ca133406980eb045e349c1f08cee81d70cc468840d381ca034c58640e5847608d455240d3866208bc6994099877a281c06986ab000a008c06280990116021c08240d389de0ef2062c00501d202660e083e11a4501362e08356805748fc2a14007818a013404c86510056001c07480d304ca00bc4dd89f313ae0a7c4c1882f0a360934922881b020613c46d6875901561be406a867524d2158c2578564818b45e40264099897e00ae132804d00d2031401582c30132478449940998056026402684df0e7d00ae03490f5013201348d880c500d243d404c804d000e03a44c78a29129e2874922875b0f261a8440d85fd032611cc8bf91470a0a15240159134818b013404c865100d243d422c875f0f122f9c062865100d2391c4a7856900fa)))) (q (q (q (ReplayFast.packedGroup 6 0x436423784d306e207e421d410d8016043419e80e7074e0e4c10f809d015e4e548b0814b071e0c5c23784d306e207e4172410d81ce0e9c1c98555015e002c10f809d062e198c23784d306e207e4847400b874e0e3c00285550b7a039c0a580af1b224aa41c1800b1812239c3cc8ead19fe0cf474740e7874e0e4c2aa80af000a0b6c0738357081a0edc1538557064e09aa073c2b5025204340738be7027b0cd4098c23700fa06a2073c0e700fa01ec0ec4129832e09445f387c303f5043615a800506be138407390f504ea2f9c0a7893e81cf149c0ed40af874e15541c780e7056a02bc00287b50109039e002827717b502be1d3838f000a15545ed8393043e05f424480af03590216133819717ce27e451581fb02ba2ad202bc09b0979014e26491ce803f09d413c80a70305001e13a80d3000e369c4c184fd13d90016035826d00ae00fc0738005010a00cc67d8053165e007c1be8324810b001407383a7010a015c01f800f232a09b4086813113da099c2ab8555025104c603582670aae15540948279046e0e541ab41298a56135c5f2829924de473c0ac82a908ee11f40948b35047a1712094c3930dde0b04749823d10b104368bc80e7010a034c002806b021a26cc115829d14ce064c8b3410d81a60b143278107091a262a002c0e700ae00f4086800500d600cc04289d507c2065c14f8be7156a0bd44fc410d81ce02140cb9179156a0b144fc40e791b6039c15a806b0252065c0fd810d0172161a094c0e717de065a086cab508f607ea073c057007e039c2da88a481cf0e9c29591950726155c25e810d084a039a086d195074e16d402b803f04da2cbc0b38179025242c2074c0b701b9015e2aa8253010a0c7c882805721b2016c8ca85a7079604341608163026203a4890413193ee03dc1458131087e1fe441b410da20a0e9c09e85a704da067c20f8367021a063402d83cb04a6021418f90d9232a01ac09f8293051603dc10e80331a960d3472a421d947638ec1d480ed088646a209fc253010a0e9c295831f220a155c86c805b04da169c8ca84a9027e014410e829502ea03a40334253863e43642da843f195504f6295813c846735b4078421b97ce0f22104ccd706f634520fcc40d084a087a0d1cdb30b623aba0bbc1ef274105a66b9905281f303bc197886107c220e2055d2a9088d019620c81ae80bb46541b6403980a600cc186836d00ba014c01c803306da169c0258eef0ff215e2025c30d004621941a68bbb009500e6019936f009500d61cf837500a600cc186838700724dbc186853b006a2174055832509ea1afa01cc36d0066014c1868039000a017601e88b7063e448201ac035131900e60298033022200e403280f900660db402e812f02d1019629d80651de6159c775416986660c34011883f119e0daa07cc30d003e2174055832d064902ae7fd83391fd102065a489fb0e26086c3bc40658a7615e41ff85670465014e2a0836c80670db42a0800306da3f9477382531fc607d40328de9006605a400281a31ef6024427b808101f22a8c12a81771f4e03cc8c386b30d761adc86f867d0ef607e47ed8cfb09aa06e488780ab05da014c27441f99fba3f8457184171fb20bfc25886670d62014c2af8f411fce49bc4e5934682ef000c0408fdd1fc21bc40018ee704a63f940328de901023f740b480051ef6461c35b877b0d7619f435990df218a4ac414b81a300663f8c7ed8cfb09aa06e488780ab11b213a207cd0db050502060018ee71fca01946f48169000a3dec7f081a3006605dc1ba83811fb6020410591870157024435986bb21b6437c33e8aa3037202ac292841d0f51020618184f71dce094c7f181f51e8208242598b01010207e4359853f0a7a436c33686b1229a158407c4177887e3f820b4c37706d901960018de900060db47f08ee704a6008c77380331ef601941d3814907121f54133837902d205ec2d3826d013610c40bb8367033d01967f28375070201941bc853b06dd0de67f28fdb19f606e4873929880070db40018377916e008a119cf451dd608cc7fd436d9aba343c1bb836d1a9e4aa46ac437799b600cc1bc849b06da353c6af839b000a184435986bb0d6e437c33e877b0742356c2bb8d35225209546ac8be5070a3544258866d06ed0e861b68d4f238a35621cdc36d1a9e357c66d8379093607d49538d5b0aee445c35982891a8634d42af84f7225209545f292af1aa10de666d83791ab20db46a791250d6e1dec35d867d0d66437c1cd803309360e84361837786ee35521d0c36d2552353a1cdc36d1a9e0e146ac437986da353c1dc8d5886ef0e0c1e08d5282d70dec0b5436d9aba0c341b6436f871209321b6cd0f19b60db429d8d352252095402a436d8f4e336c6a78d0f1a6a00d46e343659afe338c1bd8d9486a708545ed434f82da036a0cbc149032e29c453581eb082649143af868713ca01ec06e80b904ce287a0c7c0b90326063c27f42b3a2f20bcc3858689140a26b440282b315760e7c4ea433ba2f2045a19bcd4500a90cd603d82cc866309340a4837f11890c760bc8068834f069c0c0431ba4523ad2092c23d0635038e93b81248137026c071404f809e368a18dc4910b490c4e18993548337066c24e430582aa2b4217dc0790a110bd62709348835f155c1a940d3849e0fe406981ae85e30f5467b41a7876a) (ReplayFast.packedGroup 6 0x4e2bf80d304fa10142fc84c324d6056a006c55507ea195c00d8007009e00141c2830b001a018c009811121a60a2484088c90c524db42b584710ece18241338ea30342277c0ee40138036001c2a7804f0cae018c06983f5000a0e14185939312da009c2bf81ef23fe09f400985f9020a49ac21689ed061e283a013c555000e013c00d8063000a0e149c9840104ae3a1401b814b06ea15ac16b85b710461aa401340638aaa226c01f80e303ae274405691ff0b5205d4414401b800e006c027c2b505b2007a00dc04f0aaa099c2a780070cae001406d936f017e0e442cb827d00f2101400d835100fe2cc200dc65703de0014113822508ee003c00c801b00c60144189811f07ad01e62fc857f0fa6034c1fa828b24d63a8c0d0404f8aaa099c32b919511b6013c14c828b0721013e8ca8555000a236c09387d3123e20840a5800704ce00341ba853b0426075c0a1895d09e6009c285877b0de9007e00f8da6809b1554234401f803e2f9c3248a01128e1f440ed401f93da24fc17d8236801b0034027804d056a0b6400f8d1e809b013c0068007000a01e49b7804d01b501e62aa804f001a001442583850b6e347a027c00d0aaa001446d812f175201361c28f28801b1554006806b232a236c097814b0fa6013435c86f7004e0c94019404d8406039494080c4804f001c2dd82cf05a20a5c8bc8267034100361fa8555000e003415a802710fe212a013c6570a9e009c2d681890bf2155400682b526da15fc0268005070a366c87a860d0599009e0268405004d01360038555001a0ad40138005080201341c282571d6501360b8884a804f155400385bb004d00366318555000e16ec29d800d004e178c1b6901317e20cf405491ff1fe612ac6df402798c614ec46090a126de02a42598f68801b155463180070cae16ec29d80c50a3a1acc35a90db0cbe013416c800d0956138c013404d91920db4809833d1fe500362aa82d9001a009e6cf801f859a2f9c4a3807903b5003616c855518c6001c2dd853b0152118425984af095a12c4006936f0eda317c7c98255270d003687a854f1ed22fcc69882a5059a17e4324809705ed002e5058d7d0719001e1cf8005801600140278027114a16d42aa82b5000d00160138005001a0b4c00f80270b6a155402688bf0181007e00280270b6a08140278555015e10fc6524005801a009c0278555056a002c05e82a303ea12540028365047e0b4c148828515ca0cf463386b3003e38847088de51c0e0c0427a855f21721ac42598dda801b009c042804f0aaa002c16d9195051e0a441428297011602f415183650346319c57286b30dbe2c6c6f2800d1f95022e2068085804e013c2aa8005056a002c04280078b96001a042c00b074e009c16a8539010a013c2aa8005040a10fc69680e6810b013c2aa800b017a009c45282a3000a0d9411f82b504ea01e4042808b015e3872042c94717ce0b32027c027009e0b6401382b50109013e1288027056a065c10d819721ea094401382b5013900b629d8d9519c635fc68c84f513b1009e0058005005a0d3c1d3816d055e009c50183890a7603346fa887d109606e486f832b0ef235a4247910e804f002c002802d069e0e9c29c82af04e604ec027839d118a072c0e187f10aae009c1f2404f800a00b4501834e805b0014005802d19f6155c2a7804f257208149ca9161074e0e743f88270809f00b4011404d8016081446283a6809301941a8402d80161984016800b2572013c0248241009a4aa483a8e1d06f64272026cc670be60132024c04f2572001400580ab00923cb42ac8532809f4ae4002800b040a45840278049088e0e9c295839d0cc61fc40869094809f458410280050016013c1cc83a70a560e740e887f11842043621a81c4809f00b41209395000a458485982052572002c29d804f067a41b41d390d90b820494462800f06ae12cc1168f5c809f4ae41029395000a4584859802d048239ac027800b06f60cf482a8e8d20a2170424290d9257a0d5c827801308e2195c263404f800a002c02784b30962376414d8357074e195c4628390809f14ec09280a90aa2383a016c005001614ec09b92b918fa00b42ac8495021a4e548b090b3040e1acc35d86b721be19f43bd8129024a33ac02783c11b0d04a60058005026e081401692b918fa12c416e8d6f19be0cb46bc410d801600141b2402d8412347a005c555087e002c0028135005a0e9c002838f0f6a22f2016c00b074e0014295802d021a3b3446182050aae099c21b88be821b10fc1d3800b02da0e3c086402d801600b40e3802d0016001409f8135005a04fc005812902d904fe045840282530814086c00501cf3294057c279020e45e4053898a805b002c0b683a7000a00b420288c300460e3c95488730be60b1c0a88278805b0e9c00580050a5602bc20593950cae18a4133874b168e00b476682cd020e45e46e140af871e3642005c3a7000a1554005838f07260b6407380af0b5216b40f88bdb0cc60d6c47340e780160e9c2aa852b071e039c10982a50bae195c15a800515ce04341d282b10846247c00286630182385c00f931c821b2b9c1b4912f062e03c2073c3a70a56002c1c783f304ce0b6416a81f1051902be00585550cae17b204ec2f30e161a245f3869b21e607ea005c00b021a039c1d380af07264e5410f809d062e)) (q (ReplayFast.packedGroup 6 0x2c6934917f04de45d2057c255000d02b628a91be8157136c042400180020cda054c00105cd027e000831c813b000418d409b80020bba04bc001067502460008330808300040204069800201a2045c00103bd02260008590810f000408b408580023ad2041c001018d0206000818480ff00040a640798002342a038c001195101be000828680cf0004355406580022092031c001150d015e000824c80ab000432c405380022892028c00114e9013e0008ac0809b000410640498002080201cc001134100de0008a98806b0004549402f8002297a016c001151900660008ada80270004450400f800225aa006c0011535001e0008054800b0524000c555002601ac003826701a6000400680051c7603b4229839f0ebe1a1c06e90bb017204b44df4001802601ac0078001000a0e0401a401384ce001c00080191d9a00e485c80128033001c0068357005a162c71d83a9057622ec2fe85890e6d003e00c800f000e0034133858b005e42e41138225161e03c2017c007001a03b41d48e3b000a0e7c00081351b720284052835703d6114c3ac873301b60c341bf802f00de00dc8f0932a806f193429d8301006e3c9c7658f290b8213640fb808107c500de180864d000a0dd429d87f703fe429c08a85c107c500be00283750a76346c0dd8d9a8033003c0038001001a0014035826701a638ec076926f0ff2114c1ab875f073e193434388b31b620372007c001001a019c0038267006e003c01c802e801f153c2ab8005073e00041c380db0dd2089c1128145168e11b423b800f003207540284039a5ba3b32017c54f0aae000401b800d06ae08446d38589174240440bb8fe0800f0004017800d081a397c5018039000e00dc74240398002001c002816f0002003403385b9009204aa017c007000200340028067073e29ba003c04f001a00141cf8007009a100c9814007805e001c1338052800f0014003802f0002013c8ca83a307020e142ab857d035e099c136805b0542169c006800506ea473c602846d084210a420189dd10b233e411e8836805f00e4003804f001a00141c2802e809f001c000800502de00042dc835100ca2cc200fc4031955001e00f8001000a001c44d839f0ff20132003c01f04ce001c000919501ee04ec58c800d0646169c136800506ea14ec1cf838701360a2c14481bd009e067c1b982c109e6216435f8086809f12a40028557070e00341ba836304d209ec50b8100800f00048ca813b1632169c136800518d2046c598889b00b6279c00382eb01a2069201cc00102de001200fc01f000e00e4026c00d000231a41ab853b04ce034c89383f5009a45e44ab8983046e20ac4179204809b0b2450089e11316270c1748525010500e600f8007001a0d5c105826701a6449c1fa8039140227b44e18c2f0db2076c384934a8073252c8bc80fa803f04d4000c28f000a003400f82db0072013c0bf800106fe00141ba853b07b641e47cb8dc71e2100061a5800d003e0b6c0278179000a00e401f81e1081e20d4022927702fe0a3c1428291070a00041ed804d1cd63abc713800500720e147e88c9d1e51000600283750a76037c887877921be05ac9ba800100ad013e133828f050a0a44002801f00720dd429d90b30aae0e141bf8555009a39ac027806300e20c0488784f501261de435f90df02d6103c2318e3f1dbe3cac10c8eca80e342cc789800506ea14ec6e38f9880c700141ba853b00ae37246e38de080af00141ba853b09ea1afc6e6404f851e42cc0028039070a0dfc026800500720e1414790b3001a0ad41ba82d71e5208fc016404da14e3c9c00283750a76371c35f84f51f3500e601c800d003e0b6c15a800508720e1c1338555005a08cc13685a7033e015a01cc0d3001a007c16d8291056a0a1414782670aaa155c2a784a9005a00e41558583056628fc53e80b1150100e600f82b5001a00140108089080605f471183cd084e12d40cd402d86ae041c1088da707a204cc2c4830713d9007e2aa8005073e0b4c44f82b5001a0dd401c936f003e013c02680f106fe1034016404d870a234c1a94039913e0034002839f05a60a142aa83110816231c0a38bda806f01ac0028375073e00e2017c40317b5009e466827c802700141ba853b005e217a006c007004e4dbc00985550cae00141ba853b001a099c1c88293006e01349378225001e47fc42f404d85163a8c30d400d8a9e003400982b505b2013c14780370cae009c0f882d5054a16d4133828d08c61084026404f80f601f40988be703b10136002837505ad009e2aa800d004e01340a0840f2602037c00586dd1d9a16ec00283750a760a141478037109202448868dc70ef21dfc3be8d0d21be19f43c19375259649fc468807b06fe03aa026c0270026153c32b91950b4e16d40ba81d707f9009e009800d0a9e15540038657000a178c13e85cf1d9a049c04f826d0426055c13e860304c9004e0068555004e0edc2aa801316a2009e2aa801b000a15542a780270702169c8ca865711b6344c8a4843907a610cc0df81c92749009e00685550a9e195c013804d11b64522026c74b057a1bac3fc40278aaa006e46d85f28027004c0028555070a003413383091b21004e46d85550a9e001c18586570be645240f784a7097201c2006c5550a9e0fd400d8007009e00141c2800d232a01340098d1302c1) (ReplayFast.packedGroup 6 0x344d2802915222a0c024896f005a2a241fd87d323860c8475184f92172351453c402d8ebe1e243ac874d0fda137c2b8400f8026005c03280d308b21d7c34380e1006e01b43ad86a10eb21be4007802d133a225444b92030156029401a8a5a801f00dc00b806501c2003c069845900721d7c343800506ea00bc055400f802e019406984590eb61a843ac874d003e48cc1d9800f07f600c48d18a590f920f7c8bf403181a6005c03280e10026116401b87590e9a48cc00f83b3001e0fec03187570ebe1e243438a7b077e01ec445806d21762a7c05280732581003e00b806501a611643ac874d0eae0c0401b801f0b76003c0448967111600c4815400f802e019406984590eb21d343ab834b006e1d7c343873301c20124007920300a225944a788c5064204f43a1405191661e3c208404980ee13b4272809c806f005c03280d3002611643ad86a10eb21d3400f8191030207049198195076608a40d383fb0a920332017c4df1a0a145428c84510ebe1e242b8875d0e4601ec5f08349036202d420a920d21ce4382009c0e1002601ec0174035903645fc3e092690b32040a017c013002e019407080490322137c03e80d303821164682802f0eba1d643ad851b0e461be4350823100fe0c8411a83410f9245fc0469268805301940068191242e28a2009c007002e019401b88b303d6004c07084590ebe1a1c3c480dd016600e44cc84df0e8614dc0148321006a065a01bc1c10027005c03280e1049e004c0248191248a1d7c3c484df172a391c190807f046100be0c8804909e2005a009c01700ca22cc12780e108b2035c3af81970d0e037405c8013001a29e4514835d118a0c8426f8b948027093c00b806508b21d7c34380dd017203843ae8723006e004c26f8343018e014a009c0e105fa137c00b8013240a00ba01bc01700ca093c22c875f0d0e037405c88b3006e015c12784590ebe1a1c06e80b301ae065c0478321172900de2898cf100a214dc0294035811e015a00bc01f133e038401a84df033a01ec1278a970c8a02ec53993531446021c02a803701ee005c00d4055833a2a5c01a8645049e01c419088c500fe0d2c54581b70eae1d443a987470d0e1e2406e90cd036a188402a89690fa637b45424071833a2a5c1278035068e1c7c39387230e8a1a2c34e878701ba43340da862107d62a14200896900ab04640794037933e007c0ce8a9701c2093c01a8645017629cc9a98a230a6e01ec26f857f006e09f42fc805506420d1c294872080ab00dc00f85970b2a267c0ce8a9701c2093c01a8645017629cc9a98a230a6e033c26f807b01fe065c0f9807f090500de2bf899f033a2a5c0708035049e19149a98a23006e020404881d3195500de0ce8a9701c200d4322807b09be0c8452e85fd0c1e481c3d840298a86141c0c88be91349007e00f919500e2085409e868e803f028403880e101a6007c54a80370052229c4d1865126a602ec547807b144e29dc8498be1153e36b42278be90a6e033c3ae80b7016a029430e872301fa09641a5807301460e741dd90df06421c443c58344803f034c050807101c201ec02a899f003e0c8405682d314ba00d403d83470e3e1c9c39186f90e8a1a2c3c380dd24f215c40da862107d62a14883826f05c102b6190803500e2038452087250181007e02a80e101a602848938035017629cc9a98a23133e01c410a88c506960354002809101022a2c1ba801f1482295c2d1807b01821d243d187a50f421a2438086c90f1203643ab824b015a49e200fc2d306a2007a02ac0a101c2449c3f5832100aa00e406d8053017206ca06dc05700fe2314017802d069617fa02ac21501c21fac190807b08aa1d743918e29061a00141ba805701a601c45f08cd526b602cc289857f073a0e0402a8d991956169c45b80db1a0102860cc8049033a038406984570eb21d6c3af86a10f261e24723823503820124328823901420642080c9ff08d503fe28381fc81f744a47c540f7800e09542d540e193e627b404280e10b7601c411b88dd26b5038611b80e1127e275c4c1819313d204642a486a30d4a1a6434380f383c616849d340e186ae08dc4f989ed1306021432892630eb61a843ac86f903d60b644eb926922fe03843e440ed852239fa022c5bb008903ae03f819e81d3015c262800481cf351402b40e3a07235ac8248e89110e413206dc43d0f99035602b835d000903461ba8004819b07648bc81a8819745240e98888814317f405091ab24261f043df859f0b3a1b4a050c6f90ca246ac2fe9269242603543e0860b228e157c07f40318a0e140428291890eb61e4c35087590e9a1ccc93883ad0bf648cc3ab8031022602848a3845b0aba1e4486f873b0d62196c05183c7065213e2063c32100fd01b603680e88183168c15f84dd0b9102ae03d80d8808f340c6b483e11b41011627080aa8053066445588a7006e103c54a81ed0ca22a744d192450eb21d6c37c86a10f262a04014825514c21f0440d85fd023a040c170917f09ee314455185050c1e0294079838b0d9e1b342c284a314ee1b843b480451a8a032c25583e6805300dc513851b153a066454a89a3248a1d6488f8319114e22ac281802901421d7c3c4865124da02e412d84f7031e141412e804724a21be453082e301a902be0578aa2817f3afc42382de817b456c23a823d0699))) (q (q (ReplayFast.packedGroup 6 0x2a8c2af86cf0f06163c02c8b751a59001600082b50009004e0668251014e24dc8bc89388013011401a4005804e090a000c0010009000e01c802e800300741ba8001000e095401080090052074c51b818b22021acc86d801b08d6000c00382550012074c14a80670052003c0068001004a009c1b682c3056e004c6f9915d220e0062009c00d0002009c1b68011858600440098404804b000c14a800700023a8c07390b90fa645740408164801300041568009004a0db2010c00d010a194c06982f922f21c2c381870513c2262c50a86a70df21e4c016401d803a00a4298818b000228dc5c6800704aa0ad41ba828f0daa440401780170d661aec01090db0e2e124c019401d803a000401ac00704aa003c16c802f002e16aa00ec007056a000414782912166031488086b321b6007401b806107da003c16c802f1c4600d201bc255000221f44258aa30a410076000828f21660a4406291010d6e1dec003825506ea00dc00780a9005e2dd41bf8d9b0c6a137c00e4037801e02a4013c017005d0076886910f1a750026000823d047635048948d9e800700240148285000e095400e8003004a09bc013402580020ab411f901322523e0200ec009050a0a2c0038025003a42e400f401d8012001c142828b004a0984144827f0502003c111800d005218a43a580d30c820be43838723005218a4000830d006e25b400e4037805e08f411d8348804b0034004802904de00042bb802f10a218e4107895507520aec3b988ba803b024402b800511460d8400e8315004900d6044815f010d009e2a2800c80130a241458285000200240c3818b004e042c00386b304aa436c01a801700020264068846a806b00040c38017006733746b58aa31a6d009e0008009030e00ba004c0090316042c35986bb21b61c5c00d800506ea1f840078027002e08ec20087fc804f00041ba87e106da33f411e803d008d006e00d823b1bd23f940578f7a8037000466e8d6b015e34da004c00500020dd4004801b01d2313460a880a8037000401d818b216e1acc86d90451bfe02bc7c4400986ea000401d818b216e1adc3bd86bb0e2e1acc86f801b00121f841c0803d19fa0dac433802700be147c0e783e120e5009e43481cf07c24262004c375000200ec0c590b70d6e1dec35990df00360e0401e80570712062c0008035006600dc0048026807b15ec8e183ab00fe001a004c1550012219c19690310f32409a01bcde900be3f6a01ac001209a3f947448e031ad640bc0aa809306aa1e6420791c32071006e25480010086006c01a800500020dd42bc80f9006e03ba01ac33f01a200042bc8cfd021e0e5c1f68839182a218200dc00101ca1acc86f801b209641247008d691fc63a1c0aa90430f3240dc08791c3072e103c20b83ed02d605a200dc005003603a400080f08037006c00080351bd201d40d5832d1fb500d6000801b0952010c02b8035006f043c2bd91c3072e032406183ed011d00d6000821701ca1acc86f86b70ef60dd41c08033006a219c19690311d02221c813403586ea085c000838100ae0e24019802700130c1400480f50146409a019ccdd00be358200dc00110823f9407183ed09d500062a080010036003c015c173007a001a000c0450002001200dc01b005d009e6d5805f1d0100062a0801b00ae000402d802f0442054c02b80270b4e0034003800f123e00ac1458ea321721eec8bc807f069604e2015c6290e6a228c04d801c804f00bc0078023807e27440bd806880371504022801b004646540bd817500d6011400d80330b4e09b400380350056016c0a9825f04420b040cf802719f6107c670402788d6003c0258027021100ae022800704aa144401583fe8037169c0038045006a465411e822f001e00f400d8401006e0e5c024850f02010126003801b001e465420085a704da097c33880eb0581006e8ca8045000e003c01e823d0b4e00d4724801b109a1654131805b06b218ac14591dd21721f4c03f800501020f641ba80bd1a0100f601e81750fd20f7418f801b09020ae201bc255006d01168ca803985b2003a01bd04901f6380201ac029061a4654035889b000e095401a8033013e003a01ac2b509f61434015d129005500c61798bf5011500be017800d006228544c5803506ae433c5024035805e00c450a800d131627840c982cb010d00c600681e5010a00d40188729236d00d6574800c8063079c0e6402f801a45e44a34013801a0b0c0098441220e25841378773127100b62fe80b10afe451a015c2df017e08f41178f38805301e400fc091000d00664ac91e11269003e007800d00320b145f3800f01a6001c00c800d058a025400f885b0099007e00680d3058a02543858689224e011403d880508f60924059820b1a8a098c02785751355006600680d3001e01140428019003e18846828bcd1315007e006804501a6449c17c87070f3a170a00cc00f042a15fc042800704aa449c00680d3008a00ac17c80df0e161c0c38486a70df21e2493c851722f2262c4218a1513c2160490086d32355005e03d807d0199003e003800f00260062007c00f04aa039c1ab800d09b6082c009822b136601ec53391b900562f34383870b0c3a1b1c34484b7048e44a40554013a2f20032007c00d03da07a4115400d806e005c03280d3002611643af86870eb21ccc00f80e1001e) (ReplayFast.packedGroup 3 0xc0068007005208540e9801b0802001404b401b800e000c2a08186800f0034001800f000e1004019801f004e169c1cb803522f2008404340078062061c2f9884d00460a2c00e8ea3217200b2001c039000600bc00684cf056a48ec17987070d8e006c10580e7000d00de34b8006802b005400340358102001a019c061000d00c6724800680030004601402d80022162013c0010c2900960008ba4804300048ad401d84c6001a00dc0010489002e00082468013000466b400580020bc414a4003801216d40018001000e095400682b5050a0a3c14880ed00621c1c3638039001e16ec002820b26021b744248d0d0016)) (q (ReplayFast.packedGroup 2 0x82c04d805705f2228c38382650d8e17cc267800a800b0004017800d0006005c008805c8003001400780010a8200aa000c0050242003c0918083000e019c00681d30082000c1448ea30036100408291790066021c01a8000803717c401290b90039001e00780050082009c14480e90356015c751806e800b) (ReplayFast.packedGroup 1 0x3c0068001005e4654001801700ba0adc1618005002a032c00490f500321d2c01b80130c82))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27833 : (runProg 6 (evenMask 217) (s27833,get4 s27833 0) p27833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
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
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [18, 53] [30] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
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
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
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
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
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
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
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
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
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
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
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
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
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
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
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
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h44 h46 h84 h86 h88 h90 h94 h100 h104 h106 h112
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27833 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4106 u112 112),(R Z7674 u46 46),(R u1 Z4 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R Z5288 u84 84) u112 112),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2278,(R Z6310 u85 85),Z2278,Z2278⟩,⟨(R u127 Z3162 127),(R Z6998 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z172,(R Z4506 u93 93),(R Z7814 u46 46),Z172⟩,⟨(R u90 Z1265 90),(R (R Z5736 u96 96) u106 106),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 Z2535 113),(R Z6611 u44 44),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3392,Z7129,Z3392,Z3392⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4780 u84 84) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5968,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2755,(R Z6744 u46 46),Z2755,Z2755⟩,⟨Z3613,(R Z7254 u82 82),Z3613,Z3613⟩⟩,⟨⟨Z612,(R (R Z5060 u78 78) u84 84),Z612,Z612⟩,⟨(R u104 Z1952 104),Z6139,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2966,(R Z6859 u46 46),Z2966,Z2966⟩,⟨Z3817,(R Z7431 u85 85),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4187 u78 78) u126 126),Z7738,(R u65 Z28 65)⟩,⟨Z941,(R (R Z5457 u96 96) u106 106),Z941,Z941⟩,⟨Z2331,Z6454,Z2331,Z2331⟩,⟨(R u63 Z3241 63),(R (R (R Z7029 u44 44) u70 70) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z249,(R Z4541 u96 96),(R (R Z7846 u44 44) u118 118),Z249⟩,⟨Z1366,(R Z5792 u112 112),Z1366,Z1366⟩,⟨(R u49 Z2551 49),(R Z6666 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3452,Z7151,Z3452,Z3452⟩⟩,⟨⟨(R u90 Z488 90),(R Z4872 u112 112),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1765,(R Z6016 u46 46),Z1765,Z1765⟩,⟨(R u63 Z2823 63),(R Z6763 u82 82),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3653,(R (R Z7284 u44 44) u82 82),Z3653,Z3653⟩⟩,⟨⟨Z676,(R (R Z5145 u78 78) u96 96),Z676,Z676⟩,⟨(R u104 Z2060 104),(R Z6194 u82 82),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u63 Z3024 63),Z6882,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3862,(R (R (R Z7481 u44 44) u85 85) u118 118),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4238 u84 84) u112 112),(R Z7762 u44 44),(R u65 Z70 65)⟩,⟨Z990,(R (R Z5604 u96 96) u112 112),Z990,Z990⟩,⟨Z2401,Z6539,Z2401,Z2401⟩,⟨Z3264,(R Z7050 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z320 15),(R Z4636 u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1404,(R Z5832 u112 112),Z1404,Z1404⟩,⟨(R u113 Z2624 113),(R (R Z6696 u46 46) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3500,(R Z7175 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z551 79),(R Z4928 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R u36 Z1839 36) u40 40) u44 44),(R Z6050 u70 70),(R (R (R u36 Z1839 36) u40 40) u44 44),(R (R (R u36 Z1839 36) u40 40) u44 44)⟩,⟨(R Z2880 u40 40),(R Z6790 u85 85),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3706,Z7333,Z3706,Z3706⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5215 u84 84) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2102,(R (R Z6225 u82 82) u118 118),Z2102,Z2102⟩,⟨Z3086,(R (R Z6904 u70 70) u82 82),Z3086,Z3086⟩,⟨Z3885,Z7609,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4422 u93 93),(R Z7790 u44 44),(R u65 Z127 65)⟩,⟨(R u88 Z1162 88),(R (R Z5661 u93 93) u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u49 Z2514 49),Z6571,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3321,(R Z7081 u85 85),Z3321,Z3321⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4720 u112 112) u126 126),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1470 u30 30),Z5875,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u36 Z2667 36),(R Z6723 u70 70),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3555,(R Z7224 u82 82),Z3555,Z3555⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4998 u93 93) u112 112),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1901,(R (R Z6087 u46 46) u70 70),Z1901,Z1901⟩,⟨(R u49 Z2926 49),Z6840,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3762,Z7374,Z3762,Z3762⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5254 u84 84) u93 93) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2156,Z6262,Z2156,Z2156⟩,⟨Z3112,(R (R Z6938 u70 70) u85 85),Z3112,Z3112⟩,⟨(R Z4024 u106 106),(R Z7648 u46 46),(R Z4024 u106 106),(R Z4024 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4118 u126 126),(R (R Z7680 u44 44) u118 118),(R u1 Z12 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z5296 u84 84) u106 106),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R (R Z2292 u100 100) u106 106),(R (R Z6330 u44 44) u85 85),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨Z3188,(R (R Z7005 u46 46) u70 70),Z3188,Z3188⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z4524 u96 96),(R Z7834 u44 44),(R (R Z191 u84 84) u100 100)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R Z5742 u96 96) u126 126),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u113 Z2539 113),Z6618,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3397,(R Z7135 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u65 Z447 65),(R Z4827 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5990,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2775 u22 22),(R Z6748 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3617,(R (R Z7261 u46 46) u82 82),Z3617,Z3617⟩⟩,⟨⟨Z616,(R (R Z5067 u78 78) u84 84),Z616,Z616⟩,⟨Z1977,(R Z6154 u46 46),Z1977,Z1977⟩,⟨Z2977,(R Z6869 u44 44),Z2977,Z2977⟩,⟨Z3829,(R (R Z7449 u46 46) u85 85),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4208 u84 84) u93 93),(R Z7743 u44 44),(R u1 Z36 1)⟩,⟨(R Z966 u84 84),(R (R Z5463 u96 96) u126 126),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2341,Z6462,Z2341,Z2341⟩,⟨(R u127 Z3248 127),(R (R Z7033 u46 46) u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4546 u96 96),(R Z7850 u46 46),(R Z268 u22 22)⟩,⟨Z1382,(R Z5799 u106 106),Z1382,Z1382⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z6676 u44 44) u46 46),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3458,(R Z7161 u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z513 15),(R Z4894 u112 112),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1785,(R Z6024 u118 118),Z1785,Z1785⟩,⟨(R u127 Z2837 127),Z6770,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3661,(R (R (R Z7288 u46 46) u82 82) u118 118),Z3661,Z3661⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5161 u78 78) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R u104 (R Z2078 u100 100) 104) u112 112),(R Z6200 u82 82),(R (R u104 (R Z2078 u100 100) 104) u112 112),(R (R u104 (R Z2078 u100 100) 104) u112 112)⟩,⟨(R u127 Z3045 127),(R Z6889 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3868,(R Z7573 u44 44),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4244 u84 84),(R Z7766 u118 118),(R u1 Z92 1)⟩,⟨(R Z995 u24 24),Z5623,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6548,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3268 63),Z7055,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4660 u106 106) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1414,(R (R Z5843 u106 106) u112 112),Z1414,Z1414⟩,⟨(R u113 Z2635 113),(R Z6702 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3515,(R (R Z7183 u44 44) u82 82),Z3515,Z3515⟩⟩,⟨⟨Z562,(R Z4934 u84 84),Z562,Z562⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R Z6062 u70 70),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6814 u46 46),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3721,(R Z7339 u46 46),Z3721,Z3721⟩⟩,⟨⟨(R u79 Z747 79),(R Z5238 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2108,(R Z6231 u82 82),Z2108,Z2108⟩,⟨(R Z3096 u44 44),(R (R Z6909 u70 70) u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩,⟨(R Z3931 u96 96),(R (R Z7623 u44 44) u46 46),(R Z3931 u96 96),(R Z3931 u96 96)⟩⟩⟩,⟨⟨⟨Z139,(R Z4442 u106 106),(R Z7794 u118 118),Z139⟩,⟨(R u88 Z1218 88),(R (R Z5718 u96 96) u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u49 Z2521 49),(R Z6584 u44 44),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3326,Z7104,Z3326,Z3326⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4734 u84 84),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5918,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2695 u84 84),(R (R Z6729 u70 70) u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3572,(R Z7229 u82 82),Z3572,Z3572⟩⟩,⟨⟨Z600,(R (R Z5008 u96 96) u112 112),Z600,Z600⟩,⟨Z1912,(R (R Z6094 u70 70) u118 118),Z1912,Z1912⟩,⟨(R u49 Z2932 49),Z6845,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3767,(R (R Z7390 u44 44) u118 118),Z3767,Z3767⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5261 u84 84) u96 96) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2212 u44 44),(R Z6276 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3116,(R Z6972 u70 70),Z3116,Z3116⟩,⟨Z4042,Z7652,Z4042,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4147 u78 78) u96 96),(R Z7684 u46 46),(R u65 Z20 65)⟩,⟨Z926,(R (R Z5307 u84 84) u112 112),Z926,Z926⟩,⟨Z2312,Z6410,Z2312,Z2312⟩,⟨(R (R Z3201 u30 30) u46 46),(R (R Z7011 u44 44) u70 70),(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4530 u96 96),(R (R Z7838 u46 46) u118 118),(R u1 Z200 1)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R (R Z5746 u96 96) u126 126),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u49 Z2543 49),Z6626,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3418,(R Z7141 u46 46),Z3418,Z3418⟩⟩,⟨⟨Z459,(R (R Z4852 u96 96) u106 106),Z459,Z459⟩,⟨(R u36 Z1726 36),Z5996,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2779 u22 22),(R Z6754 u82 82),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3632,(R (R Z7267 u44 44) u82 82),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z5116 u78 78) u96 96),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u104 Z2006 104),(R Z6162 u118 118),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z2990 u26 26),(R (R Z6874 u44 44) u46 46),(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3842,(R Z7458 u85 85),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4212 u84 84) u96 96),Z7747,(R u1 Z40 1)⟩,⟨Z973,(R Z5491 u106 106),Z973,Z973⟩,⟨Z2345,(R Z6477 u46 46),Z2345,Z2345⟩,⟨(R u127 Z3252 127),(R (R Z7038 u82 82) u85 85),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z4552 u96 96) u126 126),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1392,(R Z5807 u112 112),Z1392,Z1392⟩,⟨(R u49 Z2597 49),(R (R Z6684 u44 44) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3465,(R Z7166 u44 44),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4904 u78 78) u84 84),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R Z1813 u100 100),(R Z6030 u70 70),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2847 127),(R Z6777 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3670,(R (R Z7292 u82 82) u118 118),Z3670,Z3670⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5187 u78 78) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R u104 (R Z2082 u100 100) 104) u112 112),(R (R Z6214 u44 44) u82 82),(R (R u104 (R Z2082 u100 100) 104) u112 112),(R (R u104 (R Z2082 u100 100) 104) u112 112)⟩,⟨(R u127 Z3056 127),(R Z6895 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3876,(R Z7593 u46 46),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4326 u96 96),(R Z7772 u46 46),(R u1 Z103 1)⟩,⟨(R Z1046 u22 22),(R Z5636 u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R Z6556 u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R u63 Z3272 63),(R Z7063 u44 44),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z349,(R (R Z4672 u106 106) u126 126),Z349,Z349⟩,⟨(R Z1420 u26 26),(R Z5850 u106 106),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u36 Z2653 36),(R Z6710 u118 118),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3524,(R Z7187 u82 82),Z3524,Z3524⟩⟩,⟨⟨Z576,(R Z4959 u106 106),Z576,Z576⟩,⟨Z1885,(R Z6068 u70 70),Z1885,Z1885⟩,⟨(R u104 Z2902 104),Z6820,(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3737,Z7353,Z3737,Z3737⟩⟩,⟨⟨(R u79 Z751 79),(R Z5244 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2130 u106 106),Z6244,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3101,(R (R (R Z6915 u70 70) u82 82) u118 118),Z3101,Z3101⟩,⟨Z3976,(R (R Z7628 u46 46) u118 118),Z3976,Z3976⟩⟩⟩,⟨⟨⟨Z149,Z4460,Z7805,Z149⟩,⟨Z1247,(R (R Z5724 u96 96) u126 126),Z1247,Z1247⟩,⟨(R u113 Z2527 113),Z6590,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3352,Z7110,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4751 u78 78) u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5943,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6733 u85 85),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3578,(R Z7235 u82 82),Z3578,Z3578⟩⟩,⟨⟨Z604,(R Z5025 u112 112),Z604,Z604⟩,⟨Z1922,(R Z6102 u82 82),Z1922,Z1922⟩,⟨(R u113 Z2947 113),Z6850,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3774,(R Z7395 u118 118),Z3774,Z3774⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z5266 u84 84) u96 96),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z2219,Z6284,Z2219,Z2219⟩,⟨Z3120,(R (R Z6978 u46 46) u70 70),Z3120,Z3120⟩,⟨Z4064,Z7657,Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4174 u78 78) u112 112),Z7733,(R u65 Z24 65)⟩,⟨Z937,(R (R Z5312 u84 84) u126 126),Z937,Z937⟩,⟨Z2327,(R Z6434 u46 46),Z2327,Z2327⟩,⟨(R u63 Z3235 63),(R Z7024 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4537 u96 96) u112 112),(R Z7842 u118 118),(R u1 Z213 1)⟩,⟨Z1343,(R Z5750 u96 96),Z1343,Z1343⟩,⟨(R u49 Z2547 49),(R Z6658 u46 46),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3434,Z7146,Z3434,Z3434⟩⟩,⟨⟨Z472,(R Z4856 u96 96),Z472,Z472⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z6010 u44 44),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u63 Z2814 63),(R (R Z6759 u44 44) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3641,(R Z7271 u82 82),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5140 u78 78) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u104 Z2013 104),(R Z6172 u82 82),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R (R Z3012 u106 106) u126 126),(R Z6878 u46 46),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩,⟨Z3854,(R (R Z7464 u46 46) u85 85),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4227 u84 84) u106 106),(R Z7757 u118 118),(R u1 Z44 1)⟩,⟨Z980,(R Z5596 u93 93),Z980,Z980⟩,⟨(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126),(R Z6486 u118 118),(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126),(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126)⟩,⟨(R u127 Z3257 127),(R Z7045 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4601,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1400,Z5814,Z1400,Z1400⟩,⟨(R u49 Z2610 49),(R Z6691 u46 46),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3493,(R Z7170 u118 118),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4917 u78 78) u112 112),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u36 Z1821 36),(R (R Z6035 u70 70) u82 82),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2855,(R Z6784 u85 85),Z2855,Z2855⟩,⟨Z3686,(R Z7304 u85 85),Z3686,Z3686⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z5210 u84 84) u93 93),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z2089,(R (R Z6219 u46 46) u82 82),Z2089,Z2089⟩,⟨(R u127 Z3063 127),(R (R Z6899 u70 70) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3880,(R Z7601 u46 46),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4354 u112 112),(R Z7783 u46 46),(R u65 Z116 65)⟩,⟨Z1142,(R (R Z5657 u93 93) u96 96),Z1142,Z1142⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6563 u118 118),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u126 126),(R Z7070 u85 85),(R (R (R Z3316 u96 96) u112 112) u126 126),(R (R (R Z3316 u96 96) u112 112) u126 126)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4710 u112 112),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u90 Z1436 90),(R Z5864 u112 112),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u36 Z2661 36),(R Z6715 u70 70),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3540,(R (R (R Z7198 u46 46) u82 82) u85 85),Z3540,Z3540⟩⟩,⟨⟨(R Z587 u44 44),(R Z4987 u112 112),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1896,(R Z6079 u70 70),Z1896,Z1896⟩,⟨Z2912,(R Z6825 u46 46),Z2912,Z2912⟩,⟨Z3758,Z7361,Z3758,Z3758⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5250 u84 84) u93 93),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2135,Z6255,Z2135,Z2135⟩,⟨Z3108,(R Z6923 u70 70),Z3108,Z3108⟩,⟨Z4000,Z7643,Z4000,Z4000⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4470 u93 93) u96 96),(R (R Z7810 u44 44) u118 118),(R u36 Z159 36)⟩,⟨(R Z1257 u26 26),(R (R Z5731 u96 96) u126 126),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u113 Z2531 113),Z6598,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3375,Z7115,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z423 1),(R Z4771 u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5960,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2719 49),Z6739,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3589,(R Z7249 u82 82),Z3589,Z3589⟩⟩,⟨⟨Z608,(R Z5051 u112 112),Z608,Z608⟩,⟨Z1931,Z6122,Z1931,Z1931⟩,⟨(R u113 Z2956 113),(R Z6854 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3810,(R Z7422 u85 85),Z3810,Z3810⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5281 u84 84) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2236,Z6291,Z2236,Z2236⟩,⟨Z3124,(R Z6992 u70 70),Z3124,Z3124⟩,⟨(R Z4080 u96 96),(R Z7663 u46 46),(R Z4080 u96 96),(R Z4080 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4108 u112 112),Z7677,(R u1 Z5 1)⟩,⟨(R (R Z886 u22 22) u26 26),(R (R Z5292 u84 84) u106 106),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R Z6312 u85 85),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨(R u127 Z3164 127),(R (R Z6999 u70 70) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4508 u93 93),(R Z7815 u118 118),(R Z188 u84 84)⟩,⟨(R Z1287 u93 93),(R (R (R Z5737 u96 96) u106 106) u126 126),(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨(R u113 Z2536 113),(R Z6614 u46 46),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3393,(R Z7132 u44 44),Z3393,Z3393⟩⟩,⟨⟨(R u65 Z440 65),(R Z4782 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5970 u85 85),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2761,Z6745,Z2761,Z2761⟩,⟨Z3614,(R (R Z7255 u82 82) u118 118),Z3614,Z3614⟩⟩,⟨⟨Z613,(R (R (R Z5062 u78 78) u84 84) u96 96),Z613,Z613⟩,⟨Z1955,Z6147,Z1955,Z1955⟩,⟨Z2968,Z6860,Z2968,Z2968⟩,⟨Z3823,(R Z7444 u85 85),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4188 u78 78) u126 126),(R Z7739 u118 118),(R u65 Z30 65)⟩,⟨Z961,(R (R Z5460 u96 96) u112 112),Z961,Z961⟩,⟨Z2338,Z6456,Z2338,Z2338⟩,⟨(R u63 Z3242 63),(R (R Z7030 u44 44) u70 70),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z256,(R Z4542 u96 96),(R Z7847 u44 44),Z256⟩,⟨Z1369,(R Z5796 u106 106),Z1369,Z1369⟩,⟨(R u113 Z2569 113),(R Z6667 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3454,(R Z7158 u44 44),Z3454,Z3454⟩⟩,⟨⟨(R u90 Z499 90),(R Z4879 u112 112),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u36 Z1770 36),Z6018,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u63 Z2824 63),(R Z6764 u85 85),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3654,(R (R (R Z7285 u44 44) u82 82) u118 118),Z3654,Z3654⟩⟩,⟨⟨Z682,(R (R Z5146 u78 78) u96 96),Z682,Z682⟩,⟨(R u104 Z2066 104),(R Z6195 u82 82),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z3025 63),(R Z6883 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3863,(R (R Z7482 u44 44) u85 85),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R Z4239 u84 84) u112 112),(R Z7763 u46 46),(R (R Z87 u70 70) u82 82)⟩,⟨(R Z991 u24 24),(R Z5605 u96 96),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6540,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3265 63),(R (R Z7051 u82 82) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4640,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1411,(R Z5833 u112 112),Z1411,Z1411⟩,⟨(R u113 Z2632 113),(R Z6698 u46 46),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3505,(R Z7176 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z555 79),(R Z4929 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R u36 Z1840 36) u40 40) u44 44),(R Z6054 u70 70),(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R (R u36 Z1840 36) u40 40) u44 44)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6806,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3708,Z7334,Z3708,Z3708⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5218 u84 84) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2104,(R (R Z6226 u82 82) u118 118),Z2104,Z2104⟩,⟨(R Z3092 u44 44),(R (R Z6905 u70 70) u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩,⟨Z3886,Z7611,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4424 u93 93),(R Z7791 u46 46),(R u65 Z128 65)⟩,⟨(R Z1181 u85 85),(R (R (R Z5689 u93 93) u106 106) u112 112),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u49 Z2515 49),Z6572,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3323,Z7098,Z3323,Z3323⟩⟩,⟨⟨(R u104 Z386 104),Z4722,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1471 u30 30),(R Z5879 u70 70),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2669,(R (R Z6726 u44 44) u70 70),Z2669,Z2669⟩,⟨Z3559,(R (R Z7225 u82 82) u118 118),Z3559,Z3559⟩⟩,⟨⟨Z593,(R Z5003 u96 96),Z593,Z593⟩,⟨Z1905,(R (R Z6088 u46 46) u70 70),Z1905,Z1905⟩,⟨(R u49 Z2927 49),Z6842,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3763,Z7385,Z3763,Z3763⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5256 u84 84) u93 93),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6270,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3113,(R (R (R Z6942 u46 46) u70 70) u85 85),Z3113,Z3113⟩,⟨Z4026,Z7649,Z4026,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4123 u78 78) u84 84),(R Z7681 u44 44),(R u1 Z16 1)⟩,⟨Z917,(R (R (R Z5297 u84 84) u106 106) u126 126),Z917,Z917⟩,⟨(R (R Z2293 u100 100) u112 112),(R (R Z6336 u46 46) u85 85),(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨(R Z3198 u46 46),(R Z7006 u70 70),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4525 u96 96) u106 106),(R (R Z7835 u44 44) u118 118),(R (R Z192 u84 84) u100 100)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R (R Z5743 u96 96) u112 112),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u113 Z2540 113),Z6619,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3399,Z7136,Z3399,Z3399⟩⟩,⟨⟨(R u65 Z449 65),Z4836,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5991,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2776 u22 22),(R (R Z6749 u82 82) u85 85),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3618,(R Z7262 u82 82),Z3618,Z3618⟩⟩,⟨⟨Z617,(R (R (R Z5069 u78 78) u84 84) u112 112),Z617,Z617⟩,⟨(R Z2001 u40 40),(R Z6155 u46 46),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2987 u26 26),(R Z6870 u46 46),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3830,(R Z7450 u85 85),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4209 u84 84) u96 96),(R Z7744 u46 46),(R u1 Z37 1)⟩,⟨(R Z967 u84 84),(R Z5477 u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2342,Z6470,Z2342,Z2342⟩,⟨(R u127 Z3249 127),(R (R Z7034 u70 70) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4547 u96 96),(R (R Z7851 u46 46) u118 118),(R Z270 u22 22)⟩,⟨Z1388,Z5802,Z1388,Z1388⟩,⟨Z2594,(R Z6678 u44 44),Z2594,Z2594⟩,⟨Z3460,(R (R Z7163 u44 44) u46 46),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z517 15),(R Z4898 u112 112),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1791,Z6026,Z1791,Z1791⟩,⟨(R u127 Z2840 127),(R Z6774 u44 44),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3665,(R (R Z7289 u46 46) u82 82),Z3665,Z3665⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5168 u78 78) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R Z2079 u100 100) 104),(R Z6203 u82 82),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨(R u127 Z3049 127),(R Z6891 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3873,Z7577,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4250 u84 84) u126 126),Z7767,(R u1 Z100 1)⟩,⟨(R Z996 u24 24),(R Z5628 u112 112),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6551 u44 44),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3269 63),Z7056,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4664 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1415 u26 26),(R (R Z5847 u106 106) u112 112),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u113 Z2636 113),(R Z6703 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3517,(R (R Z7184 u46 46) u82 82),Z3517,Z3517⟩⟩,⟨⟨Z565,(R Z4935 u84 84),Z565,Z565⟩,⟨Z1871,(R Z6063 u70 70),Z1871,Z1871⟩,⟨(R u104 Z2891 104),Z6815,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3722,Z7340,Z3722,Z3722⟩⟩,⟨⟨(R u79 Z748 79),(R Z5239 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2109,(R Z6232 u82 82),Z2109,Z2109⟩,⟨(R Z3097 u44 44),(R (R (R Z6912 u44 44) u70 70) u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩,⟨(R Z3946 u106 106),(R (R Z7625 u44 44) u118 118),(R Z3946 u106 106),(R Z3946 u106 106)⟩⟩⟩,⟨⟨⟨Z141,(R Z4444 u106 106),Z7795,Z141⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5721 u96 96) u112 112),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u49 Z2524 49),(R Z6586 u46 46),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,Z7106,Z3327,Z3327⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4740 u96 96),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5935 u44 44),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6730 u70 70),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3574,(R Z7230 u82 82),Z3574,Z3574⟩⟩,⟨⟨Z601,(R Z5009 u96 96),Z601,Z601⟩,⟨Z1918,(R (R Z6095 u70 70) u118 118),Z1918,Z1918⟩,⟨(R u113 Z2940 113),(R Z6846 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3769,(R Z7391 u44 44),Z3769,Z3769⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5262 u84 84) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2214 u44 44),(R Z6278 u46 46),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3117,(R Z6973 u70 70),Z3117,Z3117⟩,⟨(R Z4046 u126 126),Z7654,(R Z4046 u126 126),(R Z4046 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4148 u78 78) u96 96),(R Z7685 u118 118),(R u65 Z21 65)⟩,⟨Z934,(R (R Z5308 u84 84) u112 112),Z934,Z934⟩,⟨(R Z2318 u46 46),Z6412,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3232 63),(R (R Z7012 u46 46) u70 70),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4532 u96 96),(R Z7839 u46 46),(R u1 Z201 1)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R (R Z5747 u96 96) u112 112),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u49 Z2544 49),Z6627,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3420,Z7142,Z3420,Z3420⟩⟩,⟨⟨Z460,(R Z4853 u96 96),Z460,Z460⟩,⟨Z1737,Z5999,Z1737,Z1737⟩,⟨Z2806,(R Z6755 u82 82),Z2806,Z2806⟩,⟨Z3635,(R (R Z7268 u46 46) u82 82),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5120 u78 78) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u104 Z2007 104),(R Z6163 u118 118),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2991 u26 26),(R Z6875 u44 44),(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3847,(R (R Z7459 u85 85) u118 118),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4220 u84 84),(R Z7754 u44 44),(R u1 Z41 1)⟩,⟨Z974,(R Z5504 u112 112),Z974,Z974⟩,⟨Z2347,(R Z6478 u46 46),Z2347,Z2347⟩,⟨(R u127 Z3253 127),(R Z7041 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z300,(R Z4593 u106 106),Z300,Z300⟩,⟨Z1393,(R Z5811 u112 112),Z1393,Z1393⟩,⟨(R u49 Z2598 49),(R Z6686 u44 44),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3488,(R Z7167 u46 46),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z530 15),(R Z4906 u78 78),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1814 u100 100),(R Z6031 u70 70),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2849 127),Z6778,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3680,(R Z7294 u85 85),Z3680,Z3680⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5188 u78 78) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2083,(R (R Z6215 u44 44) u82 82),Z2083,Z2083⟩,⟨(R u127 Z3057 127),(R (R Z6896 u44 44) u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3877,Z7596,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4328 u96 96),Z7773,(R u1 Z104 1)⟩,⟨(R Z1048 u22 22),(R (R Z5637 u106 106) u126 126),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),Z6558,(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨(R u63 Z3273 63),Z7065,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z353,(R Z4680 u112 112),Z353,Z353⟩,⟨(R u90 Z1423 90),(R Z5857 u112 112),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u36 Z2655 36),(R Z6711 u118 118),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3525,(R (R Z7190 u82 82) u85 85),Z3525,Z3525⟩⟩,⟨⟨Z577,(R Z4980 u96 96),Z577,Z577⟩,⟨Z1892,(R Z6070 u70 70),Z1892,Z1892⟩,⟨(R u88 Z2903 88),Z6821,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3738,Z7356,Z3738,Z3738⟩⟩,⟨⟨(R u79 Z752 79),(R Z5245 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2131 u106 106),Z6246,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3105,(R (R Z6916 u70 70) u82 82),Z3105,Z3105⟩,⟨(R Z3984 u84 84),(R Z7629 u46 46),(R Z3984 u84 84),(R Z3984 u84 84)⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4462,Z7807,(R u36 Z150 36)⟩,⟨Z1248,(R (R Z5728 u96 96) u112 112),Z1248,Z1248⟩,⟨(R u113 Z2528 113),(R Z6594 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3357,Z7112,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4757 u78 78) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5954 u70 70),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2700,Z6735,Z2700,Z2700⟩,⟨Z3582,(R (R Z7236 u82 82) u118 118),Z3582,Z3582⟩⟩,⟨⟨Z605,Z5027,Z605,Z605⟩,⟨Z1923,(R Z6103 u82 82),Z1923,Z1923⟩,⟨(R u113 Z2952 113),(R Z6851 u44 44),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3794,Z7396,Z3794,Z3794⟩⟩,⟨⟨Z811,(R (R (R Z5267 u84 84) u96 96) u126 126),Z811,Z811⟩,⟨Z2223,(R Z6285 u118 118),Z2223,Z2223⟩,⟨Z3121,(R Z6979 u70 70),Z3121,Z3121⟩,⟨Z4070,(R Z7658 u118 118),Z4070,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4176 u78 78) u112 112),Z7735,(R u65 Z25 65)⟩,⟨Z938,(R Z5436 u106 106),Z938,Z938⟩,⟨Z2328,(R Z6436 u46 46),Z2328,Z2328⟩,⟨(R u63 Z3237 63),(R Z7026 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4538 u96 96) u112 112),(R (R Z7843 u44 44) u46 46),(R u65 Z233 65)⟩,⟨Z1356,(R (R Z5751 u96 96) u126 126),Z1356,Z1356⟩,⟨(R u49 Z2548 49),(R Z6659 u46 46),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3437,(R Z7147 u44 44),Z3437,Z3437⟩⟩,⟨⟨(R Z480 u26 26),(R Z4857 u96 96),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1761 u100 100),(R Z6012 u44 44),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u63 Z2815 63),(R (R Z6760 u46 46) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3642,(R (R Z7279 u46 46) u82 82),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5141 u78 78) u96 96) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2015,(R (R Z6174 u82 82) u85 85),Z2015,Z2015⟩,⟨Z3018,(R (R Z6879 u46 46) u118 118),Z3018,Z3018⟩,⟨Z3858,(R Z7465 u85 85),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4228 u84 84) u106 106),(R (R Z7759 u44 44) u46 46),(R u1 Z45 1)⟩,⟨Z984,(R Z5599 u96 96),Z984,Z984⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),Z6534,(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,⟨(R u127 Z3258 127),(R Z7047 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4608 u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1401,(R (R Z5819 u106 106) u112 112),Z1401,Z1401⟩,⟨(R u113 Z2621 113),(R Z6692 u46 46),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3495,Z7171,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z544 79),(R Z4922 u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u36 Z1822 36),(R Z6038 u70 70),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2859,(R Z6785 u85 85),Z2859,Z2859⟩,⟨Z3697,(R Z7306 u85 85),Z3697,Z3697⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5211 u84 84) u96 96),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2090,(R (R Z6220 u46 46) u82 82),Z2090,Z2090⟩,⟨Z3071,(R Z6900 u70 70),Z3071,Z3071⟩,⟨Z3881,Z7604,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4356 u112 112),(R (R Z7787 u44 44) u46 46),(R u65 Z117 65)⟩,⟨(R Z1153 u24 24),(R (R Z5658 u93 93) u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u49 Z2509 49),Z6566,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3317,(R Z7074 u85 85),Z3317,Z3317⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4712 u112 112),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5869 u112 112),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u36 Z2664 36),(R Z6719 u70 70),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3542,(R (R Z7199 u82 82) u85 85),Z3542,Z3542⟩⟩,⟨⟨(R Z588 u44 44),Z4988,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1897,(R (R Z6082 u44 44) u70 70),Z1897,Z1897⟩,⟨(R u49 Z2914 49),Z6826,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3759,Z7367,Z3759,Z3759⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5251 u84 84) u93 93) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2144,Z6256,Z2144,Z2144⟩,⟨Z3109,(R (R Z6927 u44 44) u70 70),Z3109,Z3109⟩,⟨(R Z4006 u96 96),Z7644,(R Z4006 u96 96),(R Z4006 u96 96)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4472 u93 93) u96 96),(R Z7811 u44 44),(R u36 Z160 36)⟩,⟨(R Z1259 u26 26),(R (R Z5732 u96 96) u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2532 113),Z6599,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3376,(R Z7116 u118 118),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4773 u84 84) u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1659,(R Z5962 u82 82),Z1659,Z1659⟩,⟨(R u113 Z2738 113),Z6740,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3591,(R Z7251 u82 82),Z3591,Z3591⟩⟩,⟨⟨Z609,(R Z5052 u112 112),Z609,Z609⟩,⟨Z1934,Z6130,Z1934,Z1934⟩,⟨(R u113 Z2958 113),Z6855,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3813,(R Z7424 u85 85),Z3813,Z3813⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5282 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2238,Z6292,Z2238,Z2238⟩,⟨(R u63 Z3127 63),(R Z6995 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨Z4092,Z7664,Z4092,Z4092⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4112,(R (R Z7678 u44 44) u46 46),(R u1 Z9 1)⟩,⟨(R Z887 u22 22),(R (R (R Z5294 u84 84) u106 106) u112 112),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R (R Z2290 u100 100) u106 106) u112 112),(R Z6316 u85 85),(R (R (R Z2290 u100 100) u106 106) u112 112),(R (R (R Z2290 u100 100) u106 106) u112 112)⟩,⟨(R (R Z3175 u93 93) u126 126),(R Z7000 u70 70),(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩⟩,⟨⟨(R Z189 u100 100),(R Z4520 u96 96),Z7816,(R Z189 u100 100)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R Z5739 u96 96) u112 112),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u113 Z2537 113),(R Z6615 u46 46),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3394,(R Z7133 u46 46),Z3394,Z3394⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4783 u84 84) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5978,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2764,(R Z6746 u118 118),Z2764,Z2764⟩,⟨Z3615,(R Z7256 u82 82),Z3615,Z3615⟩⟩,⟨⟨Z614,(R (R Z5065 u78 78) u84 84),Z614,Z614⟩,⟨(R u104 Z1961 104),(R Z6150 u44 44),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2971,(R Z6861 u118 118),Z2971,Z2971⟩,⟨Z3826,(R Z7445 u85 85),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4196 u84 84),Z7740,(R u65 Z34 65)⟩,⟨(R Z964 u84 84),(R Z5461 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2339,Z6458,Z2339,Z2339⟩,⟨(R u63 Z3244 63),(R (R Z7031 u46 46) u70 70),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z258,(R Z4544 u96 96),(R (R Z7848 u44 44) u118 118),Z258⟩,⟨Z1375,(R Z5797 u106 106),Z1375,Z1375⟩,⟨(R u113 Z2570 113),(R (R Z6674 u44 44) u46 46),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3455,(R Z7159 u46 46),Z3455,Z3455⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R (R Z4885 u106 106) u112 112),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R u36 Z1774 36),(R Z6022 u118 118),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u63 Z2826 63),Z6767,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3656,(R (R Z7286 u44 44) u82 82),Z3656,Z3656⟩⟩,⟨⟨(R (R Z694 u30 30) u46 46),(R (R (R Z5147 u78 78) u96 96) u126 126),(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨(R u104 Z2072 104),(R Z6196 u82 82),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u63 Z3036 63),(R (R Z6884 u70 70) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3864,(R Z7487 u85 85),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4240 u84 84) u112 112),(R (R Z7764 u46 46) u118 118),Z88⟩,⟨(R Z992 u24 24),(R Z5606 u96 96),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6546,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3266 63),(R Z7052 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4652 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1412,(R (R Z5834 u112 112) u126 126),Z1412,Z1412⟩,⟨(R u113 Z2633 113),(R Z6699 u46 46),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3506,(R Z7178 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4930 u84 84) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R u36 Z1841 36) u40 40),(R Z6055 u70 70),(R (R u36 Z1841 36) u40 40),(R (R u36 Z1841 36) u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6810,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3716,Z7335,Z3716,Z3716⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5235 u84 84) u93 93),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2105,(R (R Z6227 u82 82) u118 118),Z2105,Z2105⟩,⟨(R Z3094 u44 44),(R (R Z6907 u70 70) u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩,⟨Z3899,Z7620,Z3899,Z3899⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4426 u96 96),(R (R Z7792 u46 46) u118 118),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5702 u93 93) u112 112),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u49 Z2516 49),Z6579,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3324,Z7099,Z3324,Z3324⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4730 u126 126),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1553,Z5890,Z1553,Z1553⟩,⟨Z2678,(R (R Z6727 u46 46) u70 70),Z2678,Z2678⟩,⟨Z3560,(R Z7226 u82 82),Z3560,Z3560⟩⟩,⟨⟨Z595,(R Z5004 u96 96),Z595,Z595⟩,⟨Z1906,(R Z6090 u70 70),Z1906,Z1906⟩,⟨(R u49 Z2929 49),(R Z6843 u44 44),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3764,Z7387,Z3764,Z3764⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5259 u84 84) u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2189,Z6272,Z2189,Z2189⟩,⟨Z3114,(R (R Z6966 u44 44) u70 70),Z3114,Z3114⟩,⟨(R Z4034 u112 112),(R Z7650 u118 118),(R Z4034 u112 112),(R Z4034 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4138 u78 78),(R Z7682 u46 46),(R u1 Z18 1)⟩,⟨Z922,(R (R Z5299 u84 84) u112 112),Z922,Z922⟩,⟨(R (R (R Z2294 u100 100) u106 106) u112 112),(R Z6338 u85 85),(R (R (R Z2294 u100 100) u106 106) u112 112),(R (R (R Z2294 u100 100) u106 106) u112 112)⟩,⟨(R Z3199 u30 30),(R (R Z7007 u70 70) u118 118),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R (R Z4526 u96 96) u106 106),(R Z7836 u44 44),(R (R Z193 u84 84) u100 100)⟩,⟨(R u90 Z1324 90),(R Z5744 u96 96),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2541,(R Z6622 u118 118),Z2541,Z2541⟩,⟨Z3412,Z7137,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4838 u93 93) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1712,Z5992,Z1712,Z1712⟩,⟨(R Z2777 u22 22),(R Z6751 u82 82),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3619,(R (R Z7263 u82 82) u118 118),Z3619,Z3619⟩⟩,⟨⟨Z618,(R (R Z5071 u78 78) u84 84),Z618,Z618⟩,⟨(R Z2002 u40 40),(R Z6156 u46 46),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2988 u26 26),Z6871,(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨Z3831,(R (R Z7451 u85 85) u118 118),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4210 u84 84) u96 96),Z7745,(R u1 Z38 1)⟩,⟨Z969,(R Z5484 u112 112),Z969,Z969⟩,⟨Z2343,(R Z6474 u44 44),Z2343,Z2343⟩,⟨(R u127 Z3250 127),(R Z7035 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4548 u96 96),(R Z7852 u118 118),(R Z271 u22 22)⟩,⟨Z1389,(R Z5803 u112 112),Z1389,Z1389⟩,⟨(R u49 Z2595 49),(R (R Z6682 u44 44) u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3462,(R Z7164 u44 44),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z518 15),(R Z4899 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1811,Z6027,Z1811,Z1811⟩,⟨(R u127 Z2841 127),(R Z6775 u46 46),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3666,(R (R Z7290 u82 82) u118 118),Z3666,Z3666⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5174 u78 78) u106 106) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R u104 Z2080 104) u112 112),(R Z6210 u82 82),(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,⟨(R u127 Z3050 127),(R Z6892 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3874,Z7591,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4251 u84 84) u126 126),(R Z7768 u118 118),(R u1 Z101 1)⟩,⟨Z1037,Z5630,Z1037,Z1037⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6552 u44 44),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3270 63),Z7058,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4666 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1416 u26 26),(R (R Z5848 u106 106) u112 112),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2645,Z6706,Z2645,Z2645⟩,⟨Z3521,(R Z7185 u82 82),Z3521,Z3521⟩⟩,⟨⟨Z567,(R (R Z4936 u84 84) u126 126),Z567,Z567⟩,⟨Z1874,(R Z6066 u70 70),Z1874,Z1874⟩,⟨(R u88 Z2892 88),Z6817,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3733,(R Z7341 u118 118),Z3733,Z3733⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5240 u84 84) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2121,(R Z6234 u85 85),Z2121,Z2121⟩,⟨Z3099,(R (R (R Z6913 u46 46) u70 70) u82 82),Z3099,Z3099⟩,⟨(R Z3947 u106 106),(R Z7626 u44 44),(R Z3947 u106 106),(R Z3947 u106 106)⟩⟩⟩,⟨⟨⟨Z147,(R Z4456 u112 112),(R Z7796 u118 118),Z147⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5722 u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u113 Z2525 113),(R Z6587 u46 46),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3328,Z7108,Z3328,Z3328⟩⟩,⟨⟨Z406,Z4742,Z406,Z406⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5938 u46 46),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6731 u82 82),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3575,(R (R Z7233 u44 44) u82 82),Z3575,Z3575⟩⟩,⟨⟨Z602,(R Z5010 u96 96),Z602,Z602⟩,⟨Z1919,(R Z6098 u70 70),Z1919,Z1919⟩,⟨(R u113 Z2943 113),Z6847,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3771,(R Z7392 u46 46),Z3771,Z3771⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5264 u84 84) u96 96) u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2217,(R Z6280 u46 46),Z2217,Z2217⟩,⟨Z3118,(R Z6974 u70 70),Z3118,Z3118⟩,⟨(R Z4050 u78 78),(R Z7655 u44 44),(R Z4050 u78 78),(R Z4050 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4162 u78 78) u106 106),Z7686,(R u65 Z22 65)⟩,⟨Z935,(R (R (R Z5309 u84 84) u112 112) u126 126),Z935,Z935⟩,⟨(R Z2319 u46 46),Z6416,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3233 63),(R Z7013 u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4533 u96 96),(R Z7840 u118 118),(R u1 Z206 1)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z5748 u96 96) u112 112),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u49 Z2545 49),(R Z6654 u44 44),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3432,(R Z7143 u118 118),Z3432,Z3432⟩⟩,⟨⟨Z466,(R Z4854 u96 96),Z466,Z466⟩,⟨Z1757,Z6007,Z1757,Z1757⟩,⟨(R u63 Z2808 63),(R Z6756 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3637,(R Z7269 u82 82),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z622 15),(R Z5125 u78 78),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u104 Z2009 104),(R Z6164 u118 118),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u90 Z2995 90),(R (R Z6876 u44 44) u118 118),(R u90 Z2995 90),(R u90 Z2995 90)⟩,⟨Z3848,(R Z7462 u85 85),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4224 u84 84),(R Z7755 u46 46),(R u1 Z42 1)⟩,⟨Z978,(R (R Z5505 u112 112) u126 126),Z978,Z978⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),(R Z6479 u46 46),(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩,⟨(R u127 Z3254 127),(R Z7043 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4596 u106 106),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1394,(R Z5812 u112 112),Z1394,Z1394⟩,⟨(R u49 Z2607 49),(R Z6687 u44 44),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3489,(R (R Z7168 u46 46) u118 118),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z531 15),(R Z4908 u78 78),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1815 u100 100),(R Z6032 u70 70),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2850 127),(R Z6781 u85 85),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3683,(R Z7295 u85 85),Z3683,Z3683⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5189 u78 78) u112 112) u126 126),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2084,(R (R Z6216 u44 44) u82 82),Z2084,Z2084⟩,⟨(R u127 Z3061 127),(R (R Z6897 u46 46) u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3878,Z7597,Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z113,Z4340,Z7775,Z113⟩,⟨Z1129,(R Z5647 u112 112),Z1129,Z1129⟩,⟨(R (R Z2477 u44 44) u46 46),Z6559,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u63 Z3274 63),(R Z7066 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z364,Z4686,Z364,Z364⟩,⟨(R u90 Z1424 90),(R (R Z5859 u112 112) u126 126),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2656,(R Z6713 u70 70),Z2656,Z2656⟩,⟨Z3536,(R (R Z7192 u82 82) u85 85),Z3536,Z3536⟩⟩,⟨⟨Z579,Z4982,Z579,Z579⟩,⟨Z1893,(R Z6071 u70 70),Z1893,Z1893⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6823,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3739,(R Z7357 u44 44),Z3739,Z3739⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5246 u84 84) u126 126),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2133 u106 106),Z6248,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3106,(R Z6919 u70 70),Z3106,Z3106⟩,⟨Z3992,Z7631,Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),(R Z4466 u126 126),(R (R Z7808 u44 44) u46 46),(R u36 Z154 36)⟩,⟨Z1254,(R Z5729 u96 96),Z1254,Z1254⟩,⟨(R u113 Z2529 113),(R Z6595 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3372,(R Z7113 u44 44),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4764 u78 78) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5955 u70 70),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2706 49),Z6736,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3583,(R Z7237 u82 82),Z3583,Z3583⟩⟩,⟨⟨Z606,(R Z5032 u112 112),Z606,Z606⟩,⟨Z1924,Z6106,Z1924,Z1924⟩,⟨(R u113 Z2953 113),(R Z6852 u46 46),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3795,(R Z7397 u118 118),Z3795,Z3795⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5278 u84 84) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2224,(R Z6286 u118 118),Z2224,Z2224⟩,⟨Z3122,(R (R Z6980 u70 70) u118 118),Z3122,Z3122⟩,⟨Z4072,Z7659,Z4072,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4182 u78 78),(R Z7736 u44 44),(R u65 Z26 65)⟩,⟨Z939,(R (R Z5443 u93 93) u96 96),Z939,Z939⟩,⟨Z2329,Z6438,Z2329,Z2329⟩,⟨(R u63 Z3238 63),(R (R (R Z7027 u44 44) u46 46) u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4539 u96 96) u112 112),(R (R (R Z7844 u44 44) u46 46) u118 118),(R u65 Z238 65)⟩,⟨Z1362,(R (R Z5752 u96 96) u126 126),Z1362,Z1362⟩,⟨(R u49 Z2549 49),(R Z6660 u46 46),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3439,(R Z7148 u46 46),Z3439,Z3439⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4858 u96 96) u126 126),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z6014 u46 46),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u63 Z2820 63),(R Z6761 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3649,(R Z7282 u82 82),Z3649,Z3649⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5143 u78 78) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2029,(R Z6182 u82 82),Z2029,Z2029⟩,⟨(R u63 Z3019 63),(R Z6880 u46 46),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3860,(R (R Z7466 u85 85) u118 118),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4232 u84 84),(R Z7760 u44 44),(R u65 Z63 65)⟩,⟨Z985,(R Z5600 u96 96),Z985,Z985⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),Z6535,(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨(R u127 Z3259 127),(R (R Z7048 u44 44) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4620 u126 126),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1402,(R Z5824 u112 112),Z1402,Z1402⟩,⟨(R u113 Z2622 113),(R (R Z6694 u46 46) u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3496,(R Z7172 u118 118),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z545 79),(R Z4924 u84 84),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u36 Z1828 36),(R Z6040 u70 70),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2860,(R (R Z6788 u44 44) u85 85),Z2860,Z2860⟩,⟨Z3703,(R Z7330 u118 118),Z3703,Z3703⟩⟩,⟨⟨(R u15 Z741 15),(R Z5213 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2095,(R Z6222 u82 82),Z2095,Z2095⟩,⟨Z3073,(R (R Z6901 u70 70) u82 82),Z3073,Z3073⟩,⟨Z3882,Z7606,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4360,(R Z7788 u44 44),(R u65 Z118 65)⟩,⟨(R Z1154 u24 24),(R (R (R Z5659 u93 93) u96 96) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u49 Z2510 49),Z6567,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3318,(R (R Z7077 u44 44) u85 85),Z3318,Z3318⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4714 u112 112),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1464,(R (R Z5870 u112 112) u126 126),Z1464,Z1464⟩,⟨Z2665,(R Z6721 u70 70),Z2665,Z2665⟩,⟨Z3543,(R (R (R Z7200 u82 82) u85 85) u118 118),Z3543,Z3543⟩⟩,⟨⟨(R Z589 u44 44),Z4989,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1899,(R (R Z6083 u44 44) u70 70),Z1899,Z1899⟩,⟨(R u49 Z2920 49),(R Z6827 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3760,(R Z7368 u118 118),Z3760,Z3760⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5252 u84 84) u93 93),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2145,Z6258,Z2145,Z2145⟩,⟨Z3110,(R Z6929 u70 70),Z3110,Z3110⟩,⟨(R Z4007 u96 96),Z7646,(R Z4007 u96 96),(R Z4007 u96 96)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4486 u93 93) u106 106),(R Z7812 u46 46),(R u36 Z161 36)⟩,⟨(R Z1260 u26 26),(R (R (R Z5734 u96 96) u106 106) u112 112),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2533 113),Z6600,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3378,Z7117,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z426 1),(R Z4775 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5964 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2743 113),Z6742,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3595,(R (R Z7252 u44 44) u82 82),Z3595,Z3595⟩⟩,⟨⟨Z610,(R (R Z5053 u112 112) u126 126),Z610,Z610⟩,⟨Z1943,Z6132,Z1943,Z1943⟩,⟨Z2961,Z6857,Z2961,Z2961⟩,⟨Z3814,(R Z7426 u85 85),Z3814,Z3814⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5283 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2240,(R Z6298 u85 85),Z2240,Z2240⟩,⟨(R u63 Z3128 63),(R (R Z6996 u44 44) u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨Z4098,(R Z7665 u118 118),Z4098,Z4098⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4114,(R Z7679 u44 44),(R u1 Z11 1)⟩,⟨(R Z888 u26 26),(R (R Z5295 u84 84) u106 106),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z6318 u85 85),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3182,(R (R Z7004 u44 44) u70 70),Z3182,Z3182⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4522 u96 96),(R (R Z7833 u44 44) u46 46),(R (R Z190 u84 84) u100 100)⟩,⟨(R u90 Z1318 90),(R Z5740 u96 96),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u113 Z2538 113),(R Z6616 u46 46),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3395,Z7134,Z3395,Z3395⟩⟩,⟨⟨(R u65 Z446 65),(R Z4802 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5982,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2767,Z6747,Z2767,Z2767⟩,⟨Z3616,(R (R Z7260 u44 44) u82 82),Z3616,Z3616⟩⟩,⟨⟨Z615,(R (R (R Z5066 u78 78) u84 84) u106 106),Z615,Z615⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z6151 u44 44),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨Z2976,Z6862,Z2976,Z2976⟩,⟨Z3828,(R (R Z7448 u44 44) u85 85),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z35,(R Z4204 u84 84),Z7742,Z35⟩,⟨(R Z965 u84 84),(R Z5462 u96 96),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2340,Z6460,Z2340,Z2340⟩,⟨(R u63 Z3247 63),(R (R (R Z7032 u46 46) u70 70) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z262,(R Z4545 u96 96),(R (R Z7849 u46 46) u118 118),Z262⟩,⟨Z1376,(R (R Z5798 u106 106) u112 112),Z1376,Z1376⟩,⟨(R u113 Z2575 113),(R (R Z6675 u44 44) u46 46),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3456,Z7160,Z3456,Z3456⟩⟩,⟨⟨Z512,(R Z4890 u112 112),Z512,Z512⟩,⟨Z1783,(R Z6023 u118 118),Z1783,Z1783⟩,⟨(R u127 Z2834 127),Z6769,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3660,(R (R Z7287 u46 46) u82 82),Z3660,Z3660⟩⟩,⟨⟨(R (R Z695 u30 30) u46 46),(R (R Z5158 u78 78) u106 106),(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨(R (R u104 (R Z2077 u100 100) 104) u112 112),(R Z6198 u82 82),(R (R u104 (R Z2077 u100 100) 104) u112 112),(R (R u104 (R Z2077 u100 100) 104) u112 112)⟩,⟨(R u63 Z3037 63),(R Z6885 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3866,Z7568,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4242 u84 84),(R Z7765 u46 46),(R u1 Z91 1)⟩,⟨(R Z993 u24 24),(R (R Z5607 u96 96) u126 126),(R Z993 u24 24),(R Z993 u24 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6547,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3267 63),(R Z7053 u85 85),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4658 u106 106) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1413,(R (R Z5839 u106 106) u112 112),Z1413,Z1413⟩,⟨(R u113 Z2634 113),(R Z6700 u46 46),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3510,(R Z7180 u82 82),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4933 u84 84) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R Z6056 u70 70),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6812,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3719,(R Z7338 u44 44),Z3719,Z3719⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5236 u84 84) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2107,(R Z6230 u82 82),Z2107,Z2107⟩,⟨(R Z3095 u44 44),(R (R Z6908 u70 70) u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩,⟨(R Z3906 u84 84),Z7622,(R Z3906 u84 84),(R Z3906 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4428 u96 96),(R Z7793 u46 46),(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5703 u93 93) u112 112),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u49 Z2518 49),Z6580,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3325,Z7101,Z3325,Z3325⟩⟩,⟨⟨(R u88 Z396 88),(R Z4733 u78 78),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5915,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2694 u100 100),(R Z6728 u70 70),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3561,(R Z7228 u82 82),Z3561,Z3561⟩⟩,⟨⟨Z599,(R (R Z5005 u96 96) u106 106),Z599,Z599⟩,⟨Z1911,(R Z6091 u70 70),Z1911,Z1911⟩,⟨(R u49 Z2930 49),(R Z6844 u46 46),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3765,(R Z7389 u44 44),Z3765,Z3765⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5260 u84 84) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2211 u44 44),(R Z6274 u44 44),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3115,(R Z6970 u70 70),Z3115,Z3115⟩,⟨(R Z4036 u112 112),Z7651,(R Z4036 u112 112),(R Z4036 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4146 u78 78) u96 96),(R (R Z7683 u46 46) u118 118),(R u65 Z19 65)⟩,⟨Z924,(R (R Z5303 u84 84) u112 112),Z924,Z924⟩,⟨Z2295,(R Z6346 u85 85),Z2295,Z2295⟩,⟨(R (R Z3200 u30 30) u46 46),(R Z7008 u70 70),(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4528 u96 96) u106 106),(R Z7837 u46 46),(R u1 Z195 1)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5745 u96 96),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u49 Z2542 49),(R Z6623 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3417,(R Z7140 u44 44),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z452 65),(R Z4850 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u36 Z1723 36),Z5994,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2778 u22 22),(R Z6752 u82 82),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3620,(R Z7264 u82 82),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z5091 u78 78) u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u104 Z2004 104),Z6158,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2989 u26 26),Z6873,(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3832,(R Z7453 u85 85),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4211 u84 84) u96 96),(R Z7746 u118 118),(R u1 Z39 1)⟩,⟨Z972,(R (R Z5490 u106 106) u112 112),Z972,Z972⟩,⟨Z2344,(R Z6476 u44 44),Z2344,Z2344⟩,⟨(R u127 Z3251 127),(R Z7037 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4550 u96 96) u126 126),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1390,Z5804,Z1390,Z1390⟩,⟨(R u49 Z2596 49),(R (R Z6683 u44 44) u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3463,(R (R Z7165 u44 44) u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4900 u112 112) u126 126),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1812 u100 100),Z6028,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2846 127),Z6776,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3668,(R Z7291 u82 82),Z3668,Z3668⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5179 u78 78) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z6211 u82 82),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u127 Z3051 127),(R Z6893 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3875,(R Z7592 u44 44),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4252 u84 84) u126 126),Z7770,(R u1 Z102 1)⟩,⟨Z1038,(R (R Z5634 u106 106) u112 112),Z1038,Z1038⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6555 u46 46),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3271 63),Z7062,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4670 u106 106) u126 126),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1418 u26 26),(R (R (R Z5849 u106 106) u112 112) u126 126),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2647,Z6707,Z2647,Z2647⟩,⟨Z3522,(R (R Z7186 u82 82) u118 118),Z3522,Z3522⟩⟩,⟨⟨Z568,(R Z4955 u96 96),Z568,Z568⟩,⟨Z1879,(R Z6067 u70 70),Z1879,Z1879⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6819,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3735,Z7342,Z3735,Z3735⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5243 u84 84) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2122,Z6242,Z2122,Z2122⟩,⟨Z3100,(R (R Z6914 u70 70) u82 82),Z3100,Z3100⟩,⟨Z3974,(R Z7627 u46 46),Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4458,(R Z7804 u46 46),(R u36 Z148 36)⟩,⟨Z1235,(R Z5723 u96 96),Z1235,Z1235⟩,⟨(R u113 Z2526 113),(R Z6588 u46 46),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3342,Z7109,Z3342,Z3342⟩⟩,⟨⟨(R u1 Z408 1),(R Z4747 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5939 u46 46),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6732,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3577,(R (R Z7234 u46 46) u82 82),Z3577,Z3577⟩⟩,⟨⟨Z603,(R (R Z5011 u96 96) u126 126),Z603,Z603⟩,⟨Z1920,(R Z6099 u70 70),Z1920,Z1920⟩,⟨(R u113 Z2946 113),Z6848,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3773,(R (R Z7393 u46 46) u118 118),Z3773,Z3773⟩⟩,⟨⟨(R u79 Z789 79),(R (R Z5265 u84 84) u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2218,Z6282,Z2218,Z2218⟩,⟨Z3119,(R (R Z6977 u44 44) u70 70),Z3119,Z3119⟩,⟨(R Z4056 u84 84),(R Z7656 u46 46),(R Z4056 u84 84),(R Z4056 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4164 u78 78) u106 106),(R Z7687 u118 118),(R u65 Z23 65)⟩,⟨Z936,(R Z5310 u84 84),Z936,Z936⟩,⟨Z2326,(R Z6430 u44 44),Z2326,Z2326⟩,⟨(R u63 Z3234 63),(R (R Z7023 u46 46) u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4535 u96 96),Z7841,(R u1 Z207 1)⟩,⟨Z1341,(R (R (R Z5749 u96 96) u112 112) u126 126),Z1341,Z1341⟩,⟨(R u49 Z2546 49),(R Z6655 u44 44),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3433,Z7144,Z3433,Z3433⟩⟩,⟨⟨Z470,(R (R Z4855 u96 96) u112 112),Z470,Z470⟩,⟨(R (R Z1759 u100 100) u106 106),Z6008,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u63 Z2811 63),(R Z6758 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3639,(R (R Z7270 u82 82) u118 118),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z5139 u78 78) u96 96),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u104 Z2010 104),(R Z6170 u82 82),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u90 Z3006 90),(R Z6877 u44 44),(R u90 Z3006 90),(R u90 Z3006 90)⟩,⟨Z3849,(R (R Z7463 u44 44) u85 85),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4225 u84 84) u106 106),Z7756,(R u1 Z43 1)⟩,⟨Z979,(R (R Z5591 u93 93) u106 106),Z979,Z979⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),Z6482,(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨(R u127 Z3256 127),(R Z7044 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4597,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1399,(R (R Z5813 u112 112) u126 126),Z1399,Z1399⟩,⟨(R u49 Z2609 49),(R Z6690 u46 46),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3491,(R Z7169 u46 46),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4910 u78 78) u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1817,(R (R Z6034 u70 70) u82 82),Z1817,Z1817⟩,⟨(R u127 Z2852 127),(R Z6783 u85 85),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3684,(R Z7299 u85 85),Z3684,Z3684⟩⟩,⟨⟨(R u15 Z737 15),(R Z5209 u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2086,(R (R Z6218 u46 46) u82 82),Z2086,Z2086⟩,⟨(R u127 Z3062 127),(R Z6898 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3879,Z7599,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4344 u106 106),(R Z7782 u44 44),(R u65 Z115 65)⟩,⟨Z1141,(R Z5648 u112 112),Z1141,Z1141⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z6562 u118 118),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u127 Z3295 127),Z7067,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4708 u126 126),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1430,(R Z5863 u112 112),Z1430,Z1430⟩,⟨(R u36 Z2657 36),(R (R Z6714 u70 70) u82 82),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3539,(R (R Z7194 u82 82) u85 85),Z3539,Z3539⟩⟩,⟨⟨Z586,(R Z4984 u106 106),Z586,Z586⟩,⟨Z1894,(R Z6078 u70 70),Z1894,Z1894⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6824 u44 44),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3756,Z7359,Z3756,Z3756⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5247 u84 84) u93 93) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2134 u106 106),Z6254,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3107,(R Z6920 u70 70),Z3107,Z3107⟩,⟨Z3998,(R Z7632 u118 118),Z3998,Z3998⟩⟩⟩,⟨⟨⟨Z158,(R Z4468 u126 126),(R Z7809 u44 44),Z158⟩,⟨(R Z1256 u26 26),(R Z5730 u96 96),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u113 Z2530 113),(R Z6596 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3373,(R Z7114 u46 46),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z420 1),(R Z4765 u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1629 u30 30),Z5958,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2707 49),Z6738,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3585,(R Z7248 u82 82),Z3585,Z3585⟩⟩,⟨⟨Z607,(R (R Z5038 u106 106) u112 112),Z607,Z607⟩,⟨Z1930,Z6108,Z1930,Z1930⟩,⟨(R u113 Z2955 113),Z6853,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3800,(R Z7415 u85 85),Z3800,Z3800⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5279 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2229,Z6290,Z2229,Z2229⟩,⟨Z3123,(R Z6981 u70 70),Z3123,Z3123⟩,⟨(R Z4078 u96 96),(R Z7662 u44 44),(R Z4078 u96 96),(R Z4078 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4186 u78 78) u126 126),(R Z7737 u46 46),(R u65 Z27 65)⟩,⟨Z940,(R Z5455 u96 96),Z940,Z940⟩,⟨Z2330,(R Z6442 u118 118),Z2330,Z2330⟩,⟨(R u63 Z3239 63),(R (R Z7028 u44 44) u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R (R Z4540 u96 96) u112 112),(R (R Z7845 u44 44) u46 46),(R (R Z244 u70 70) u85 85)⟩,⟨Z1364,(R Z5789 u106 106),Z1364,Z1364⟩,⟨(R u49 Z2550 49),Z6663,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3451,Z7149,Z3451,Z3451⟩⟩,⟨⟨(R Z484 u26 26),Z4870,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1763 u106 106),(R Z6015 u46 46),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u63 Z2821 63),(R (R Z6762 u82 82) u118 118),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3652,(R (R (R Z7283 u44 44) u46 46) u82 82),Z3652,Z3652⟩⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R (R (R Z5144 u78 78) u96 96) u112 112),(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨(R u104 Z2059 104),(R Z6186 u82 82),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u63 Z3023 63),(R Z6881 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3861,(R Z7467 u85 85),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4236 u84 84),(R (R Z7761 u44 44) u118 118),(R u65 Z65 65)⟩,⟨Z986,(R (R Z5601 u96 96) u106 106),Z986,Z986⟩,⟨(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126),Z6536,(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126),(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126)⟩,⟨(R u127 Z3263 127),(R (R Z7049 u46 46) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4624 u106 106),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1403,(R Z5828 u112 112),Z1403,Z1403⟩,⟨(R u113 Z2623 113),(R (R Z6695 u46 46) u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3498,(R (R Z7173 u82 82) u85 85),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4926 u84 84) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u36 Z1834 36),(R (R Z6042 u70 70) u85 85),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2870,(R (R Z6789 u46 46) u85 85),Z2870,Z2870⟩,⟨Z3704,Z7331,Z3704,Z3704⟩⟩,⟨⟨(R u79 Z742 79),(R Z5214 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2096,(R Z6223 u82 82),Z2096,Z2096⟩,⟨Z3082,(R (R (R Z6902 u70 70) u82 82) u85 85),Z3082,Z3082⟩,⟨Z3883,(R Z7607 u44 44),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4368 u126 126),(R (R Z7789 u44 44) u118 118),(R u65 Z126 65)⟩,⟨(R u88 Z1161 88),(R (R Z5660 u93 93) u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u49 Z2511 49),Z6568,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3320,(R (R Z7080 u85 85) u118 118),Z3320,Z3320⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4716 u112 112),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1465,(R (R Z5871 u112 112) u126 126),Z1465,Z1465⟩,⟨(R u36 Z2666 36),(R Z6722 u70 70),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3553,(R (R Z7223 u46 46) u82 82),Z3553,Z3553⟩⟩,⟨⟨(R Z590 u44 44),(R Z4990 u126 126),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1900,(R (R Z6086 u46 46) u70 70),Z1900,Z1900⟩,⟨(R u49 Z2921 49),Z6828,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3761,Z7371,Z3761,Z3761⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5253 u84 84) u93 93),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2146,Z6260,Z2146,Z2146⟩,⟨Z3111,(R Z6931 u70 70),Z3111,Z3111⟩,⟨(R Z4008 u96 96),(R Z7647 u44 44),(R Z4008 u96 96),(R Z4008 u96 96)⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4500 u93 93) u112 112),(R (R Z7813 u46 46) u118 118),Z162⟩,⟨(R u90 Z1264 90),(R (R Z5735 u96 96) u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u113 Z2534 113),Z6607,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3380,Z7128,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4777 u84 84) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5966,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6743 u44 44),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3596,(R (R Z7253 u46 46) u82 82),Z3596,Z3596⟩⟩,⟨⟨Z611,(R (R Z5058 u78 78) u84 84),Z611,Z611⟩,⟨(R u104 Z1951 104),Z6136,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2965,(R Z6858 u44 44),Z2965,Z2965⟩,⟨Z3816,(R (R Z7429 u44 44) u85 85),Z3816,Z3816⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5285 u84 84) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2241,(R Z6302 u85 85),Z2241,Z2241⟩,⟨(R u63 Z3140 63),(R (R Z6997 u46 46) u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨Z4100,(R Z7673 u44 44),Z4100,Z4100⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27833 ok27833)
