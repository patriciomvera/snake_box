import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s19429 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98966515908636) (lf 57349) (lf 57349)) (node (lf 63225878454323) (lf 122604942229516) (lf 63225878454323) (lf 63225878454323)) (node (lf 7315693605) (lf 107763280150566) (lf 7315693605) (lf 7315693605)) (lf 3359023)) (node (node (lf 86321394720901) (lf 113260972589096) (lf 86321394720901) (lf 86321394720901)) (node (lf 35738222026781) (lf 13289119814) (lf 35738222026781) (lf 35738222026781)) (node (lf 1080994218402152620) (lf 134154378182736) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3457393)) (node (node (lf 14698127515) (lf 98961684168756) (lf 14698127515) (lf 14698127515)) (node (lf 58829979639883) (lf 1062972120894373958) (lf 58829979639883) (lf 58829979639883)) (node (lf 112434676543674628493180980) (lf 9003056064037875679324) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 1135001675037114412)) (node (node (lf 22542605918217) (lf 13825114190) (lf 22542605918217) (lf 22542605918217)) (node (lf 9224371956933029675210) (lf 882782497342259212) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105595) (lf 1080983770423492698))) (node (node (node (lf 1597575) (lf 10469687324) (lf 1597575) (lf 1597575)) (node (lf 1482805) (lf 14965768228) (lf 1482805) (lf 1482805)) (node (lf 16577798375) (lf 111062083518506) (lf 16577798375) (lf 16577798375)) (lf 3178821)) (node (node (lf 9731956871) (lf 810742495222071340) (lf 9731956871) (lf 9731956871)) (node (lf 68723570810909) (lf 105015306321970) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040943823) (lf 9003001997752602951730) (lf 16040943823) (lf 16040943823)) (lf 3359103)) (node (node (lf 120956816408716) (lf 1135006070466052148) (lf 120956816408716) (lf 120956816408716)) (node (lf 114912858300559) (lf 1004423677276291154) (lf 114912858300559) (lf 114912858300559)) (lf 66528440393833) (lf 1080963977066709046)) (node (node (lf 32438747504683) (lf 14630518874) (lf 32438747504683) (lf 32438747504683)) (node (lf 139103053766813) (lf 990868890009960460) (lf 139103053766813) (lf 139103053766813)) (lf 8658067577) (lf 756683910288834576))) (node (node (node (lf 4764803079) (lf 774711500656181288) (lf 4764803079) (lf 4764803079)) (node (lf 65424633258023) (lf 134155384815652) (lf 65424633258023) (lf 65424633258023)) (node (lf 16175145189) (lf 13959299128) (lf 16175145189) (lf 16175145189)) (lf 3342673)) (node (node (lf 114908697059469) (lf 11543248940) (lf 114908697059469) (lf 114908697059469)) (node (lf 614467) (lf 122609103093816) (lf 614467) (lf 614467)) (node (lf 132507057856721) (lf 1098999263142838328) (lf 132507057856721) (lf 132507057856721)) (lf 819744752848519196)) (node (node (lf 6509830161) (lf 100063611879478) (lf 6509830161) (lf 6509830161)) (node (lf 131955422773392) (lf 91263223513096) (lf 131955422773392) (lf 131955422773392)) (lf 16980599019) (lf 1335360)) (node (node (lf 59926403964965) (lf 1135039055815114848) (lf 59926403964965) (lf 59926403964965)) (node (lf 12987084341976450695200) (lf 14764703780) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3293443) (lf 79171280175120))) (node (node (node (lf 11476770955) (lf 819747495453573160) (lf 11476770955) (lf 11476770955)) (node (lf 66524279119913) (lf 891817740988891178) (lf 66524279119913) (lf 66524279119913)) (node (lf 16846250155) (lf 111063828348996) (lf 16846250155) (lf 16846250155)) (lf 3539297)) (node (node (lf 12147990675) (lf 1135001672419541036) (lf 12147990675) (lf 12147990675)) (node (lf 12027736550504384708614) (lf 1004417079266902084) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577880275) (lf 8560280149878373056580) (lf 16577880275) (lf 16577880275)) (lf 878304193193394216)) (node (node (lf 30239724216359) (lf 9298239979323086733370) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132995625029) (lf 16375513096) (lf 51132995625029) (lf 51132995625029)) (lf 139105067245789) (lf 1597536)) (node (node (lf 25841409253391) (lf 108864469516296) (lf 25841409253391) (lf 25841409253391)) (node (lf 1892547) (lf 120952453562404) (lf 1892547) (lf 1892547)) (lf 3522845) (lf 1080943083460100112)))) (node (node (node (node (lf 155655) (lf 102265050841116) (lf 155655) (lf 155655)) (node (lf 92487031319405306755432466) (lf 1004418175020449804) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 15906709733) (lf 120957419880486) (lf 15906709733) (lf 15906709733)) (lf 3277107)) (node (node (lf 6346382602072256233604) (lf 131952670539816) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 68723570860085) (lf 13960208464) (lf 68723570860085) (lf 68723570860085)) (node (lf 1957999) (lf 129757136912476) (lf 1957999) (lf 1957999)) (lf 3277173)) (node (node (lf 14698111115) (lf 1135006070465888308) (lf 14698111115) (lf 14698111115)) (node (lf 129206509461643) (lf 1004418179181199434) (lf 129206509461643) (lf 129206509461643)) (lf 1135041812513980596) (lf 98966985769012)) (node (node (lf 57727112241161) (lf 131955220676686) (lf 57727112241161) (lf 57727112241161)) (node (lf 9224371956382669815962) (lf 97865930522636) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105535) (lf 6198808649475800924176))) (node (node (node (lf 7158066364012550996100) (lf 10469965852) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538661834789) (lf 122608834625572) (lf 33538661834789) (lf 33538661834789)) (node (lf 16040911015) (lf 129753781469226) (lf 16040911015) (lf 16040911015)) (lf 3293509)) (node (node (lf 13892706443) (lf 810742497369554988) (lf 13892706443) (lf 13892706443)) (node (lf 516151) (lf 891817741525762098) (lf 516151) (lf 516151)) (node (lf 16040714415) (lf 134148203708472) (lf 16040714415) (lf 16040714415)) (lf 774708755769425936)) (node (node (lf 221199) (lf 9298140896832749518900) (lf 221199) (lf 221199)) (node (lf 8781650092566125265038) (lf 1062972122370768988) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 13872528070710259515448) (lf 12482797626)) (node (node (lf 129204361732267) (lf 983136) (lf 129204361732267) (lf 129204361732267)) (node (lf 138553297944732) (lf 91263223513124) (lf 138553297944732) (lf 138553297944732)) (lf 8658034801) (lf 774698305040252944))) (node (node (node (lf 13356032135) (lf 6641611585233067819048) (lf 13356032135) (lf 13356032135)) (node (lf 104465887019174) (lf 122606687027238) (lf 104465887019174) (lf 104465887019174)) (node (lf 1925227) (lf 15838576696) (lf 1925227) (lf 1925227)) (lf 3408215)) (node (node (lf 13959831694) (lf 94566053576748) (lf 13959831694) (lf 13959831694)) (node (lf 1663171) (lf 129757338239032) (lf 1663171) (lf 1663171)) (node (lf 1085498367919587536) (lf 990907372917112892) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 10940022812)) (node (node (lf 352291) (lf 981886979388473402) (lf 352291) (lf 352291)) (node (lf 63228026200147) (lf 909818389160312840) (lf 63228026200147) (lf 63228026200147)) (lf 16846315707) (lf 10939531328)) (node (node (lf 33538124849165) (lf 12818087944) (lf 33538124849165) (lf 33538124849165)) (node (lf 876645) (lf 97860293378084) (lf 876645) (lf 876645)) (lf 3227913) (lf 131951059927056))) (node (node (node (lf 11476885643) (lf 819747499211669544) (lf 11476885643) (lf 11476885643)) (node (lf 32439015923739) (lf 1062972119015325738) (lf 32439015923739) (lf 32439015923739)) (node (lf 13429734148749317144620) (lf 127556503011396) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3309923)) (node (node (lf 12147990661) (lf 11677630510) (lf 12147990661) (lf 12147990661)) (node (lf 1035941177349128326) (lf 1062957277017636932) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16309182643) (lf 9003002008747719229510) (lf 16309182643) (lf 16309182643)) (lf 981877088682983464)) (node (node (lf 96218610196615) (lf 14630469696) (lf 96218610196615) (lf 96218610196615)) (node (lf 1531287651155091538) (lf 120952453529608) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 141304224653533) (lf 16913031292)) (node (node (lf 96218744414351) (lf 114362027737096) (lf 96218744414351) (lf 96218744414351)) (node (lf 1925283) (lf 990899676335603748) (lf 1925283) (lf 1925283)) (lf 3178789) (lf 6715371533333206204444)))) (node (node (node (node (lf 1106053) (lf 837755300651417628) (lf 1106053) (lf 1106053)) (node (lf 133602810945683) (lf 122606955348004) (lf 133602810945683) (lf 133602810945683)) (node (lf 15906676933) (lf 936839987327336486) (lf 15906676933) (lf 15906676933)) (lf 3350935)) (node (node (lf 774704907278172292) (lf 92365419872296) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35738221977645) (lf 14967079004) (lf 35738221977645) (lf 35738221977645)) (node (lf 7584210991) (lf 134156257230956) (lf 7584210991) (lf 7584210991)) (lf 3449251)) (node (node (lf 51129505521677) (lf 12080382004) (lf 51129505521677) (lf 51129505521677)) (node (lf 1053962173196812426) (lf 1062972121162809418) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 2023543) (lf 98966986031156)) (node (node (lf 57728185999369) (lf 786516) (lf 57728185999369) (lf 57728185999369)) (node (lf 53332555816989) (lf 114358605185036) (lf 53332555816989) (lf 53332555816989)) (lf 2056383) (lf 6641584550441164013584))) (node (node (node (lf 2483134469) (lf 9298239962830412316700) (lf 2483134469) (lf 2483134469)) (node (lf 64325524332597) (lf 122609505796132) (lf 64325524332597) (lf 64325524332597)) (node (lf 1908841) (lf 107764085456946) (lf 1908841) (lf 1908841)) (lf 3162443)) (node (node (lf 7600842263877932630150) (lf 837764092986343468) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1564847) (lf 1044940128856637490) (lf 1564847) (lf 1564847)) (node (lf 62129722695761) (lf 1098986069003108408) (lf 62129722695761) (lf 62129722695761)) (lf 10939924496)) (node (node (lf 1826971) (lf 12214337590) (lf 1826971) (lf 1826971)) (node (lf 53331750412305) (lf 1099008066416705644) (lf 53331750412305) (lf 53331750412305)) (lf 2056315) (lf 107214866661434)) (node (node (lf 6862972516324592599178) (lf 113257751412814) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 794719) (lf 11945787428) (lf 794719) (lf 794719)) (lf 8657969217) (lf 774698308798349328))) (node (node (node (lf 9740061023700435124228) (lf 810740296198815784) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 35737953558581) (lf 1004418176765280294) (lf 35737953558581) (lf 35737953558581)) (node (lf 7315742763) (lf 13556596796) (lf 7315742763) (lf 7315742763)) (lf 3490139)) (node (node (lf 5570453523) (lf 11543429164) (lf 5570453523) (lf 5570453523)) (node (lf 1459221259480481796) (lf 122609103093820) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1990771) (lf 8117477227315245695044) (lf 1990771) (lf 1990771)) (lf 981874339434151964)) (node (node (lf 1466531) (lf 1135009369000771642) (lf 1466531) (lf 1466531)) (node (lf 102158438002440724053245970) (lf 491528) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 2072701) (lf 688163)) (node (node (lf 130303739125901) (lf 1564680) (lf 130303739125901) (lf 130303739125901)) (node (lf 106994141370981130044981282) (lf 990889780730806308) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244301) (lf 927820693847523344))) (node (node (node (lf 15944059559947) (lf 837761895305265192) (lf 15944059559947) (lf 15944059559947)) (node (lf 138001260109979) (lf 1564728) (lf 138001260109979) (lf 138001260109979)) (node (lf 139104396091627) (lf 120959567364166) (lf 139104396091627) (lf 139104396091627)) (lf 3309929)) (node (node (lf 5838659591) (lf 819754093865517108) (lf 5838659591) (lf 5838659591)) (node (lf 1712327) (lf 1004413780866187334) (lf 1712327) (lf 1712327)) (node (lf 68727597867093) (lf 9003002010946742485066) (lf 68727597867093) (lf 68727597867093)) (lf 819749701120606252)) (node (node (lf 127005875364007) (lf 16912449600) (lf 127005875364007) (lf 127005875364007)) (node (lf 12618104422856248573974) (lf 945863679390810120) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 1153060609606975708) (lf 113262784675918)) (node (node (lf 855780147877691534) (lf 129757338238984) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929278100447367282850) (lf 1098992666072973348) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309861) (lf 756690504942682140)))) (node (node (node (node (lf 1597573) (lf 1080949679992602652) (lf 1597573) (lf 1597573)) (node (lf 8929061901273753084066) (lf 122607492284452) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 7047274567) (lf 1044926379994873894) (lf 7047274567) (lf 7047274567)) (lf 3473729)) (node (node (lf 5301739535) (lf 1080956277599633448) (lf 5301739535) (lf 5301739535)) (node (lf 68723839311917) (lf 15839518828) (lf 68723839311917) (lf 68723839311917)) (node (lf 16175194347) (lf 936846584397135922) (lf 16175194347) (lf 16175194347)) (lf 3391869)) (node (node (lf 10537361549) (lf 927840485727911988) (lf 10537361549) (lf 10537361549)) (node (lf 100949364644900102929465358) (lf 1004423677142073424) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7986667575) (lf 12215148598)) (node (node (lf 15570641062) (lf 14630469718) (lf 15570641062) (lf 15570641062)) (node (lf 68725987057749) (lf 134149814779916) (lf 68725987057749) (lf 68725987057749)) (lf 1958079) (lf 92368640737296))) (node (node (node (lf 13221601413) (lf 6862963506918730334248) (lf 13221601413) (lf 13221601413)) (node (lf 16376045746) (lf 127556167467044) (lf 16376045746) (lf 16376045746)) (node (lf 13282196222757368004648) (lf 491576) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3490127)) (node (node (lf 44531361882121) (lf 837764095133827116) (lf 44531361882121) (lf 44531361882121)) (node (lf 11806492703664705568800) (lf 12818284600) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13577380161132188991568) (lf 1098992666072973368) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 1080953530431176720)) (node (node (lf 2214830097) (lf 12214501430) (lf 2214830097) (lf 2214830097)) (node (lf 16174948559) (lf 294920) (lf 16174948559) (lf 16174948559)) (lf 8255266907) (lf 107214866939962)) (node (node (lf 8633913991695749628042) (lf 9298239990318203011150) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1827035) (lf 13288128548) (lf 1827035) (lf 1827035)) (lf 3162371) (lf 8855247882485865283600))) (node (node (node (lf 5033271307) (lf 810740298346299432) (lf 5033271307) (lf 5033271307)) (node (lf 66524816023607) (lf 14966669354) (lf 66524816023607) (lf 66524816023607)) (node (lf 15906726091) (lf 15570108476) (lf 15906726091) (lf 15906726091)) (lf 3440993)) (node (node (lf 12013756563) (lf 11543707692) (lf 12013756563) (lf 12013756563)) (node (lf 1630279) (lf 134155384815676) (lf 1630279) (lf 1630279)) (node (lf 16577896691) (lf 9002947964452679057476) (lf 16577896691) (lf 16577896691)) (lf 107212853674012)) (node (node (lf 88255274378863047984037892) (lf 12483231802) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119860928987282) (lf 13959299080) (lf 119860928987282) (lf 119860928987282)) (lf 114852675792889672658419804) (lf 1597526)) (node (node (lf 129753983303820) (lf 12818251784) (lf 129753983303820) (lf 129753983303820)) (node (lf 1876163) (lf 120952453529636) (lf 1876163) (lf 1876163)) (lf 3490065) (lf 9298086833846011674640))) (node (node (node (lf 9887652997285959254020) (lf 92364614402088) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1126004372998013082) (lf 1826876) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 132507057823917) (lf 115462680232016) (lf 132507057823917) (lf 132507057823917)) (lf 3309933)) (node (node (lf 6107144219) (lf 837768492375031860) (lf 6107144219) (lf 6107144219)) (node (lf 1908933) (lf 1004418178912763974) (lf 1908933) (lf 1908933)) (node (lf 68727329169461) (lf 9003002014245277368400) (lf 68727329169461) (lf 68727329169461)) (lf 13087637548)) (node (node (lf 8486322021408760414342) (lf 8053850176) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 104576584825608357357961242) (lf 990907372917112840) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1056887) (lf 131954482479188)) (node (node (lf 8781505959233624260750) (lf 1004393985764278284) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7047258181) (lf 93469628776486) (lf 7047258181) (lf 7047258181)) (lf 3227943) (lf 94568469331996))))) (node (node (node (node (node (lf 90117) (lf 810733700471226396) (lf 90117) (lf 90117)) (node (lf 63225610002451) (lf 1004410478438940684) (lf 63225610002451) (lf 63225610002451)) (node (lf 7852564549) (lf 108862791794726) (lf 7852564549) (lf 7852564549)) (lf 3162419)) (node (node (lf 95117487743109) (lf 11274977320) (lf 95117487743109) (lf 95117487743109)) (node (lf 68723839311931) (lf 14966898758) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135039063399415980) (lf 120960372670546) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3482023)) (node (node (lf 12550627475) (lf 98961818386484) (lf 12550627475) (lf 12550627475)) (node (lf 12175328513094792527882) (lf 1098987173548294214) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 139104664576181) (lf 11678277678)) (node (node (lf 57727112241189) (lf 13825130574) (lf 57727112241189) (lf 57727112241189)) (node (lf 8191345281055680184474) (lf 990868890009763852) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2105591) (lf 1135026965952036954))) (node (node (node (lf 1204363) (lf 119857237147676) (lf 1204363) (lf 1204363)) (node (lf 33538930286643) (lf 107764957872164) (lf 33538930286643) (lf 33538930286643)) (node (lf 15638257863) (lf 114360618450986) (lf 15638257863) (lf 15638257863)) (lf 3195205)) (node (node (lf 11745239183) (lf 98967589650476) (lf 11745239183) (lf 11745239183)) (node (lf 68723570745373) (lf 122607492366386) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040943791) (lf 9003056040948131495986) (lf 16040943791) (lf 16040943791)) (lf 3383707)) (node (node (lf 270359) (lf 981883680853770292) (lf 270359) (lf 270359)) (node (lf 8781650092566125297862) (lf 1044950575089516626) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 70926621122665) (lf 102265520652346)) (node (node (lf 90068884532266470469812234) (lf 131956025983066) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16913244378) (lf 8117450174931155845132) (lf 16913244378) (lf 16913244378)) (lf 8658067569) (lf 9297915697060171284496))) (node (node (node (lf 4765048839) (lf 774711501327269928) (lf 4765048839) (lf 4765048839)) (node (lf 93696104730989123407855638) (lf 12819152934) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15638241449) (lf 14093533240) (lf 15638241449) (lf 15638241449)) (lf 3162451)) (node (node (lf 9731948684) (lf 94563637657644) (lf 9731948684) (lf 9731948684)) (node (lf 680003) (lf 122609640030264) (lf 680003) (lf 680003)) (node (lf 141303419347153) (lf 990899676335603772) (lf 141303419347153) (lf 141303419347153)) (lf 837759151358033948)) (node (node (lf 6510092321) (lf 100063611977782) (lf 6510092321) (lf 6510092321)) (node (lf 1728595) (lf 91263491948552) (lf 1728595) (lf 1728595)) (lf 16980599003) (lf 548928)) (node (node (lf 33538124898317) (lf 122609103093823) (lf 33538124898317) (lf 33538124898317)) (node (lf 106390194929471084095471648) (lf 15570108452) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3318163) (lf 113259361976336))) (node (node (node (lf 13624254603) (lf 100066832859176) (lf 13624254603) (lf 13624254603)) (node (lf 66524816023593) (lf 909832139498405930) (lf 66524816023593) (lf 66524816023593)) (node (lf 15772246187) (lf 114362363281476) (lf 15772246187) (lf 15772246187)) (lf 3162467)) (node (node (lf 1286277) (lf 9298140892434703007788) (lf 1286277) (lf 1286277)) (node (lf 98531217821735768159698950) (lf 1004418178778546244) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577880243) (lf 9003056050843736145988) (lf 16577880243) (lf 16577880243)) (lf 92369916002344)) (node (node (lf 88859811084653856798556166) (lf 1135009369001230394) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 64327672045651) (lf 1098976173398310920) (lf 64327672045651) (lf 64327672045651)) (lf 139105067180253) (lf 16107724912)) (node (node (lf 61026049810471) (lf 122608834625544) (lf 61026049810471) (lf 61026049810471)) (node (lf 1892515) (lf 127550328635428) (lf 1892515) (lf 1892515)) (lf 3359007) (lf 9298239956233342550032)))) (node (node (node (node (lf 286727) (lf 837755298235498524) (lf 286727) (lf 286727)) (node (lf 102816619602099) (lf 1062972117002059788) (lf 102816619602099) (lf 102816619602099)) (node (lf 16443580645) (lf 127554489745446) (lf 16443580645) (lf 16443580645)) (lf 3424567)) (node (node (lf 702640716170477700) (lf 11275272232) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33539064438813) (lf 14094426194) (lf 33539064438813) (lf 33539064438813)) (node (lf 7584211051) (lf 134155183489116) (lf 7584211051) (lf 7584211051)) (lf 3309941)) (node (node (lf 14698373275) (lf 113261777895476) (lf 14698373275) (lf 14698373275)) (node (lf 1053962173398212802) (lf 1004423676739420234) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 138554908754100) (lf 13087703092)) (node (node (lf 31338833158153) (lf 13825409102) (lf 31338833158153) (lf 31338833158153)) (node (lf 1810525) (lf 9395699724) (lf 1810525) (lf 1810525)) (lf 2056439) (lf 702640711002193936))) (node (node (node (lf 872488965) (lf 138548935098396) (lf 872488965) (lf 872488965)) (node (lf 64325524299827) (lf 111063492804644) (lf 64325524299827) (lf 64325524299827)) (node (lf 16577781959) (lf 8117504234619358806058) (lf 16577781959) (lf 16577781959)) (lf 3342661)) (node (node (lf 11745222791) (lf 9297969755648862617644) (lf 11745222791) (lf 11745222791)) (node (lf 516143) (lf 945860937054306354) (lf 516143) (lf 516143)) (node (lf 8855513644349823500462) (lf 936856480001851448) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 810737552788455440)) (node (node (lf 86441664369572614215221262) (lf 1080962874132398132) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8781650092016033906830) (lf 1062977068226936936) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 13872496543863466164280) (lf 13087752250)) (node (node (lf 102815948431499) (lf 16912449632) (lf 102815948431499) (lf 102815948431499)) (node (lf 138553297944732) (lf 91263491948580) (lf 138553297944732) (lf 138553297944732)) (lf 8658034785) (lf 94567664025616))) (node (node (node (lf 108862792384647) (lf 95668786282536) (lf 108862792384647) (lf 108862792384647)) (node (lf 135252682399922) (lf 1004410480183771174) (lf 135252682399922) (lf 135252682399922)) (node (lf 7449976939) (lf 16375513144) (lf 7449976939) (lf 7449976939)) (lf 3424599)) (node (node (lf 13959831692) (lf 1135001672419377196) (lf 13959831692) (lf 13959831692)) (node (lf 1728707) (lf 107764957872188) (lf 1728707) (lf 1728707)) (node (lf 1153054011731837136) (lf 1044956066809086012) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 10469531676)) (node (node (lf 417827) (lf 102261024358458) (lf 417827) (lf 417827)) (node (lf 63228026216531) (lf 11408850952) (lf 63228026216531) (lf 63228026216531)) (lf 16846250203) (lf 131952334995520)) (node (node (lf 59927477723173) (lf 14965571592) (lf 59927477723173) (lf 59927477723173)) (node (lf 876647) (lf 97860561813540) (lf 876647) (lf 876647)) (lf 3293449) (lf 9664659472))) (node (node (node (lf 13624369291) (lf 9297978760649094119464) (lf 13624369291) (lf 13624369291)) (node (lf 67623924949035) (lf 1098983323848310826) (lf 67623924949035) (lf 67623924949035)) (node (lf 13429788193594314407980) (lf 129755526299716) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3342691)) (node (node (lf 98966516678788) (lf 11677728814) (lf 98966516678788) (lf 98966516678788)) (node (lf 14027382981) (lf 1062972120760156228) (lf 14027382981) (lf 14027382981)) (node (lf 9224480056519836713138) (lf 8117504252211544850506) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 92369916264488)) (node (node (lf 100616656707719) (lf 786496) (lf 100616656707719) (lf 100616656707719)) (node (lf 47834326425623) (lf 127550328602632) (lf 47834326425623) (lf 47834326425623)) (lf 139104664527069) (lf 113262784593998)) (node (node (lf 131403384971431) (lf 122609640030216) (lf 131403384971431) (lf 131403384971431)) (node (lf 1990851) (lf 1098986069003108388) (lf 1990851) (lf 1990851)) (lf 3195173) (lf 6862945485923151052828)))) (node (node (node (node (lf 1138821) (lf 10469507100) (lf 1138821) (lf 1138821)) (node (lf 133603213631667) (lf 1564708) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443547845) (lf 1044926379994841126) (lf 16443547845) (lf 16443547845)) (lf 3375425)) (node (node (lf 774704907479523460) (lf 92367030485032) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 35738221977629) (lf 15570821224) (lf 35738221977629) (lf 35738221977629)) (node (lf 7449960527) (lf 97860561862706) (lf 7449960527) (lf 7449960527)) (lf 3539321)) (node (node (lf 10478164982626875817996) (lf 131953475846196) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8634058124478159274122) (lf 1099000918181838922) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8121147479) (lf 1080962877555081268)) (node (node (lf 1384614) (lf 16107044948) (lf 1384614) (lf 1384614)) (node (lf 68725718605909) (lf 120955675049996) (lf 68725718605909) (lf 68725718605909)) (lf 2023663) (lf 6715371526736136437776))) (node (node (node (lf 4630618117) (lf 1134992876326813724) (lf 4630618117) (lf 4630618117)) (node (lf 64325255864357) (lf 115461539381284) (lf 64325255864357) (lf 64325255864357)) (node (lf 66528037642343) (lf 114361155321906) (lf 66528037642343) (lf 66528037642343)) (lf 3195211)) (node (node (lf 1187857) (lf 102266124582956) (lf 1187857) (lf 1187857)) (node (lf 11806492703664705601592) (lf 1062954527366152242) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13577312605488510992464) (lf 945870276460675128) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 13087408144)) (node (node (lf 1564815) (lf 100061195796534) (lf 1564815) (lf 1564815)) (node (lf 62127843434513) (lf 9395339272) (lf 62127843434513) (lf 62127843434513)) (lf 8389615707) (lf 102265520914490)) (node (node (lf 8633913991695816810658) (lf 113257751511118) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 778331) (lf 458788) (lf 778331) (lf 778331)) (lf 8657838145) (lf 9297933711458680799248))) (node (node (node (lf 1188972292462395396) (lf 98967321215016) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 31339772813353) (lf 1062972118746890278) (lf 31339772813353) (lf 31339772813353)) (node (lf 7181262891) (lf 13959299132) (lf 7181262891) (lf 7181262891)) (lf 3318163)) (node (node (lf 1269907) (lf 119858310889516) (lf 1269907) (lf 1269907)) (node (lf 11953940565910645915652) (lf 122609640030268) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852679251) (lf 9002920942854914785348) (lf 7852679251) (lf 7852679251)) (lf 981891931620196380)) (node (node (lf 29140078370853) (lf 12482936890) (lf 29140078370853) (lf 29140078370853)) (node (lf 102158438020455122562727954) (lf 13153894408) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 68727329366109) (lf 1335380)) (node (node (lf 11611226252) (lf 1826824) (lf 11611226252) (lf 11611226252)) (node (lf 1892581) (lf 1098976173398310948) (lf 1892581) (lf 1892581)) (lf 3293453) (lf 8043708236831480463376))) (node (node (node (lf 24740957921293) (lf 837761897721184296) (lf 24740957921293) (lf 24740957921293)) (node (lf 855786745484361882) (lf 1826872) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 132507057873069) (lf 129755660517446) (lf 132507057873069) (lf 132507057873069)) (lf 3178861)) (node (node (lf 5838921751) (lf 819754094670823476) (lf 5838921751) (lf 5838921751)) (node (lf 15638077639) (lf 936857586962661446) (lf 15638077639) (lf 15638077639)) (node (lf 68727597867061) (lf 8117513262709334491216) (lf 68727597867061) (lf 68727597867061)) (lf 837764099630121004)) (node (node (lf 6715398561535624495238) (lf 8053751872) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 51133398278219) (lf 990899676335603720) (lf 51133398278219) (lf 51133398278219)) (lf 1153060609606910172) (lf 1080977171206242382)) (node (node (lf 1071961176664260774) (lf 134153237331976) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1876069) (lf 990907372917112868) (lf 1876069) (lf 1876069)) (lf 3326245) (lf 756690507358601244)))) (node (node (node (node (lf 1138823) (lf 85769960554524) (lf 1138823) (lf 1138823)) (node (lf 8929043885775664726162) (lf 12818251812) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7047274535) (lf 11408965674) (lf 7047274535) (lf 7047274535)) (lf 3506497)) (node (node (lf 5301723147) (lf 1134999473396580392) (lf 5301723147) (lf 5301723147)) (node (lf 68723839311901) (lf 16376127604) (lf 68723839311901) (lf 68723839311901)) (node (lf 16175194343) (lf 1098976173398392882) (lf 16175194343) (lf 16175194343)) (lf 3416479)) (node (node (lf 14832345243) (lf 8855364995867386429492) (lf 14832345243) (lf 14832345243)) (node (lf 100949364644900102929432590) (lf 1044949475577888848) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16577880247) (lf 13087719478)) (node (node (lf 15570641062) (lf 786518) (lf 15570641062) (lf 15570641062)) (node (lf 53332555767837) (lf 882782497342423052) (lf 53332555767837) (lf 53332555767837)) (lf 1827007) (lf 756683907872915472))) (node (node (node (lf 1613957) (lf 774711499179786280) (lf 1613957) (lf 1613957)) (node (lf 1499191) (lf 129755190755364) (lf 1499191) (lf 1499191)) (node (lf 13282196226605860028456) (lf 13153894456) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3539279)) (node (node (lf 10035172900632860393480) (lf 8855274919476792344620) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1597507) (lf 14965768248) (lf 1597507) (lf 1597507)) (node (lf 132507192107241) (lf 990907372917112888) (lf 132507192107241) (lf 132507192107241)) (lf 756694358065217564)) (node (node (lf 4362346525) (lf 12214599734) (lf 4362346525) (lf 4362346525)) (node (lf 14027448465) (lf 4026826760) (lf 14027448465) (lf 14027448465)) (lf 8255266875) (lf 1135009371618508858)) (node (node (lf 1417261) (lf 119854821228628) (lf 1417261) (lf 1417261)) (node (lf 1827023) (lf 13556596772) (lf 1827023) (lf 1827023)) (lf 3187075) (lf 100065222246416))) (node (node (node (lf 5033517067) (lf 8855247895680004816936) (lf 5033517067) (lf 5033517067)) (node (lf 66524279136297) (lf 860285396771553322) (lf 66524279136297) (lf 66524279136297)) (node (lf 15906726059) (lf 15838576700) (lf 15906726059) (lf 15906726059)) (lf 3473761)) (node (node (lf 14161436819) (lf 138550008840236) (lf 14161436819) (lf 14161436819)) (node (lf 56630687948871) (lf 1004411581708681284) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846332147) (lf 8117513256112264724548) (lf 16846332147) (lf 16846332147)) (lf 1134996726765027356)) (node (node (lf 88255274414891845003001860) (lf 138550948364346) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 133055068520594) (lf 14764703752) (lf 133055068520594) (lf 133055068520594)) (lf 114852675792889672658288700) (lf 14631067738)) (node (node (lf 129753983303820) (lf 14965735432) (lf 129753983303820) (lf 129753983303820)) (node (lf 1876131) (lf 127550328602660) (lf 1876131) (lf 1876131)) (lf 3522833) (lf 79172890951696))) (node (node (node (lf 86321394720907) (lf 92365419708456) (lf 86321394720907) (lf 86321394720907)) (node (lf 9224227823600260169882) (lf 13153894463) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139104396091565) (lf 120960238452816) (lf 139104396091565) (lf 139104396091565)) (lf 3342701)) (node (node (lf 6107389979) (lf 837768493180338228) (lf 6107389979) (lf 6107389979)) (node (lf 1908945) (lf 1004423676470984774) (lf 1908945) (lf 1908945)) (node (lf 112434676557187077582389332) (lf 8560280157574954451026) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 981879287706239020)) (node (node (lf 8486322024707295297670) (lf 138546787385408) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 104576584825608357357895706) (lf 1098993765584617480) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1056879) (lf 131954482479190)) (node (node (lf 1466419) (lf 1004396184787566604) (lf 1466419) (lf 1466419)) (node (lf 7047258149) (lf 765703200144965670) (lf 7047258149) (lf 7047258149)) (lf 3162411) (lf 8855211860285916020764))))) (node (node (node (node (node (lf 155653) (lf 810733701276532764) (lf 155653) (lf 155653)) (node (lf 63225878437907) (lf 1004411577950584844) (lf 63225878437907) (lf 63225878437907)) (node (lf 7852564517) (lf 111061815083046) (lf 7852564517) (lf 7852564517)) (lf 3195187)) (node (node (lf 95118293082253) (lf 119858042454056) (lf 95118293082253) (lf 95118293082253)) (node (lf 33539064504365) (lf 13557555274) (lf 33539064504365) (lf 33539064504365)) (node (lf 1135037413930598572) (lf 134154512400466) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3506545)) (node (node (lf 14698111123) (lf 981883680853590068) (lf 14698111123) (lf 14698111123)) (node (lf 12175328519691862294538) (lf 1099000917913403462) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 139104664461493) (lf 13087653934)) (node (node (lf 31338833174537) (lf 119860592590926) (lf 31338833174537) (lf 31338833174537)) (node (lf 9224371956933029675162) (lf 747674507715854348) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105583) (lf 131952334995552))) (node (node (node (lf 1335435) (lf 10469769244) (lf 1335435) (lf 1335435)) (node (lf 31339638579237) (lf 122608700391460) (lf 31339638579237) (lf 31339638579237)) (node (lf 15638257831) (lf 120957688315946) (lf 15638257831) (lf 15638257831)) (lf 3227973)) (node (node (lf 13892722831) (lf 810742496564248620) (lf 13892722831) (lf 13892722831)) (node (lf 532543) (lf 882810542271004722) (lf 532543) (lf 532543)) (node (lf 16040911055) (lf 114354578489400) (lf 16040911055) (lf 16040911055)) (lf 3506559)) (node (node (lf 270351) (lf 98962489655348) (lf 270351) (lf 270351)) (node (lf 8191291231262545068174) (lf 1062972121699680338) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 66528306077753) (lf 12482723875)) (node (node (lf 102816082665643) (lf 138553095848026) (lf 102816082665643) (lf 102816082665643)) (node (lf 14832844956) (lf 8117513225325939146764) (lf 14832844956) (lf 14832844956)) (lf 8658067553) (lf 6420241635954756255760))) (node (node (node (lf 11208351879) (lf 774711502937882664) (lf 11208351879) (lf 11208351879)) (node (lf 93696104730989123407757334) (lf 14966636582) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16175145129) (lf 14764703800) (lf 16175145129) (lf 16175145129)) (lf 3277139)) (node (node (lf 114358941237388) (lf 981879282807078956) (lf 114358941237388) (lf 114358941237388)) (node (lf 1614019) (lf 122610311200824) (lf 1614019) (lf 1614019)) (node (lf 9445818464107210014928) (lf 1098986069003108412) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 89620667170844)) (node (node (lf 303139) (lf 12482773050) (lf 303139) (lf 303139)) (node (lf 50033618231379) (lf 882796790993436680) (lf 50033618231379) (lf 50033618231379)) (lf 16980598971) (lf 1597504)) (node (node (lf 59927477723179) (lf 122610311200831) (lf 59927477723179) (lf 59927477723179)) (node (lf 12987084341976450596896) (lf 15838576676) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3178761) (lf 9664364560))) (node (node (node (lf 11476787339) (lf 819747496795750440) (lf 11476787339) (lf 11476787339)) (node (lf 1531963) (lf 1044940128319766570) (lf 1531963) (lf 1531963)) (node (lf 9224444023324234301610) (lf 115461874925636) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195235)) (node (node (lf 1482909) (lf 1135001672419835948) (lf 1482909) (lf 1482909)) (node (lf 15503843527) (lf 1004423676336767044) (lf 15503843527) (lf 15503843527)) (node (lf 16846315731) (lf 8117504250012521594950) (lf 16846315731) (lf 16846315731)) (lf 107213658521640)) (node (node (lf 88859811120682653817520134) (lf 13825065024) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 64327135158341) (lf 107756703383560) (lf 64327135158341) (lf 64327135158341)) (lf 141304224719085) (lf 1597560)) (node (node (lf 11142328850567594852366) (lf 111063492804616) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1990891) (lf 134148203708452) (lf 1990891) (lf 1990891)) (lf 3490079) (lf 6346436651858344083484)))) (node (node (node (node (lf 155659) (lf 837755299040804892) (lf 155659) (lf 155659)) (node (lf 133602945179827) (lf 122606686879780) (lf 133602945179827) (lf 133602945179827)) (node (lf 15638241477) (lf 134151559610406) (lf 15638241477) (lf 15638241477)) (lf 3506487)) (node (node (lf 774698310208405636) (lf 138549740404776) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 68723570860077) (lf 14966997074) (lf 68723570860077) (lf 68723570860077)) (node (lf 7584211047) (lf 129757942218856) (lf 7584211047) (lf 7584211047)) (lf 3252619)) (node (node (lf 8043618171440365453450) (lf 12080283700) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 981897982089117834) (lf 1044946177043005514) (lf 981897982089117834) (lf 981897982089117834)) (lf 134706416615604) (lf 107214464008244)) (node (node (lf 57728185999397) (lf 704596) (lf 57728185999397) (lf 57728185999397)) (node (lf 53332555817045) (lf 9395732492) (lf 53332555817045) (lf 53332555817045)) (lf 2056431) (lf 85771570872336))) (node (node (node (lf 2483101701) (lf 1134992876326518812) (lf 2483101701) (lf 2483101701)) (node (lf 64324987412517) (lf 122609103093796) (lf 64324987412517) (lf 64324987412517)) (node (lf 16577781927) (lf 11945836594) (lf 16577781927) (lf 16577781927)) (lf 3162439)) (node (node (lf 13892706439) (lf 819749694476828716) (lf 13892706439) (lf 13892706439)) (node (lf 1564859) (lf 990896933328093234) (lf 1564859) (lf 1564859)) (node (lf 1974385) (lf 945863679390810168) (lf 1974385) (lf 1974385)) (lf 837759150552727568)) (node (node (lf 1269903) (lf 1135006070466150452) (lf 1269903) (lf 1269903)) (node (lf 1712209) (lf 1099005865245966440) (lf 1712209) (lf 1712209)) (lf 13872528070710259417144) (lf 927843788759089210)) (node (node (lf 129205167038635) (lf 16107110512) (lf 129205167038635) (lf 129205167038635)) (node (lf 16913244316) (lf 11408850980) (lf 16913244316) (lf 16913244316)) (lf 8658034753) (lf 774698306382430224))) (node (node (node (lf 9740061023700435124228) (lf 6715425583125804515368) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 135252682399910) (lf 1004411579695415334) (lf 135252682399910) (lf 135252682399910)) (node (lf 8255283307) (lf 13153894460) (lf 8255283307) (lf 8255283307)) (lf 3359067)) (node (node (lf 5570224147) (lf 113261241024556) (lf 5570224147) (lf 5570224147)) (node (lf 1459221260487139394) (lf 122608700391484) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1153054011731804368) (lf 1062970465587003452) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 13087506460)) (node (node (lf 1368227) (lf 1080966172667019322) (lf 1368227) (lf 1368227)) (node (lf 50033618214931) (lf 11945787400) (lf 50033618214931) (lf 50033618214931)) (lf 16846250171) (lf 13087211584)) (node (node (lf 59926403915789) (lf 122606686879752) (lf 59926403915789) (lf 59926403915789)) (node (lf 942183) (lf 882803388063301668) (lf 942183) (lf 942183)) (lf 3326217) (lf 138548129792016))) (node (node (node (lf 13624500363) (lf 837761893963087912) (lf 13624500363) (lf 13624500363)) (node (lf 94905178124558541550600218) (lf 12819251250) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 13429788191944845590572) (lf 134153572876356) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3178857)) (node (node (lf 3691175955) (lf 6863008549512073887796) (lf 3691175955) (lf 3691175955)) (node (lf 1630405) (lf 1098986074036666436) (lf 1630405) (lf 1630405)) (node (lf 2007157) (lf 8117513259410799607882) (lf 2007157) (lf 2007157)) (lf 107213658783784)) (node (node (lf 127005875314855) (lf 16107044928) (lf 127005875314855) (lf 127005875314855)) (node (lf 12618104422856248672326) (lf 120952453562376) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 9445872513900345131228) (lf 981897981551394894)) (node (node (lf 131403384971407) (lf 127556167467016) (lf 131403384971407) (lf 131403384971407)) (node (lf 1990819) (lf 945870276460675108) (lf 1990819) (lf 1990819)) (lf 3227941) (lf 756690503600504860)))) (node (node (node (node (lf 1204357) (lf 85767544635420) (lf 1204357) (lf 1204357)) (node (lf 133602945163411) (lf 1826852) (lf 133602945163411) (lf 133602945163411)) (node (lf 1892455) (lf 891803990382575654) (lf 1892455) (lf 1892455)) (lf 3408193)) (node (node (lf 1171471) (lf 1134999473396285480) (lf 1171471) (lf 1171471)) (node (lf 68723839311925) (lf 15571083368) (lf 68723839311925) (lf 68723839311925)) (node (lf 7449927759) (lf 936846584397103154) (lf 7449927759) (lf 7449927759)) (lf 3187075)) (node (node (lf 10478164998020239958042) (lf 12080578612) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1695823) (lf 945870283775557712) (lf 1695823) (lf 1695823)) (lf 8121147447) (lf 1135014320561684532)) (node (node (lf 15570641062) (lf 983124) (lf 15570641062) (lf 15570641062)) (node (lf 51133398294557) (lf 127552744914956) (lf 51133398294557) (lf 51133398294557)) (lf 2023647) (lf 6862945479326081286160))) (node (node (node (lf 4630814725) (lf 6641602578033813061672) (lf 4630814725) (lf 4630814725)) (node (lf 64325524299813) (lf 122609640030244) (lf 64325524299813) (lf 64325524299813)) (node (lf 66528037642281) (lf 120958225186866) (lf 66528037642281) (lf 66528037642281)) (lf 3293515)) (node (node (lf 9346855575561) (lf 837764094328520748) (lf 9346855575561) (lf 9346855575561)) (node (lf 96718788228421268288241696) (lf 1062972119552196658) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13577380161132323242064) (lf 990906273405468728) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 927831143100301328)) (node (node (lf 1826959) (lf 100062001102902) (lf 1826959) (lf 1826959)) (node (lf 62128917192721) (lf 76969572139016) (lf 62128917192721) (lf 62128917192721)) (lf 8389615675) (lf 1080966176089964602)) (node (node (lf 8633859947400709554314) (lf 1135020364117311566) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 778327) (lf 491556) (lf 778327) (lf 778327)) (lf 17249050865) (lf 98965710602256))) (node (node (node (lf 1188972292932182020) (lf 7600869298665473605672) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 66524279136309) (lf 1099000915765919782) (lf 66524279136309) (lf 66524279136309)) (node (lf 16040960235) (lf 14093533244) (lf 16040960235) (lf 16040960235)) (lf 3375457)) (node (node (lf 1466515) (lf 11543511084) (lf 1466515) (lf 1466515)) (node (lf 11953940565910645915652) (lf 122610311200828) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852679219) (lf 7748569367438147846212) (lf 7852679219) (lf 7852679219)) (lf 89620667432988)) (node (node (lf 88253503491431971867082756) (lf 12483035194) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 133605361344659) (lf 13288128520) (lf 133605361344659) (lf 133605361344659)) (lf 68727329366077) (lf 1597524)) (node (node (lf 15839109290) (lf 105015306240008) (lf 15839109290) (lf 15839109290)) (node (lf 1925349) (lf 4026990628) (lf 1925349) (lf 1925349)) (lf 3326221) (lf 927820694518611984))) (node (node (node (lf 9887580933094851559428) (lf 9297996775047603634216) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1126004372998078634) (lf 1564732) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 139104127639725) (lf 114362765934666) (lf 139104127639725) (lf 139104127639725)) (lf 3195245)) (node (node (lf 1269787) (lf 837768491032854580) (lf 1269787) (lf 1269787)) (node (lf 1908935) (lf 1004417079401119814) (lf 1908935) (lf 1908935)) (node (lf 66528306045013) (lf 9002956978249003581520) (lf 66528306045013) (lf 66528306045013)) (lf 94568939257900)) (node (node (lf 8486322024707362447522) (lf 138546787287104) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 51133398278171) (lf 1098986069003108360) (lf 51133398278171) (lf 51133398278171)) (lf 1139548161054703836) (lf 1135020368882270286)) (node (node (lf 1071961176664260750) (lf 134155384815624) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7315726437) (lf 1098993765584617508) (lf 7315726437) (lf 7315726437)) (lf 3162407) (lf 9297915703657241051164)))) (node (node (node (node (lf 1204359) (lf 113260167282716) (lf 1204359) (lf 1204359)) (node (lf 8929061900174174208146) (lf 14965735460) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6912794663) (lf 11408998442) (lf 6912794663) (lf 6912794663)) (lf 3522881)) (node (node (lf 5301985295) (lf 6715425585324827770924) (lf 5301985295) (lf 5301985295)) (node (lf 33538661785629) (lf 16376389748) (lf 33538661785629) (lf 33538661785629)) (node (lf 16175194319) (lf 9002893911361545863218) (lf 16175194319) (lf 16175194319)) (lf 3506557)) (node (node (lf 121506572230797) (lf 981883680853753908) (lf 121506572230797) (lf 121506572230797)) (node (lf 100949364644899552838074382) (lf 1098992671106433104) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16577781943) (lf 981884785264377910)) (node (node (lf 1900713) (lf 16107044950) (lf 1900713) (lf 1900713)) (node (lf 68725987057693) (lf 936825693676175372) (lf 68725987057693) (lf 68725987057693)) (lf 9445859000902036996286) (lf 756683908678221840))) (node (node (node (lf 1105927) (lf 94569274638376) (lf 1105927) (lf 1105927)) (node (lf 31339772796967) (lf 129757338239012) (lf 31339772796967) (lf 31339772796967)) (node (lf 16175145191) (lf 13288128568) (lf 16175145191) (lf 16175145191)) (lf 3211601)) (node (node (lf 10035389081661512728588) (lf 837764096744439852) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 565315) (lf 122608700391480) (lf 565315) (lf 565315)) (node (lf 132507192107217) (lf 1098993765584617528) (lf 132507192107217) (lf 132507192107217)) (lf 878294296783290396)) (node (node (lf 6509830173) (lf 131953610063926) (lf 6509830173) (lf 6509830173)) (node (lf 132505178595473) (lf 107756703219720) (lf 132505178595473) (lf 132505178595473)) (lf 8255135803) (lf 1135014320964337722)) (node (node (lf 33538124898341) (lf 8053850196) (lf 33538124898341) (lf 33538124898341)) (node (lf 53332555735073) (lf 13959299108) (lf 53332555735073) (lf 53332555735073)) (lf 3219847) (lf 102264245534736))) (node (node (node (lf 9597722763) (lf 9297969753449839362088) (lf 9597722763) (lf 9597722763)) (node (lf 35737953542185) (lf 105014769418282) (lf 35737953542185) (lf 35737953542185)) (node (lf 16040943819) (lf 16375513148) (lf 16040943819) (lf 16040943819)) (lf 3490145)) (node (node (lf 1286291) (lf 94564443127852) (lf 1286291) (lf 1286291)) (node (lf 47834057990151) (lf 1004413780731969604) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443662547) (lf 8560235113882099269700) (lf 16443662547) (lf 16443662547)) (lf 1135014318951071772)) (node (node (lf 88255274414894044026257412) (lf 1135009369000935482) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1089990970752647314) (lf 15570108424) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 114852675792889672121417788) (lf 14631329882)) (node (node (lf 15839109260) (lf 14965768200) (lf 15839109260) (lf 15839109260)) (node (lf 1925351) (lf 134148203675684) (lf 1925351) (lf 1925351)) (lf 3391773) (lf 79172891050000))) (node (node (node (lf 95117487743115) (lf 92367030321192) (lf 95117487743115) (lf 95117487743115)) (node (lf 35738222026805) (lf 13154902084) (lf 35738222026805) (lf 35738222026805)) (node (lf 139104127590573) (lf 127557308317776) (lf 139104127590573) (lf 139104127590573)) (lf 3285391)) (node (node (lf 10537361547) (lf 9297996781644673400884) (lf 10537361547) (lf 10537361547)) (node (lf 127557309087940) (lf 1044943978019749958) (lf 127557309087940) (lf 127557309087940)) (node (lf 112434676557187077582389300) (lf 9003002015344788996178) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 94568939520044)) (node (node (lf 1384489) (lf 1135039055815114816) (lf 1384489) (lf 1384489)) (node (lf 121510733439131) (lf 1098999263142838280) (lf 121510733439131) (lf 121510733439131)) (lf 974959) (lf 138551552344150)) (node (node (lf 32439284441139) (lf 12818939916) (lf 32439284441139) (lf 32439284441139)) (node (lf 7852630117) (lf 11140530214) (lf 7852630117) (lf 7852630117)) (lf 3244331) (lf 774704905868115996))))) (node (node (node (node (node (lf 90119) (lf 100066027552796) (lf 90119) (lf 90119)) (node (lf 92487031301390908245950482) (lf 1004413776973873164) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6778560549) (lf 114360350015526) (lf 6778560549) (lf 6778560549)) (lf 3227955)) (node (node (lf 95118293049477) (lf 11275075624) (lf 95118293049477) (lf 95118293049477)) (node (lf 33539064504349) (lf 14966931530) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135039063399366828) (lf 127558113624156) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3539313)) (node (node (lf 12550627467) (lf 98962489475124) (lf 12550627467) (lf 12550627467)) (node (lf 120410416439435) (lf 1004417079669555274) (lf 120410416439435) (lf 120410416439435)) (lf 138554908754148) (lf 837768497676632116)) (node (node (lf 57728185999399) (lf 13825212494) (lf 57728185999399) (lf 57728185999399)) (node (lf 9224371956933029609626) (lf 93467883945996) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105567) (lf 138551552344160))) (node (node (node (lf 1597579) (lf 131951865233436) (lf 1597579) (lf 1597579)) (node (lf 64325255864371) (lf 108864469516324) (lf 64325255864371) (lf 64325255864371)) (node (lf 16040911047) (lf 127554758180906) (lf 16040911047) (lf 16040911047)) (lf 3260741)) (node (node (lf 11745222795) (lf 8043591158634331406380) (lf 11745222795) (lf 11745222795)) (node (lf 516155) (lf 1004410480989077554) (lf 516155) (lf 516155)) (node (lf 16040911023) (lf 120952453562424) (lf 16040911023) (lf 16040911023)) (lf 1597475)) (node (node (lf 221207) (lf 981883681256456244) (lf 221207) (lf 221207)) (node (lf 8781650092566125297806) (lf 1098993770618060882) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 13872528070710259515496) (lf 12483584058)) (node (node (lf 96218878664843) (lf 16107044960) (lf 96218878664843) (lf 96218878664843)) (node (lf 138553297944732) (lf 11140382756) (lf 138553297944732) (lf 138553297944732)) (lf 8658067521) (lf 6862963493724590800912))) (node (node (node (lf 13355835527) (lf 9297933724652820332584) (lf 13355835527) (lf 13355835527)) (node (lf 135801968418983) (lf 1004400584578973734) (lf 135801968418983) (lf 135801968418983)) (node (lf 1080992019110461608) (lf 15570108472) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3424597)) (node (node (lf 114358941237388) (lf 94564442964012) (lf 114358941237388) (lf 114358941237388)) (node (lf 1630403) (lf 127556167467064) (lf 1630403) (lf 1630403)) (node (lf 1153054011731837160) (lf 990906273405468732) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 10469269532)) (node (node (lf 319523) (lf 102260219052090) (lf 319523) (lf 319523)) (node (lf 63227757764691) (lf 891803990382395400) (lf 63227757764691) (lf 63227757764691)) (lf 16846315739) (lf 119857706909760)) (node (node (lf 59926403964941) (lf 122604941836296) (lf 59926403964941) (lf 59926403964941)) (node (lf 843877) (lf 16375513124) (lf 843877) (lf 843877)) (lf 3211529) (lf 9664462864))) (node (node (node (lf 13624270987) (lf 819747497601056808) (lf 13624270987) (lf 13624270987)) (node (lf 33539064487979) (lf 1062954526829281322) (lf 33539064487979) (lf 33539064487979)) (node (lf 1941613) (lf 120959433146436) (lf 1941613) (lf 1941613)) (lf 3228003)) (node (node (lf 1482885) (lf 11677466670) (lf 1482885) (lf 1482885)) (node (lf 13893165191) (lf 1044942878508122180) (lf 13893165191) (lf 13893165191)) (node (lf 16846315699) (lf 8117513257211776352326) (lf 16846315699) (lf 16846315699)) (lf 11275624488)) (node (node (lf 100617059377319) (lf 688192) (lf 100617059377319) (lf 100617059377319)) (node (lf 64327672045637) (lf 114354578456584) (lf 64327672045637) (lf 64327672045637)) (lf 141304224719069) (lf 16912769148)) (node (node (lf 11142328850567594819598) (lf 122609103093768) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1925315) (lf 945863679390810148) (lf 1925315) (lf 1925315)) (lf 3522847) (lf 6641584557038233780252)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855274910680699322396) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 133603213615283) (lf 105014769303588) (lf 133603213615283) (lf 133603213615283)) (node (lf 16443613413) (lf 801731997163995174) (lf 16443613413) (lf 16443613413)) (lf 3359035)) (node (node (lf 774704907479523466) (lf 927833887852838952) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 68723570860061) (lf 14765514844) (lf 68723570860061) (lf 68723570860061)) (node (lf 7584211023) (lf 134155988795496) (lf 7584211023) (lf 7584211023)) (lf 3424633)) (node (node (lf 1286173) (lf 119858847760436) (lf 1286173) (lf 1286173)) (node (lf 1053955576127045770) (lf 1062960575552520266) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 138554908639412) (lf 981883680853491747)) (node (node (lf 57727112224777) (lf 14630469716) (lf 57727112224777) (lf 57727112224777)) (node (lf 68725987057755) (lf 107761535320076) (lf 68725987057755) (lf 68725987057755)) (lf 2056415) (lf 6346436645261274316816))) (node (node (node (lf 4630585349) (lf 1134992876326617116) (lf 4630585349) (lf 4630585349)) (node (lf 33538930286629) (lf 114362027737124) (lf 33538930286629) (lf 33538930286629)) (node (lf 15503777959) (lf 11945869362) (lf 15503777959) (lf 15503777959)) (lf 3211591)) (node (node (lf 13892968591) (lf 819749698234925100) (lf 13892968591) (lf 13892968591)) (node (lf 1564855) (lf 1004423675128807474) (lf 1564855) (lf 1564855)) (node (lf 62129856946281) (lf 990899676335603768) (lf 62129856946281) (lf 62129856946281)) (lf 89619861864464)) (node (node (lf 1564827) (lf 102266795671606) (lf 1564827) (lf 1564827)) (node (lf 62128917192783) (lf 1099008064269221996) (lf 62128917192783) (lf 62128917192783)) (lf 13872528070710125199416) (lf 927848738104918074)) (node (node (lf 102816082649227) (lf 16912449656) (lf 102816082649227) (lf 102816082649227)) (node (lf 1826911) (lf 936842186350477348) (lf 1826911) (lf 1826911)) (lf 8657969249) (lf 774698307187736592))) (node (node (node (lf 1188959098322862084) (lf 6862999535715749363752) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1107989974220161190) (lf 1004413778718703654) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7315742795) (lf 13288128572) (lf 7315742795) (lf 7315742795)) (lf 3391835)) (node (node (lf 5570256915) (lf 11543412780) (lf 5570256915) (lf 5570256915)) (node (lf 1459212463387459588) (lf 122608834625596) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1153054011597586640) (lf 1098999263142838332) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 107212853379100)) (node (node (lf 1400995) (lf 102262634971194) (lf 1400995) (lf 1400995)) (node (lf 102158438020456222141603906) (lf 458760) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16846119099) (lf 138549404860480)) (node (node (lf 59927477723149) (lf 105014769303560) (lf 59927477723149) (lf 59927477723149)) (node (lf 942187) (lf 936846584397053988) (lf 942187) (lf 942187)) (lf 3178765) (lf 927820693713305616))) (node (node (node (lf 1155085) (lf 102265856147496) (lf 1155085) (lf 1155085)) (node (lf 102816351084699) (lf 14966734898) (lf 102816351084699) (lf 102816351084699)) (node (lf 13429788193594314358828) (lf 114362497499206) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3211625)) (node (node (lf 5838659603) (lf 819754092523339828) (lf 5838659603) (lf 5838659603)) (node (lf 15637995717) (lf 1099000917779185732) (lf 15637995717) (lf 15637995717)) (node (lf 66528306159701) (lf 9002956974950468698186) (lf 66528306159701) (lf 66528306159701)) (lf 810742501865848876)) (node (node (lf 100617059360903) (lf 983104) (lf 100617059360903) (lf 100617059360903)) (node (lf 12618104422856248672278) (lf 127550328635400) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1153060609606975724) (lf 113260637192270)) (node (node (lf 131403384938639) (lf 129755190755336) (lf 131403384938639) (lf 131403384938639)) (node (lf 1597603) (lf 990906273405468708) (lf 1597603) (lf 1597603)) (lf 3260709) (lf 92369446043676)))) (node (node (node (node (lf 1335429) (lf 85768349941788) (lf 1335429) (lf 1335429)) (node (lf 6863008549520194945170) (lf 105015306240036) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 7986815079) (lf 990883183661121574) (lf 7986815079) (lf 7986815079)) (lf 3440961)) (node (node (lf 3154255887) (lf 92367030583336) (lf 3154255887) (lf 3154255887)) (node (lf 35738221912093) (lf 15839256684) (lf 35738221912093) (lf 35738221912093)) (node (lf 7449731119) (lf 1098976173398360114) (lf 7449731119) (lf 7449731119)) (lf 3219847)) (node (node (lf 85837127663781805736280076) (lf 138550545711156) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 44535523139655) (lf 1004418179583852624) (lf 44535523139655) (lf 44535523139655)) (lf 7986896951) (lf 100066497396790)) (node (node (lf 15570641062) (lf 16912449620) (lf 15570641062) (lf 15570641062)) (node (lf 68725718605853) (lf 129751768203276) (lf 68725718605853) (lf 68725718605853)) (lf 1958111) (lf 756683906530738192))) (node (node (node (lf 1155205) (lf 6715389554328785485864) (lf 1155205) (lf 1155205)) (node (lf 16443154611) (lf 122610311200804) (lf 16443154611) (lf 16443154611)) (node (lf 13282160193960349040680) (lf 127555295051826) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3359055)) (node (node (lf 18143082815497) (lf 8043618180232095678508) (lf 18143082815497) (lf 18143082815497)) (node (lf 11806492703664705601568) (lf 1098983324385181746) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13577380161132323209296) (lf 1044949469739221048) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 89619862126608)) (node (node (lf 122058542629006) (lf 100063611715638) (lf 122058542629006) (lf 122058542629006)) (node (lf 1513271052884099088) (lf 882782497342062600) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 8255332411) (lf 102265521111098)) (node (node (lf 8633913990596238000266) (lf 1080977168320561230) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 778319) (lf 13153894436) (lf 778319) (lf 778319)) (lf 17249042672) (lf 810727104206766096))) (node (node (node (lf 2885787659) (lf 810740297540993064) (lf 2885787659) (lf 2885787659)) (node (lf 35737953558569) (lf 12819185706) (lf 35737953558569) (lf 35737953558569)) (node (lf 16846266603) (lf 14764703804) (lf 16846266603) (lf 16846266603)) (lf 3408225)) (node (node (lf 1728659) (lf 131952938975276) (lf 1728659) (lf 1728659)) (node (lf 125357547602052) (lf 129757338239036) (lf 125357547602052) (lf 125357547602052)) (node (lf 7718199347) (lf 8117504248913009967172) (lf 7718199347) (lf 7718199347)) (lf 107212853477404)) (node (node (lf 88255274414894044227608610) (lf 131953878499386) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 133055538421954) (lf 13556596744) (lf 133055538421954) (lf 133055538421954)) (lf 68727329235005) (lf 704547)) (node (node (lf 129753983303820) (lf 122607492284424) (lf 129753983303820) (lf 129753983303820)) (node (lf 1990885) (lf 114354578456612) (lf 1990885) (lf 1990885)) (lf 3457297) (lf 927820696129224720))) (node (node (node (lf 9887652990688889487364) (lf 11274813480) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1126004372998078618) (lf 778300) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139104396091621) (lf 129755928952906) (lf 139104396091621) (lf 139104396091621)) (lf 3244397)) (node (node (lf 3959660571) (lf 102266661453876) (lf 3959660571) (lf 3959660571)) (node (lf 1712325) (lf 945864786217418822) (lf 1712325) (lf 1712325)) (node (lf 66528305913909) (lf 8560280156475442823248) (lf 66528305913909) (lf 66528305913909)) (lf 11544059948)) (node (node (lf 8486285992611741450374) (lf 131948912312384) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 67626072694859) (lf 990906273405468680) (lf 67626072694859) (lf 67626072694859)) (lf 1153060609204256988) (lf 13087014996)) (node (node (lf 1071961176664227982) (lf 122604942032908) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852597349) (lf 1098999263142838308) (lf 7852597349) (lf 7852597349)) (lf 3211559) (lf 6641602571436743295004)))) (node (node (node (node (lf 1335431) (lf 10469670940) (lf 1335431) (lf 1335431)) (node (lf 8929061901273685835922) (lf 12818284580) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16040927463) (lf 107763548586026) (lf 16040927463) (lf 16040927463)) (lf 3547567)) (node (node (lf 9731956875) (lf 6862999537914772619308) (lf 9731956875) (lf 9731956875)) (node (lf 68723570810925) (lf 122607492333618) (lf 68723570810925) (lf 68723570810925)) (node (lf 16175194287) (lf 8117504239017405317170) (lf 16175194287) (lf 16175194287)) (lf 3539325)) (node (node (lf 14832345229) (lf 98962489638964) (lf 14832345229) (lf 14832345229)) (node (lf 114912858300615) (lf 1099000918584492112) (lf 114912858300615) (lf 114912858300615)) (lf 135805928259766) (lf 100066497658934)) (node (node (lf 1400875) (lf 16912449622) (lf 1400875) (lf 1400875)) (node (lf 68725718556701) (lf 1044912086343680012) (lf 68725718556701) (lf 68725718556701)) (lf 2105473) (lf 8855193839290336739344))) (node (node (node (lf 2617319431) (lf 774711500521963560) (lf 2617319431) (lf 2617319431)) (node (lf 30239992635415) (lf 134153237332004) (lf 30239992635415) (lf 30239992635415)) (node (lf 15638257833) (lf 13556596792) (lf 15638257833) (lf 15638257833)) (lf 3244369)) (node (node (lf 10035389081661512728584) (lf 9297996777246626889772) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 581699) (lf 122608834625592) (lf 581699) (lf 581699)) (node (lf 141303419347177) (lf 1044956066809086008) (lf 141303419347177) (lf 141303419347177)) (lf 774708756574732316)) (node (node (lf 4362346513) (lf 12214796342) (lf 4362346513) (lf 4362346513)) (node (lf 16174948497) (lf 11140382728) (lf 16174948497) (lf 16174948497)) (lf 16980599027) (lf 524323)) (node (node (lf 24741897609229) (lf 131949449314400) (lf 24741897609229) (lf 24741897609229)) (node (lf 12987084341976450695248) (lf 14093533220) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3285391) (lf 9664200720))) (node (node (node (lf 10403029131) (lf 6863008542915004121128) (lf 10403029131) (lf 10403029131)) (node (lf 66524816023605) (lf 882810541734133802) (lf 66524816023605) (lf 66524816023605)) (node (lf 16040943787) (lf 108864805060676) (lf 16040943787) (lf 16040943787)) (lf 3514795)) (node (node (lf 1482899) (lf 94566053740588) (lf 1482899) (lf 1482899)) (node (lf 12027736546106338197510) (lf 936856487451033668) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16443662515) (lf 9002956971651933814852) (lf 16443662515) (lf 16443662515)) (lf 774711505823563816)) (node (node (lf 1368103) (lf 1135009369001033786) (lf 1368103) (lf 1368103)) (node (lf 1089990970752647314) (lf 15838576648) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 139105067245805) (lf 1335392)) (node (node (lf 1433647) (lf 122608700391432) (lf 1433647) (lf 1433647)) (node (lf 1990887) (lf 114354578489380) (lf 1990887) (lf 1990887)) (lf 3490077) (lf 1134986279256850448))) (node (node (node (lf 95118293049483) (lf 1134999473396121640) (lf 95118293049483) (lf 95118293049483)) (node (lf 35738222026797) (lf 14966882372) (lf 35738222026797) (lf 35738222026797)) (node (lf 1135039063399416036) (lf 129756331606096) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3375473)) (node (node (lf 12550643867) (lf 12080119860) (lf 12550643867) (lf 12550643867)) (node (lf 1663051) (lf 1062958376529264710) (lf 1663051) (lf 1663051)) (node (lf 112434528969722038816768052) (lf 9003056058540317540434) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 1080958479508570156)) (node (node (lf 31338833174565) (lf 138546787582016) (lf 31338833174565) (lf 31338833174565)) (node (lf 121510733373595) (lf 9395535884) (lf 121510733373595) (lf 121510733373595)) (lf 115457138689183988937637950) (lf 119859854442586)) (node (node (lf 63225610018867) (lf 14966423564) (lf 63225610018867) (lf 63225610018867)) (node (lf 7315693637) (lf 11140562982) (lf 7315693637) (lf 7315693637)) (lf 3309867) (lf 95667980976156))))))
set_option maxRecDepth 524288 in
private def p19429 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xeec194424d855e0932127c2af049d0d5e165835684f70ab413d4275855a09d2139c2ad04e505e60a6817882eb05340ba417b829a05ea0dbc14f036d085e0a882168437054410d435985960d620b9c14d02e5092e157824a843f054410f421982a2086210ec151043906e60a781b885d30b1c174430f85920c3a188c2c906210d76165835c87130ee41c4438587720e121c1c3b907050e1e1dc83869b070b1c6cd4d7f859635fa5bec14f16f90fbe1f78d829b5700ec31a4da9893e13326d3c0c9008a05da305c6910c153696051833f0191368e27f868b85a6175c3454da1808a36640bb4d9f88220b5a6cec47108ee0fc2267c109099d07be2ce81ef026d366e024842f05d1366605580a700510b4e15e82d280430f8401081769b2f0ec42d983c09b2b0a046c8435b85960d6a6c9c2971b230e6c3a64d198562028c68c4d8f82760a0407b8114824716ac1da8d8b068a193432786a30d36195432483c102460dba6c6c5ab07361b8409e8661022a178630f85e08e9b050c3a64d8b81f614f41a283789b13151413a43c587620f126c3c49b09320fc2124c2af049122f609e839b076216ac1e085270cb21a3e348868e8dc30ec409e839b07811af635e86e50dda22f43704871827621c444888bd85021d3239cc425088d0d6e274835a8db31ce436c47fd917a206c408827f0ff936162da847b0add0d6e06d835a9af720a41cd89a88e9b0ec42d983c11a820ada39cc74d05021ce245ecd7b11920a0445e4d8387c200840bc4277855a09da6c0c21f005206bc08382789aff0ee41ab4d7d885a10a42ce42078296081a6bdc28b052e253a6bcc1cf16fd35de16580d706b535d62a2827692b325bc414828112b135ce165835a9ae319c42e5c6530b9535be0a6842502e935b604b81e684f30ab413c4d6b855a151413c4d6981fe04825bec46300da06da0fbc2b103ed2dce1fc84388ccf07cc253c4a709460fc2167c2bd059d18a60a480570345178e0e385e28c030fe416945ff969e02e45c545c38582114c2e185f88bfb00cc16a45fb855a136c26f82748bf3052402d81a285ab0ffc16a45e387fe114415e814900ae00cc0d185fb05a9175e32986288a2f2de45be836516e5143e217850e81db0cd40a085af07621244155809704ca195432d86a30d06178c30086a10bae1a046b381e7017a02fc25a84b7033e106c01f8057005611441fa81a30bfe17f4329868d0b82199c2fc800f07a205940768517025615fc07a853104f1359e24882ab012e07926b2c5a70569358e1d885af066a0f0a2bbc07f0aee01140144d61857a0ffc1684d5f80ae349a2aac3fd0aaa11b26aec9490bd1356e16383bb05d1180e34a86029ab32edc0c08c0086bf036c1af42438552090a6abc02f05a2013c2e3c5c70c4534fe1528d3e9aab00bc1684047858e011c05782e8842b00a410a824a9aa7018c18647c3866a0cbc3e14d518c261776351860082270ec41e181130a83195c34d85dc8a7f150429f83f09a9f028c0644093977a301c0c08b58811f023c009809282ef05340bb4d4d80c60c3a287c14d0a1d352e20584469a93124425b4327877602bc1934d4780c60c426a2c40908b212026a1c3b1028634fc1e18d418c36197632f865c9a7f050c15c4d3d855a153424c859c8ce70f44339846c9a770fec0ad4d3982b2014469bc5eb0b8f1a5c2e34d35893e132a699c04100a534c608783aa9a5f15441d54d2d8cee17b2695c18f02b134a62a9846c9a4f00ac05c80769a4b16ec31046738ce61a543314d23828a00c40e6815c811315dc0444d218c4a19de34686768bf734842fd45bf8b7e1a2428046318c62348634a86209a3f139c2a7821c9a3b12742654d19893e07da267c543070911be030808888d70b2468c43c988de0f2423544c9899216142674d1b889e11b268cc46300da0c3a68bc54d04e934561f884ab09b61672689c3cb086d034e0698136864f12a419341f5856207d2688c3bb09520caa2bbc119026d15d62ba85810aed32660a882371931343e1dd83268cff15fc25b86a10d4619fa316c6950c6116ee2dd862c997b18b434a866c8c6b0b1431a49498d2a17ea322c5bf0c8919be20c82de8b7b16f433746098b7e1822317c5bd0c5d170e18185c30bfd168e23684690b4612da2fbc6970bed18d620982d683e30ac40f845c38b8618d22fac6950be9181e303868d0bf924de06b80ea918f196c243c6830bad120e24383d5090521f62a18101070921a626584090999143e0248178856f0a9415b450b8a1e0f5c285425384a6097c128825d10d1094e463893704a621f2463c25504c22182462cb87039a30a245ccb7f178a071c5d648b7918a0a4413e88b711720e3445a48c5997a252414288c5071a231a4a4c94b071a252265ec8c319370a144a34c9981aa137c10d4c958b12161c08d813697bf04b40904bd386ce0d8465e4159828a05625e4cbc917972f2c5ea4bcf992a2f4c111822f179d2f4e64c822517bd2f2e5e58be5044a326a5e4cbc90462088c1178bd2994b3294118822f178d325e3ae83450eb12f2e113823317952f765da822d185d2f565ea8bc997ba08ac11a8bc897bb2f741148c96994b2ecc11a8c4a97ab2f54649822d1951325664a8bd704523292686c5890b0e342e02281369a1300e416b4d07806e03aa682c1c503962eb2681c1430569) (ReplayFast.packedGroup 6 0x137c10c4e5780ae01e272ac40b0a19394e08f8d069ca315ac2854e4f80c206c25b9c41916e5393626a84fe9c9713741ab4d03867a340a337c2950cdd0a9e15385350cc9374601a82cd1ba20562724c14f029a07ca6fac4e71be9391e29a855c8b4700a46cc85a29c8b160c2c984c69c87014c720cd3702b538fe01f802f00a6171c1674e3d8216153c1c24d558b4a355271dc09f014200a2686c5851a1a07da701c1410662380a0b2c51901e6059208bc39d022d38e60c58bc29c6f101c1694e35969e311c0c78bb29c13018404849bf85f606724dbcb8b039a2eca4d9c5130a5126c60908d6901fa06da434c011003602423f0c2ad01fe04da3eec0ad093a38222a6c5810a92153443483f08fb726c419887da8faf1f5c4df87e1066226da3ebc7d7066a0ccc4d947d78fba0cbc3eb4e33895202bc1944e31837e284a717cbb5171a06fc60e4e2d844238845e44d5180c2116c0da41e59aa207926d1c1431b4526b64d687ca9c5703fc6ba49ad93520cd44d64dff89be14326a4cd49118f231c05e460d81fe37fa2edc5af0282176a121c0f30a3204ac30682429c53103c2844e27807e051a31dc4a90c753896178832a81db14cc2ae40bf817e03b2711c22d16c1347e2c58d1f0495388606a82169aab36b46aa855a9c3f36640fb469f85960b241c1463b815e07da193c32716fa357a2e0c5c10c7519e634f81168b9f057c340446f806e11ba2d1c1a703e9105e2e785d30cc619e424685a3082e19926afc0af1abd387603b8e1b8baa18aa70cc5bd0c45385e0af84310335385601c8d9e9bef0ab46fb4e139aaa36b2708c12d0191383e23d84ca9c1b0b9c1924e0b87aa0f942864e0985ce0ca2703c2b7022e38162ef861a9c07026405e4e019ba20b4a2edc48f0132176a69ac5b508f634d26ffc1a51ad537f607f8d6a9be3124404b86550cb61774243867d1ace37c405e4dfb8b06162c2b9467b8baa19ea6fcc1a1183937de2a482771beb138c2ce4df3892e07926f8c1c7096937be21c8ded8b7a17aa6f5c03300f1118623081b89bd3025c24885da9bcf06946e0812d1ad5379614d85a7056d378e04b80bc9a930e742d282e0817f196c33e84870caa177404b84911a921a040c480be9bc3163413c4ddf88b606ca6eec1430b660f126edc5a71bb30adc2ae8dd78cd618526eac0e301ba00a26e9c167049919d62de8674894707c40fb84a3036d37462f9862a9b9f020c0654dcd8a9e0e226e5c4450999372623c83f09b8f020c03e802886e3146407983709b170cd46c54dc5806e022a6e1c0a1019137060d281f48d3f178434f4dbf888a13226dec19f03ad36ee21281769b7304041c3437b8a660dea6dbc401039a348c6b6cd2d08d915ee6b684b48973042c2a78386896712e42bd84b29b6b368c6d9c61b0cba0f126d8c5b1056d368e2d982b69b43028c6b24d8b8b660adc6c0cd4105c135e633e84b68d0f18743434d6d878a1a1632e86849acb127c0fa4d5f895207d20f3c49703cd355e037846703ad1916322862686f314cc1bc4d558cd6195a6a1c189178534ee30d865d1b2d003e00785e49a5304ac2bf45db817a12d42ed86869a07127419446a58806368a351cbb708062f1a350c33f09911a6e24f81f28d33004400e80ea81db0ab4076469782a236022bbc0370aed07be15881ee811300dc0444215855e0852091c5130245199e1588666822704f40894695857a355a348c14d1b410f062d583c08d1b0ff46944689854a350a1d9c3b31b15180601786008b87016c2e14683839635e2340c2ab1ad919be1528d6485ab0af416a465f857a3552329c1c71abd194615f866e8787051469d4155828a055215cc2a50571079615581e4834705240d142e187620f0a122c2bf05c105961548244828f051c0b24163828e058a0f3c2ab03cd0c0e160830282b705140ad4157828a055a0aec14502b908260a582088c3f0a9468142b5854a0ad2159c2a505650b4615e82d0859b0af4166435185860d4216fc2bf05bd0b8e15f82e2869f0b0c1a7437b87660dea18cc3b70631170630f85c08c3b187c30e45db8c3e176a095c65f0255177e32f85de8c73197c31c46118cbe19422ecc65f0bb117ce30885f28bab18442ea45cd8c221732007c653001d174e32985d28cfb1a0c34046478d22191a325c6910c9519ae34d86988c9f1a6c32746658d461992326c6a30c9918de35186368c1f1a8c30746698cfa1a2231fc68d0c7d174634685d08c7b1a5c31e46638d2a198a2dcc6950b71190e34a86428aff1a942bf46658d4215fa1e8c66507a1198e33183d08bcf19ac1e845e58cd20f42095c5e5025517062f3812a801f170400745b98b72003a6d7c03b05ad09b6153826c86f30ecc1bc436d876a0db21b7c3b506dd0dc61da8370863b0edc18e431b876e0c6a182c2c106090d4e16183529b5b0ec41e043bf87620efa6cfc2c51b3d133e1dc84ce9b2f050c6cb4d89855a3622684c2c51a1135d61568d749ac705046b14d9b8b6634fa2fcc4530bf1354e1648d5286bf13a41af4d478592351a691c4011a45347e0a88d1e9a9b0b246a64d17855a345a43ec3a110f907ce15881f283f30ac40fc432b87760caa0d8c14f036106d60a781b48367053c0d9438187720e0216bc2c505ad0c4e1648312861b0b24186430b85920c2a192c3bb06490c8e1dd83228653)) (q (ReplayFast.packedGroup 6 0xc0a56fc5511a612ade20c804105bd0c0e2278302956711440e386289563106c7134aad883210e2555c58b0b062aa6282856e954b00d40ae4aa1806200b459b460381a208a4104860302b92a0611b8dfe94cf00dc0758a6580460242322c64505a5180e30185e894c704ec7034a5b81a2135c1a94a438ad638a251fc459090928ee2f885d71467101c01a82d0945711442364a2785062282511c61d0d25287e2d685290d26187415c492f88ce0752345c68b0a010f461ea83e50a0d07ee4038931050224ba06dca1303f6036c203840507a208dc5764a17802a008c04545e7807e060472140db94fa0abc1568e210442326406d85e715360d9454545e7806a179c4ecc14902fe06044ec44ff8a4a13fa507c1cd02b11a36228868c93a30dcc18249c980a235c421b400384ce000a33ac419086d085e21b867508d1055e26e8d728293290c0ab814914e229f410b8035005e272210bca1313a208841178225042e2a824e8c407055e0ac46b7817d02b617c42eb865f13a127ce01782d30b8e01424f7c4030466279601a85e693c307740e9845b037127560c8802f14c9273e1ee84848cdb172c699414982ae052433683fb07f2288a336cae7080e28e2328c3dd08fd180630082388293290c0ab81488c5f103c28383e508fd180615682af08a5080e22c8d4c8293052450941ff806a18040ad4149829207fc53e862f04062a4c0208035031e390a101c03503fe39a457e818f040518be5498a7d043206344ec420587ca14220ffc221042e07fc5118ab3154907fe0ff8221042e285c1028a1a85ab13746bb42058446287a0ffc221040a07fc1148225157107fe10b8ab7156207fc0c789d483ff0b5401a81ff02b10b560dd8e5b14b606f455041ff881e17c42eb82d30a1a142c26e856b15560d84556414983fe052450982058442085c1168a6c829329f40ff814915022a4c1028a3b05aa27ba300c5eb0b7a2dca16ac035031e299c16842059526284c26a82ad055e0ac410c817d031e05cc0ba820500360f7422881b9139d05260ff814914722ac401a80db07862c8c0be8600829339a40a48a2715522bfc01a80db07862bdc0be836502b617c42eb82d482930524536460186ca179e700815a82930f0c0be80db055a0abc15882191466134c1b2814902f60f7c229c0d5043d052615e82ad055e0ac401e801b003a087c4e483e50c0206e43108a0f0292114a1e1c2ad055e0ac40b98175003a39ca10cc035040719b40ad41ff855a0abc15881ff040608641108a6d0786007410f83df09be05d457689f3147e05f401785e594be056a1e1c21914fa0abc158817302fa088450980350cda0f0a10cca6d042f0ab415782b10432085c1ef801d02f50f4615682af15da39645524203855a0abc5968ab109be08dc10c41ff83fe2a4a100c061037107fe1018a1314fa2a5c0ff8a85006a0f440be82010b76119631082d087a3298c01a89cf03820bfe3368158840b07fc01a82bd08ca052c15683d10bce18bc2f9820102fa0f0c0ac8225037607041028b7d14b9080673482af056205cc0ba803d00360f744f089e5061e0c5432841ff806a0af4232814b05fe113c1028a2b03fe08042f244659cd210644f042058b220ab42cc82af056206ec10283dd08ca05ec00d81b0945700d40ae866d8be208062eb82d083ff0ab4157820103fe24ba102c2ad056206ec0e081b314ad080e73482ad055e0ac4336817d031e05cc0ba8a23144e28ec01e801b07ba105401781b9141e080c515830f062a19442dd86210cbd080e22882bd02960ab4157805b05a2188433185b9040a080c497466d8cda2a067348a808cdb19b45118acb805e0104535ca6505a1297e2f885d70cbd19b620c80411cd21664099802d14d62ba4565866d0bd217c42f58a5f0b76172c2de8a630ca2014421b832b016612b4199834115bd2b2e1e18ab384522b2a535c65f14cf00b40208a658c5617340294a63855a0ac4530c46300da06e2336c04103821036737815882af290c73482ad055e0ac46d783d307e60f541eb840d082610440ba817b02fa00f400d801d0372087c0ab866d16062cb455b8a3f165e29ac15f8419029600b422881c102b217a433184d71ae62c9a336c2ad055e087c15881b90cda2aa450b8ab114b62acc15f8419028a00b422881c102b217a433184d31cd519b615682b1037216640998a610cda28e45958a6505ee00b4116845106522c6c0ad830f0bd22c34316831700b60c0a336c2bf09aa052c15682b10372106433685bb0cc6114c3288a67062a113c1878a628cdb17a4336843715e628ec17b84b1145d2bce016822d0785114e20c82bf08a5298615682b103722bf45798a2715fe2984258802d045a11440e083c313db17b433b846888a716ec331865108a6114418a830f161d055e4f989ef13c227b44e489cf13aa114415f8419028a070426a822d0cc617a40ab4e7588a60c0a739c3df043d37be1fd8def078539c6202822d02b539be69b80529cdb34dc0ac4af385ee2bca735cd73155539a615782b11ccf10bc024817a9ccb006c0bd4d4788b2351a731c40102ba34b468d4e618036022a6dec0590be2174c03c431f863e11aa0d1c5ef0cd213f206dc2ad055e036c274821e800b01bc6de4003800600140d186070411397e19e80c89cbb0ab41588e4e9cb70ab41588dde9cb3) (ReplayFast.packedGroup 6 0x4461dc83bb00c60c4a062c11f07720e9203ac9fb1c32281a007cb1106e62c92004c009165a01d40078009152a386450880c5146e04447008a24822311440e3805707ea0af4019811114822cbc51a83610bfa178c310862b0c4a099432185d50cee396403c846d14320e5c52d40c59c3228447008a2500660fd41688451038e015c01980c482230af41b3868d1a4217f203aca3d001f002454a80750222003c05a812506ba2c9205ac3bb0836106405a41258256386406683fb028a0ee41dd812508920c2a095ce19019a00c42f480b713e1049616189490cc618a426b84d304ca2ad472c8b30801f044422880570012386403a80cd00622a541fd814500de075c1dc83bb06ba0c341858a8d00360f746ad8a8308320b0c1dc83bb11a62334468834d05ba0d2c00741118012386452c40cd839a06fc5344075965a00260048a1500ea00c454a83fb150e2a640e68111089e01640664111839a00c405b89d280eb00c454a83fb1b5e29fc168862b0be629e40e481111cd62a74114807514dd04460e482351cd5033e18b841c818b0ee431586250baa0312066c3b90be217b42e980c58cee01e456f846c816f0fec69540b59602360c529409b88b606da03bc41b083228346c18a2880eb137c11b8a42801b050c2d98d3b0571002603b806f026a0ee41dd8a9100122cbc00682f705da031403a8b1715f227ac18b80b90f9e1f541c687d280eb01dc5488009001a0bdc03a8363163e01bc09a82ed160a03144fa83170172172203ac07715220024721800d952a2c4c0068525158100365898b2f16120d8c037813507760bdc4de8b07018a1f6a004ca9100ee2a545978a7f057a0fe40198009001a2c24589836109a60b4c31080750cc6051451640758776106c20c8a4f1b062bc2006ca9507f22cbc546803306c2274431882d2801300245978a8c80130f3c1e58a9100ee29fc0198a9507f20ebc1dd836105a6188431586430baa0ddc4e18b1313ce026c52d834f06a6003400480cd019e1f442498125149e360c0958075016e02d44f9818f145902de2e0831880eb00cc08880b700e904ae19682fc824b18842fa803303122ac40b1830513aa0274121409b80660fe41b082d30c4216ec1dd809b156e2bc46c18a4f031238fa04dc9c306c20ebc4c8849306ea14e401983f906c20b4c31386690c56175431086430b760f3c1c784fb0a42148c332857f0caa18e404d831d02560dac1a8409b824a026c20b83c4825718e409583bd06310d461e783cb06a1105e0198391066201d21bbca9100ee29fc0198a9507f20d8416986210c860f3c1b9835300120ddc52089f50c561734019841686ef0f3c5488a7f06c200cc54a83f905a61884321837306a6002431185bd0c4e19a41e5837708ca13ec2ab89dd07f2063c21c446587f20b4c31585cd0a4a276c20bc18f00a50dde5488a7f06c20dcc1dc89bb152a149450e43438776106c20c8a4b1b062b6a182c111016e174403a4301877629546c18b048583035410e4077952a36ac585834315ca00cc54a83f9140a2c8402c82c107720eec03b898d131e26043a882d306960d3418086210b72198c01e82dd15f501de7378033152a0fe45028b2100b2165c2c3898316520c141bb83450692266c3ab8077098e267203bc44f138a0b041d783bb095a12c42d78b19077e0d0432a865b016619f420b8076860b113c1fc83050c5a11924c1ca05164239bc73b84ed00de119c4c1899f133228da4cfc13106ee0d144cd899f0b4a156434e865d0dc2048441049999cde01bc1dc8999134a0d1c09883b902422b54411828f0542180c4878237155d260e5028b21026a0ee41dd847b13060d144d089851cf2268a4c1c1350776266c4c1899d1cf30cbc58c80c3068139de1dc88d3068a2342737ca3703922b521a1cb0b00b228142c78e7707f200cc1a18e6f05a218ac2ea8e6d00f228d40e48ad29cdb0ee41ca8e6c9cdf01bc737434386c20d0a73bca0500de163c09883b915c60dcc1a189a1073604844114e738d0a12d2585ca0500de2c245858add06c239be09883b9131e26441c88121103d39b61cd89a09cd70fec018815c9cd30dcc52d4afb882a356c57d4e5989be035411b821c954b101c55247d187720eec4c245d18ba2014220ec043083a0b7a2e4c3b907761f441a287d28b8b17142e485bb0cee0b7c1e3846c8b7f16fc31349cf87a6273a713c56b1c4d36be2088dae9c87163c1a1468d838e1a321aec3b907760c34185802307ca0d72713c3b9074538661dc83bb00da118c1894e0789be0872700c3b907760c34185801307aa0b5a6ffc68f0a5937ce1dc835e9bb3163c2c385729baf092c126820d02da0fc26bfc58f0b0e15c26bcc09d1be534fe2c785871b5e36ac208856e83cb16cc69f809d092e07922e8c5d10b912dce2d8848f027e0ccc5b982b89a6316bc19a8d6316fb1a1425b4b739af2186259bcdd70ab501567368054965f0ee41ac4a0589ba35fa1acc0d706b10d7e165835e93f328146c189f8965b0ee41dd8b2b88b20c2a593c54f021609e2591c5a70a66376258dc33906512c3e1668b0d9c3210da4e8c05913a10d461a8800904892bfe17c819c86870d0c1c58afe9607150c1c04aff87022bf61b9898e95ef116c2404af388b20c3a576c463062101de02c807695d30e8c08083ac95cf04041c4430380b2))) (q (q (ReplayFast.packedGroup 6 0xb241f08325814a0c924bbc5ab0b5a25da502c0a1009527fe2c6827713f127ee0168d3893f3117c0dc49f3810a030a4bec3d313e525360b5804a903325f440c828f129927d62818d8493e70f5425545d187fe178a1f3c2950ba10f861f083e688bb117418749f18b32165c4f5c05f00ba04da1a9c3530f31004e00880130161279e17482fc93c701a409b49dd81be00a220fc41f0852066a4edc1190121275e19f8dbe93a3082c12549cd825a09ea2a0c39d0a82045a4e3c0e70121271609d82930569270e0a68192937711140ce49af82820cc41e2499f87be0f94255499d9502092a4ccc58d0b0a15c24c1c10703690f9e1f384aa9293109c17e492b829a0544127412588be0492491c41f088d129622a8480857f129415f45a1841e09da294c5a109e214a248dc019004e0242472c16900951b6e12886da91c316342c2856e89d3054416584e907e115e6106824a8a5f053c0a685da8a5714bc2bc852a91bf0cfc06548d189ee13cc44a48cb8732236a463c065036922fe4d784f7122d21f627c89148fbb13cc27888568fb7384c72347d5824a06d403280c28fa70cfc22084c88fa30e846dc47cf8b560f12011c023003a02c23dcc63905f903ce079836e8a8315046d64103820604da302c39d053618123abc20b1ae91d461c38381020a35ca3a7c5b31b020f1a39dc5af07891c3e2d783be8db70a4c301404d9c82013233ac4191bdd17f602085fd0ce9015601680548d1b00d40ad46798b1a16142b942ff806a0bfa076c0f90cf203b2344c58d0b0a2aa2336cd83008e07c2331c91b0f720cc4495464380c6023231cc04902ed18b62d084f30a51187e30f88af04a22322314cdff0c2d187e12a825f1159182620d84368c07050c301421b81aa086a302cd971a820f1a301c5b31b660f1a2fecd7100a117de25585f5814a0cec06445f3914a238427988de8bc700bc2f145e582160e222f1c0510b8e197a2edc0a303e11746279825f195115de2bb85c98b920a5413e88be8b9322c414488ca8b83018404645a389f213dc472457f825a030a2bbc8ab144e227a2a6cb0d05a10a8e43f82a30fd914e60a685768a47135c30145219c92168a27fc58d0a9908561f5821489f70ffc52f41ff87f207fa251c3330bb5045e09e81168693107c1a4412f81b204ba186c13d061909160a0824485bb0fec16e446d8062283a232c3ff1a3510ee0558d0c887304fc6f1441d8282362a1e0c3b1078102de01680b6882f127458d4415806a2a821e6c13b1bc90f1e2d9861e877b07446a84385814a340a1bbc3390fb90dd61dc887c86d70dac1ba873b05021b6a1bac28305361b0a1b5c7230e9e0a3c362435d87f2197a1a9c8810662221a1a8c4a30361034e06980ea869f107c210859c869b0694593434b82020e121a4c45508120fc21a3c16b04990d0e0c88e38863b028409b431b8292060c0bf8ac6825f04c40978df504390c661dd80a5026d0c4e0a682c7085e14fa186c3911b590b0e231806d07420c4215fc4a107e1091604b8335118e358a0b1c5b30d11026604c8333091e0c6a0a5c061036d05161058248822b04f408a41118b5626ca005c1d1011900060008dab14fd0006218800114e6002c0c6800913ed002e539800107f210c400489f71402002c01a822f0bc9002e2188009138d00060008a051519000615e84310016000451e8ac9031a04441178ad682230fe42188001147a00d40ad85f10b9634cc4f8400b801629cc0c68a1480170af400583f902220b3431585cd139600bc699411187f200d4169862b0b9a34cc4e9400b857a0d84088800b028a058c1108037023e02d40a34145844200dc50e8a37023e2884075822301aa2862088c02f006a272a005c36107f20afc03b83b902220b0c2dd830d0cc6002c0a2814b048a28641a282370e1d0c3603b83b9068e0d2426b82451246010411b89d685870ee42f4815b058628da088c3f90892113c0888a2d02b6297c4f343058cda17c215ec3bb1506360c52240b581aa03aa03bc419083602d42ca83bb057a0c141808077044a0c346c1824d1932291a186c0b5083201dc1178ace860b02d4119807685bb063c0ad42c3823e0e92121c3bb14a2360c57c40b5816a106c20c830d0b1e161c21880090486035411b803701d6047c28580010ae502d620d8419057a0b740c8830d1be60f1c20a843106021494004824300ee00b40ad82c30be217bc05a85cb0cd23854182831306860d9457c4313878e0f3427f430d8b2a092c20d8419057a0f1c20a843100ee063416e802d02b617c42e58305149a014c01e819d02f10c166ad803d00a50b761dd89e31b062732161c419078e056c2f885eb0bae16f421d84b105860d0c17682f715e90b0e1e382d0857b0eec55f8d831491090e1dd89f8840f0f941eb848480ef0eec03b400180022852092c0610369000600081251c4e058e562822f15a904960008009077227fc6a38163024a2b041178ad082c72cbc561822f15a5049654a83b906e604940ce8884828f051c112822f1545051e55d8229153d04ae1b08afc8003058c121812b152a36ac1fd8b2f0b2a0d0c5718a4b049a2af464c8aa709ae034411e82070c0a18242fb85ef028e00040ad42438776360c0b1812b1b562b6c54a89df005a0fec0ad85f10b9634cc4ef416382562a541fd821882572a54092c18f13a5) (ReplayFast.packedGroup 6 0xac46cc813701fa375227cc915112613e444d41f9829a07e22e7c5dd0b9d22d609f87fa915b22b445c88a504fa22d245cc29104fe23e2456c8c31936240243dc629057121c621e84410a7d219e10081d490c716b4419c14314a920c62c68581099500060008a94902310241ee84468fd70a0c3f5480d8fda21fc147886c8ffb0a0c41847d5901a252a091c38d02451f462d4897685bb00b416e446d880211b22bcc51b0af11ee62a187d08c7310bc31c43e187c21f543dc896e8fab095c131893e8f73096c498473b95061cea166cd2105990fbe45c83ef118a06fc5cb4781919a235419788d68ef31de43f7477b92da255c14088268ef321bc14088768e1f1dec3c083450ef11bb646088bb0ff11b9652784a68db310242404219880e0862081c967052e207a010c1030042237a35ec43510511a962d78e730e1d1a1e05180c28bcb0a044aa44cf90be0a043f441038206008452580c3013e028405180e715322772108c2111111047608e8b4e89570fec020804c87c720ec4228259106d0f86445887704b2218a081c0210206117c06180a30fa9040e010810306760f842ed8a9907c6037c0738e3b01850f8601083e109562b7c05080c2895700842bf858d0b2e16142c981ee87df22e40e088c486fb32345af818f17890846443832f110106360c68db083ff21ec4338259112d063634384b480b7016c73a4125899e2bca086c36706c22dea081c0cb00431634010849f067e257c23d8d851c2201f40ea823713fd0156131825b1159013e0c58b3e804b28ec552402180421614012858d00aa15cc1c583e11592013c4918503010a040c54c883303061af437681430dc9040e0ea845f029e16142c6857301060b5c042807d094e2a741f881b908ba109c17e80c102060e946b985e48043009402a83e1159210a40ea81eb0042289a02acac9009e009404182d700fa074402a85db1532252419d80c105e20f8c02589dc80ab0f842818593029a10a45228aaf07dd013e012804f0b1a16142b781d10bb62a64041823901aa05446e38e3b00960bc4064404f8b1a16142b78e15004a16342c2856f0d4610a40e884550ae202140dd8ac907c2248c092833b0956013c05983a5164e063402a8bb5178e2ecc0868bc2831b2d845a88b5d169e043629286d880ab01540c58e34809f16342c2856f05e21a8c214814d0ae2021403e80830376088405985970b26291410884d1149e00f400e81ef021a0df40278b39176e2f1c5d98bc3177e00bc29283650d49013e0278b6116aa2d4c5ae8b4f0a4a06340ff404f805a013c69b815c824b10a417e8acf0f71047608e8ba903122f6a08ec18f0302304a012cac91a1216642cb8ad715ca009408e8125018204da092c3e11592248c28185990b2e0bf41638125003e2b52092c2bf063a2832012cac907c2281c5728af10716248c48d80171022049454f8a2310e22b0456287fd004a10d45ae487190e220ec3f288431b2a20e2578c3e1023e053448d886910222b7a572ca070cf12b7e214817695af281c4704ad585fa109c2fa89e6940f2b2425249498b32384406483190146281c22a899f09560f8c1a48948959f12a456746a38d4610142038c6c959f10a43364ac992be1a2623e868890e31fc44388878958f12c45af450189aa14020c1cac516ba060c59c4ac5958a350c5d34ac5831e06046054a6596ba063459c4015802a29920c1c18f03062cfa012c02512d92b0e269850095832b045b78b3b03062d0a560cac117c606245d54ac18302063c60c4abf96be2ce455ec1c116952aee5fe8b4f03022eca55ac6951ab12ac66138c59037a2f0a557c237049529be2828a6e954316342c2856f0d1229be2818d8692fb32dc608818916cd257e072895e809b00b402645f7808200fc601441f839a35b21f0c3e10bee275a1f0ca6f0bea107c2fb83e112fa03940ce82fb0196289c4af4a9f95422a7a554cc1f03822eda550cd05185206f45e24a9f983a316c0e08bb4953b16342c2856f0d12140c15f4a9987c20cec5034a838b5e2df253fc6550bba35e253cc391131d288e2c68585164e0e942b948bb85020a5c45947fb8b5a288c15c428b85162512012c8bb0ff609fc4074017802e009404845f78bee29be05189bf019129a62d882b885ff101c17f4a5f972a14945cc44b58b6212d252dce1513cd17de2fb84bb033917de22a841f0bed296638786858d0a12ca52acdb31b3515ee2d7857a94a7050c528c5b31b6922ee14b82811175271e4958dd6930736244c18d7492bf27c44e3436d8a260db2406c95f05060a6c406495f92be0a044174a4f834a083c6c4496380de074a419c1a503a908462c6859300522914281821109d7035c27548118b1a16142b786890a06129a337c66f05060a6c408466f90660a044b1462d8c5a19ba4fcc5990b2e117c0dc89f900ca04da526c4f107323552144c2891289288e511852a8c5b288c3164a4b829e074a523c3d7148d292603081d49367288c4d94a4788aa11fa3e7c1410f9d291622a8a4388fa0fc24fac58d13ea11ec3448d86946f0cd44b64a278b3216342cb85850b2607542b7814f0a060afc22f8d14943b0b9c0254a15802239823edc39d0fb527e603489f887c70f8c1f484aa940f0b1c50341038b32165c0ea810313f1252e40b894b051e25ea507c2831011283621382e8940f)) (q (ReplayFast.packedGroup 6 0xb1416386cd074a0c346738cdb16f2196402086950d1e100c1fc852682230eac3aa40bf8ec20f1c1ec83eb022202fc2998126817f1d943a28111064a1d541cc83bf0cb21a3c29482630b560de429382a50cae19ac32a80bf076e156c2ac866505320fd42478493092a085a1f5c1230eca1444289870d13a21cc21ecc765064a1d540888399077e1964347869f0e350f1e3b283250eaa04441cc83bf0cc218741e3874482230de43aa832502461d9416482cb0e7a152c3c1838d077e1964347811107b2107438a43d986f21d5416582c902461cf42a58783071a0fac1ec85070efa0d1467e864581ca0e9a1bcc765163e1d5205fc761017e1da2093c12305920b2c395854b0eb902fe3b283250eaa0e641df85ab024e2c5c322812306721b7439586a70e0a1d8c05f86b2824f1d5419281230eca0b2416587750e5e1dc42a58399077e1db432c86550c9619343b58513068a0dbc09383788d3f145450385288c8b1d543b28b1f0eaa0c941f583d90a0e0b2c67a83ab9636325a192c755064a0eac3b28b1f064a0fac1ec85070c8a0b2c34f8cfc8c8b048c16482cb0da61b3c322469f95f60fac1ec850706c21dda192c761164a1da4590869f153a0cb41f583d90a0e0b1c16482cb073233a467e8317164e1dfc192870f066a1aca593c76b068a1db2592cb1b07452bee09182c905962bec3b28b1f07d60f6428382c50596325c66f43ab82460b2416583ab0e552a761f583d90a0e1d9416282c9153a2c7c6694a9d82460b241658afb07d60f6428382c916420b2c677836107462a72590c765163f13c43b44b1b82460b241658afb8a961caa54ec2c505920b2c6688ced06ca33c2526c2fb098d281e12c87448eef0b141658c8b19060d9463346f999860d9466440218042132a091c76502461d543b0874503cf14d40a18a4c82471da437c81230eee0e2c50380f50eca2a740f381230afe281a37cc12305960dd436641e782460b2c1ba81e70d99107612f874483cf009c091801905960dd4045877707161d943aa87610d6616ac37086610c3a1d1414081e7083a1be43b1847b03b92a763a2806f0b5a0a04531453b871a1d5229bc6650a6e14ec33940f3868a03ca091c7650eaa1d843ae81230eb102fe15d8141153a02fa186c5ab06192a760a08a9c878f0a5412f83c68e1b144c38649af873a1d3215bc5a5056e35044d7468d84c61812322c54b0e790446088877c8c63365c3a2460797660bfc61d40d189ae03422fcc035080e19147344209880e1a32068c0d104ce082430385f886070c5c57d863106050eae2a583aa8a8316942a04b03880e056236ec2c705921b72503c2c90596281a05ec06f01791dfe16382c916211b7619d83248da71b4c3bf86dc877f16ac1df4787828215ea3bfc78707221e0a3bbc2c905962c0a36bc48f0af51b4e3698397073a1dfa369c6d7071e1b4a367c6cf073e0e743bb46cf8d9e0e6436b4b19841608e258bc4a9058e0b24057832a962715cc2c684c696231274191469f82021a7a586c0af1a212c0658088869617143c31d43e79076211c42283e710692c261cf8824949b0a0c5264b078ad2158c2ce4b05881e203a312c625066d2c063f7860511192bf62da89ce88af0a0c723445588aa115c2ce496187322232328c3d30ca120662038dd0901f129c1f8845b03e91ff640c87fd101e0a6c4b047fd85021ff2184c0a906112bee01982d095cb116c57241a987ca06a2187c0a5013e0c3a57cc03315eb0fe420d854c8f271e5c12c8792949329240ee4af18b06164c2664aed88f60752572c09b036601940fb43098612343a4f2c40713c9052e22d81d10295096e12d88ee8d071a0c5e281c9172d06a60d4866695af0dfc08d83a489f3088427c4ad582ce07da567c39b02c503b61cb80ec840b0f541024ac983fa324a562c00112352b066fa821e8dcb0f5c23f46898d121b92557c40f0901278e60d8c2d04ce30e207cc5a701f20e5c53145a18a921682342c3350d0a358a0d8c1b100ca278a552c2631b3505fe0bf8181169d013e0278bfc953b16bc45d83351be124c63ee885c917f24c427288be862311641884a9987d20f6c24248db9532236c14188b295330a6413f895a9507102423f8a5587ba0f5422341f9829e07e24f6c40113da11b2527c28f1289291612b816117f9290e40f8997073a2642511ce1d0cbd02de1fd818f016e37b4556464f9176350453446498c9e1922084c1091445136e2da85068697136c26e834a9477042c2a78276944f102c2834a23820a00a2506ce050569281e2a183888a97042c6e645478a8e152c1f849ff80d60c424eac5b50add26ce01c8063011519061ee84808c6718f43194555839615521dac3b50762266a2e6c05d00c6343a028c0510b9a19024bbc03f13a9246619a833312311d3e0a1874e92bf11cc6e4495780da2bb24a5cd0b02f521f66ae815c89cb13c443e44e189ca13842ce494986c62f9a49fc36517e524c64cb890d09e62652491caf308d6029c0fa463f884a05e2312c63f0c49246e26d84d90b3923e609f85ad13660ae215bc13f05320ada0f3c13f04fe0ada04ec09d03cd231623a8a42917716bc45d48c38b520cd445d86590cb61a3c33e85270afa12da45dc141066a0f121aac355071110ae215859c825f04bc5e444f991a213e245cc36106ce33fa449c0e301ba) (q (ReplayFast.packedGroup 6 0x120454f40bd817a02540a8814f1b121c9c13f8740817b1bdc05e83c101ed02f605e80f90e8209fc13e8241022a1bba076cb87037a2dfa05ec0bd022a045c05e811502a2053c04a8d8901261ab439a87070e6604fc2488291066a1bcc0768a6904be1cda08bc093029e09fc13e87110d561bbc389827b022d02f608a874b02a2053c04a8d890e461c2414286f50d5e1d240a080930922025c0a78335117615ec32d8467090e02f40ed41178286292c0ea806f03f1045607280f78e821b240a8814f012a362407b82810e4d03de139871901f20eac08a811701ee0a9c05d809303c2078c1d880950556053c134823f15da09ea153c143027a1b1213dc5b30b5e1d2a07bc273022e04540a8814f012a362404982ab029a1ccc36a871f01ee02ec12087490f0a04ec2d88491076a2ffc0f0823e84e70544132c14d049109061df8094822f04540a8814f012a3624049814d022e1bcc35f86fd01ee04f412080bb17fe09ac0f182650de2058437a4265812607840f183b1055608fc2d986f4848305440a780951b120fac37a41618762024c1558151029a16cc6d1861308fe199208bc11502a2053c04a8d89012606843618117052e1c8a08bc017078d045607c8741022a0a043644115829e307207cc151029e02546c48726812b02540dd814f15322a7a076c6190cfa186c2ec8093029e12d46ab8438817f09f41288ac8812b270c04a40bb82a230ba04ac0ed012a1bd438086df0de61bf42d382830762368c309809302a205340a78bff183a05840f186f108fe0a9a04ac0ed012a1d043b382830e4d02563a08767017e024c0a685a7012a186c30a85d90cd603e43738a4b00de1b2404281150d6e025c09f80bb17fe06045da411587321d4a04ac151029a0acc6d180950dd503e62d380ed029e03e4497855c81f314d439340bf81da043c1b58767017e03dc39189af0e6502fe076810f06d61d9c12080f90c361a741e68749017e053c39187490a6a169408b8d57058903e62ef80ed021e0dac3b38241029e03e43a48963022d03e62ef824101f21ccc1ce811481f303e41ce875e84831bd437986fd079a03dc1ce861b0bbe045207cc3cd0c2a19ac2d380f7029e115c6ab8a6281db1d9c0a8814f04e603fc1208093029a03b407c826504f62914362427b812605440a7827301fe03b407c824104ca0584163829b0e8e0e5c163814d07523022001c4d70006148a132c71705361b0207cc6e305361aea076c09301f209940b080ed0dbd03e60a8814f04e603fc13a853104820b1c38b86f10e3a1b0409d839701f109960a68bab02a2303c0a78bfb04e603fc13a8531058e099413d82a901db05440a7827301fe0b1c37186e90d76169c09d80ec81f303e46ab8dda855309941638151029e09cc07f814d17f603d404982a90d8a1b442d382570566186c30986110bba027416585c306f50b2e1c786d4855305340a7815104e603fc16382a90752305a154c2c7072e1d6a13dc6f50dbe1bec35f8257072e04ec07c82cb164600c4116840510fa2aca120c151029a053c13a858b049d07e62338110838b16941e2409584ae092438f40938e0605340a785db01261c0c1ec84930681024e3818095012614bc20e81f90662124c35c40938e06024c29786b08127071404989c30dc5071604a814114a207140a8814f1866099c61141c58e0602540e28151029a053c724869b03e216344e6873483f30f640a6814f0d361dca0e2c14114a20f640a781f90e5a07143798a4b03aa01bc23384a2838b053c12084a3038a072c5d74241829e070c0e48bae812b1c0c1ec876f09261e1424783b702a205340a7852f1c9207c435b841d0b26163404a812d125609ec38f87330e920aa40a8814d029e16c409f8c331846301c134823f84d608fc1208d28892705340a7869a81271c0c0a6814f0d36024a23fc511049d024e38183d90a5e11fc049841d0d720cc43b94093829a024a23fc7030a5e05343c28093083b1c0c1ec847f083a1ada23fc70307b20cd4199876e883b0cbc35a43eb87d61afc14086f287d709fc14b86c283f305440a7827304ea04b42c681f887b302bc25481f8876719241d9418d828606321e3c14f1c5d03b60a781d503a6119c03780ec817f178405f43c1810a292a1dfc14f15d90eae0a68bfe817f04f41ce8661017d0b1e08582c6870705440a78d8886f32604197899286df006406580c90142371a1b4c0190d110d160528e5e864b047c031c0631b890c3625e84c312350b4e20383f917850b4619a87aa8597169c59b82b285930a544154139827a04ec09c87c0858f05440a7854f04f50b161ce855c85770e241c185430759085e10b8295052620b210bc9210536200a0bfc8910fe221e43028894824f102423f412388060b4a088c3351bd103ce2d9883281e3146407940ef868a2a32027c17f009d02fe2d28dac80e313dc12f88f8804f00bc535401982461d9401382bb058a006416482cb0e561d543538761024e152c29d87590222144c10b86b302820f0432c864b0c8e02fc1b786cd074a022c07780f119b62e9401980710b721884168840306d1085e08887590ec2049c29d8217017e196431840bf82461cac07f80bf0eca144c3b081270a761d54325864701e61c6c3ab870b09ee0da210bc0b30eca1d6428981110ec2049c29d85ab05960b24091872b0a96) (ReplayFast.packedGroup 6 0x1354202815b0be217bc2e5866909fa149454a82f51a662b6a062c4d30a3100265398dab018a00241dc800f152209dc1d18551074a088c539818b1b560eec17d80e51caa0f9418580c684ef003c7138a90818f00b400082f504322b345758add15b62b8422781cb062e01042e28d328013031c0048a028447272c0078a9107720ad454a82f51452010411182f9144a0bec51882bd148209dc1ff8a3d0ad61914728427784ee0a7215ec02f0002003c54883b906ca100c09182770c4e27dc334811f1a5e2b0a15ac43100120a7606289f684ef02e434a40c5801e0314548426d87ae111a111cb2f146907f6000830115de101c0a941c7805a37ba0a9c02d0bcd053e1ef850c826300b471b85c70261051e0e682fe826b34dc098c02d007e0604029400194e604d40a385950002102c4ce8130828f16540af824d026204d609a8a410462288209ac233045e2b62098cc99028e28641118a2081f70704515400384ce000a077c0b914450336202822d0a01031e54a800112ee0d7203bc1430a26115a03ac399071a238a007c52f071604c42c7858706f215c40078573024207446b58e591b560b5406383b907762cac03a8535028e14e203ac52300ee0ee44d0838b02620eec0908d5300ea2a3203bc96b1be607f44aa80c71222266c0078135054a01dc13e89a90a2616b40668613138a0ad4412813f13e61f1a066c3b9134203ec29e83bb130e04d41d7860f0cca09b42478497033e269c6b288ea80ef26a42ca8259049624ea007c077001e2444063c0e50a5d01d61b98a86801f031c1c5858f0b0e003c2b68378801f0ee472580c7077201dc4d088d501de01d40078e19019a28f40e38a10801f003c0e6839c81df031c1dc8077134223541dd8d53001e0e740e58ad106e62b4a03aca0b13ee28240e0837300e9031e03b88d501de0ee41dd8b2b057a031c0fe8955050a053c26e8daf0a65053e110875f02a6053c49d41fd8b1e04c413b4153881e166c2c785870b2a093c24983030a11053e46a8955050a07f455140c7857a0ee41dd8b2b00ee268446a80ef0b1e04d4098835f1cb232641ce8153110e053c2988825053a031c13c83bd140114c60778135029e0e2c09883791bfa0ef4090439d945a0dcc51a42bd8a620de2063c009098204d40378073018e1f1a03bc0ef095a0e2c1dc852f073a039429f817d088a2a5429d80770a82151c1fd84370ce2172c2eb8a3313be00b46998053007e0af22a3cb2f0a7115062c7858707720eec596830b1c1615b229fc3b90a6a0e741dd853f0a8228945978539146a2cb470c8d5306c228f450889f7038e233a2a0c38b0b1e161c6d78dab0ad914fe29f838d11a6054c442453f919e054c441453b8b2e161c6d782f7098914d6487838d121914ce1dc8ad1159a04ac56940ef81de0de61dc818d873a26844d58393132103be29783bb01de039429a84670a660e344678993130224341bc8967091e0a440c645338772234c4c7890f12d20a442994539877228d4512812b145914d61c58dd88a670ee41dd838d134626144b4832f14a514c61c58d7e81df0ee44d0899b165e03bc4c8439d873a0e641c689a4873b265c1c7898e872f0e744d589a1072e20921cec39d10560e3c411439d87220e744d2452f8772148c294c529073629e2294c823071a207a293c3e507ae120226ac4d309aa2b8c6f98aa68a4720947368990863716d470741878636061a290c5b508f60efc2654519880e00d41b2868a89ff01cc6a444d7893a0ce46e544ab82a2053412486f0894f2dfc5c4822d1731128e2d784b689432ce47118b4c88c7042c2a78e3d06b609da036c06d08c606d224ac27f14a5087610e8bc88927057c6be8425000111fe056802888570fc40d68aab054d002e030800a884f017c4ed43b3884e10aa078c3b301e1115e12f862c80330064407441d80322c121f8c01911890fb600c8e1e835300640d443eb8032151a084c01902110f6e00c889287b3006443843cd8032257a1e4c01914dd0f1e00c8aa0878300644e343bf803227d21dbc01913b90afe00c82be869300641a443ab803214821d4c0191c750dee00c8dd486d700642534355803213fa184c0190d210c0e00c8d9c859700646c342c780321a5a162c0190ccd0aae00c85388553006429f4029803200a2153c01907e109ee2a983c884d70ffc34a42698c7a0cda120c0331705061e0a48a39030e286a11fc58d099903e609e80f8842b04f42a041f986c217e20f1c3ff060507860a48ac483bf050c32741db8156239207bc3ed01ed061601a8b0282c32764509414f893e2b5208bc13f14d1045608283548223128418440938032077c0498d9881f316943ed40f78a36085205ec18f095502ee0568a1c812f357c336404f809e2e9c5d9818516710256049814f017a03e46fc8097012a053c57686f6812f02ec04b80f707821bda05dc14f012e03dc1e083db07d2045204bc14f012e075423381d30d6202ec0a0813f0e9102ee0a680bd17fe053c60e80bb14ee01bc08881170b5e16c43a441178e9616cc3c241118126078407c826b03c609a405e82ab047e04443a5872102c21e12088c09302221d7a04bc0bd0176045c07c8093055605440a6814f0d521bfc37a8097092204fc2d88db1183a2ffc53b861304d209ac11f866508fe1bc208bc0f9017a024c0a78df8822b))))) (q (q (q (ReplayFast.packedGroup 6 0x8ec255833f11be370c1a7803709aa0922181cda5030605f431c833f11be1a84180ce1505f90ba6130825d11910b361dd817681031104153407b80f60204014404d809a2372159c28f11610a7618e8e5484ef18e417e425d84ba098c48a4257865a03ca101c54513a9070e28985ad0c520aca0d0c8a1115618143fb405580aa232412b88ae83130ffc16684688297057c0ba8051829209da026c8cb119d003e007820308e216d446f80950b4e12b4059833f1c2214ec180804d031212ec21e814b0606153c6d383bd063a0a740e180c91c2a17d418786a305d201441f085f7156a06820c4c33f11be003c101853b1c220c042da84cd0936127452d404d867e14ec00782030b6a237c04a85a701662ed45a88189097610f40a584070606369c18e82b517fe179c62e8181080a2f740264189867e080c2da85a7095a02cc6d4818918b1052e25f840909823464212814a8407003c2d284c11c2212fc20488df087a052c1de83550b86003c46f85a50812130425f843d02960ef42d384ad016630746298407070a313c101805b18a1101e5a88bb505de18e4203818117fd169646f800f067e384429d85a507b60ef22d2c33f1c2208fc2d384ad0166368455882790b8606265da8b510b4a0fec016863903122ffa14bcbe116da063c66541e584fe0a5c40441a1909621bc0d081e48bf3103c2834271957229740de8a1a81b309c406c821e8baf04244ff45d196d232fc0c78bd88a53259c5298990872b14a44d08991072a2092280c88709c31fbc1cd888280030bf400089e683fb07f471a41f9987630fc6228c2d188607e45d94337960221da0bfc99702fe259c40f89950d1a264212dcbb718da08b4618405180a22ce2129c25304b5003e19f800f09910c5e3f987e904b21fb20c4c1890a0109ae020826a84d30f4c1ef8506801f0bd4007405b862e0cdc319805a801f003c639838505f2003c5e2833f18fe12b40598c6b1466188c31e8337062e31dc134846b1b4109a60dd806d153d003e007833f087a169c6a78da680a32d5c5aa860f16a5003e17c826900a2003c05985d7174e0ffc01f869484d3003c55f4051801e02cc2fe8abd001f003c2fc8b3905ea06ec68c806d095a02cc5db8bb909c22eea007c5f9001e0bd468c81bb00da12b4059802d04d217440c08c5f00a23182134cc0118061384602400f8bf20bd468c81bb00da12b4059826916a62d5c5aa8035001e3582134cb45168e2d2401a82691ac117e619f85f88c1f0c5c3128a328bfb07045fc85d70ba300fc0c085d08bf32ef462981cb18fd179e020803f1829178e15782a70a8e0ad412545e19222003447f44e1862e13820f2c877110e22040f2884a8bbf29fc6ee45db910e294c43b439d93fa2a5c0e68a1284b70e7448a826304b51766435887f04b2226a2ebcaa918d516965da8c5916a2063c2d245c7976a31640c78b508b8b321c62285251915170e0dd88db128a0a344b845b982da153a2d3c8df13ae38542fa833f088a0bf46c181968b4b2ed462c8b51189e0fec01685fc880f2ed45ff8b51189a00fc20385e28b3b295c0de8a1283872ef40de8c2281db38bc07681c903862eb22c7c1bb1cb6163a2cdcc39171607245d9454f88e211dc154854e8b2f1a0c5da8b8d039a316a2cacbb3043230ea010c5b50041163e52b8e3113f9161e2a3824a8b031024242430b8616064a2a4c5a90a590c2e212830a876f039c1db4427806e109a111c2ad0412088c2a4456d8b6a131a048c34f012115761a18d728ab704cc061423f8b0208fa2acc3bb02e5153e2a3820882f301140bc454d841209dc2a381788a93152415344d389a625e22a5c33112c9151e28e851b054d150657281f28a7f1f0c3db453d80d2026a29dc133019102c603280b08a730de41b984848a6b0bec0654533812a16d41ec856e8a6302542da83c7098d091e0af8149056a091c1bc82a689c30ffc312865e829702540518019093e3684708829d02950a8e151829705321fd2134c623062e09a2186c4770b6a0c342af84e08a5f106428445238aca0c7228cc32b06810d5604a83548a130fe42a64501807e106c4e4435586aa09e227ec34f0119138613b82a689ab035401444d384aa24d224bc61f113a228412c891487030fac1c044938b06164c2654457936e31220dfcb91177a06fc611433d867a347222ac2af026d105e06f80e701250f6e0518136820f06bc0838de103e90eee022813681df00bc07743b981a6046409b43b38a8a15c21d7c0af082d0e860348136873b094c426891504b22142000c00107650c36000830c86f3000422a437380022c1a0d8c00103610d7e0008ac086bb00041ed434f800227aa1a1c00109c10c76000891a861700044a540d38002034a180c00106390af6000834e856b00046fa42ab80021f8214ec0011bed07be00081ee811300040444277800235f2121c0010555088e0008d3c841300042ce4137800204da0fec34314c9033e08083a10241031e09d8281141a363a028c3170082014419b400f9a4a033a004c98b0f960cc44d4400193a6003c54883b9074634fc0048a730446062c0168001018e08242f885cb048634cc0fe4243800229cc111818b0772003c54883a30aa2031400082090be2172c203802d02a634cc5978242818f0ee40078a91074615440048a730446062c016800115de) (ReplayFast.packedGroup 6 0x88c1a2835504a604d21aac095049a146c21083cd092504d61a281bb009e2ecc61d8b4f17fa04d40c24345868a088c0c9804f000209843418798868b064c1118001084e00dc046805d069e115411dc25314e1088e0c9804f012a039411185210476077423984bf081212ec04a843d0bc60d1211dc001044603940c9804f1b8a017c11d84bb0812173400080950a4210f41d6835306aa140413c8cc68447064c02780e50002023c33184bf081212ec2338221012a10f42ca83e1055e09242a78223041603b41b54663892620f412686628d5329f410c8a12874301941d046a78596132a351c7ef00e61e62111c09508b6088c57246a184322dfa34dc11d095a30ec5a78bfd188e2e2c0158af48a1304740cd8508870b30ec5fe8c4717660b4c20d838481f31e743c487a301f21e52181c30310ed142600084ad0d3614243cc4667812a16d4333469f910e22343f780f910dd142634f850901722d9457c8b408a132cd45cd802f0a122e1234fcb6b01722e7a34ec067026d142620d8b9f0a122e6a34ac69510fe0a4442e469b92fa32dc6558c1115f22e7234bc8d5119a0cc43d542b7907e225443c88910f360adc4474695853e0a644284391910e21dc3f788850722058a348c34f01151a3640f89670502254a2d0c31d144d0d5604a85a106aa06b4153445388a608e21f1c3a50aba0aea02ac05507c5106640f80730f89071e20c81c682e3014416640bf8a8e05c41264089907620dc41a80bf107101860308e5d0111198e1f0845685d31e4c3d0425d84ba0ba44504435994a10d43318c5c8d170ca40568dba8d132ef45ac818b18811a0e2ff8c408ce30af415342238a8e088a337c001011d19b61258d6e8af712442bd466384662ed221acca518710a5615f8322843f0d7c523821e842f09e43fe866d086a085a144c28912e10a3e13e829512b5085e331894f051e25fa03bc21700ee2402335c95b12e20a0441546058cd618144ba828f128d19b613c87fd086a19ba335c60505360a044ae43338f7e0ccc4b2466788f60efc262465999ae00945f7432f8cb20cbc3ef833313690cbe19783350fb119960128bed06ca2fc2068ccf3185633ac0688c9e85430a8447f88010536245a0c4c3cb03110b265f5822b17990a8616489710542204a164c2930591198e337881a8cbf188c54446598fc6270419889b88caf27945de464f90a2180c42c4645909e191442c464d90a203cc42c4649933e0c72320c79110b60cd442c46238c82188a30ac1bb0c29191e48f800d1201191642e80f90fcd19063e187c90662262231ec90b12260cbc488453f8cc6246429f463390b22154197885a8c4b244c3da8335122101b6312806c8c632ecc0628c4a8c5b2c2c719462999aa0d8c66c45d7806a175a313c86f10ee0a0c44646259c6611aa311c7c7130e0ccc4d342d191ae0b4446a462192ae28ec530461f836a0fba30ac06d07dd09b61ef826c8c2326443e283351325183e0e9845b024d1816405882d050620522fec8110db10dae3f28843108e03e441c41f786d607da2fbcbbd004a318a2f3cb951786072462c45d780662dfa2e1cbb5043231322dcc8890f320cd444345ab8d7a209a2d3cbb5004a31322d2c3d30c81152e2a3824c8a8b0f9437244e792b21dec21a8778812f18e4217809689ab146c28e83cd1c89107672b807900b230820e3c18f038d006604a801887db025420e40fb880203ea1b4c38306d10b1672483ec83530f540d44107812a0b12053c0a7020d12ae2d586e081b3139c06c449b88ee11c404a82a680a3057c0284469839a27b21e3c095078d11763df854b12d5101e06a824a867f2edc63581cd171d0c064c8898106621f1211dc9f1069e16242654115822a08ec14a829b1009008611a822b17a1000619f80210002237c20385a7012a0dbc00e845d08e611e40e885471b42093c31c8dbb0601117601084070926092a220c09506f50996132858684c31104130825f04ba222a130c87704c225ba220c85304ba23fa203c33f02a2000406a836e867b12ec25f84250bc50c6e5eb8819195508ee48382a1102d0456417897b052624b203bc97505422052010c021088a0674010c23b000211ec03b802104a501de00088df00ee08ec2038d6f010601f4042847b0b6a0cf419f843d0fa60bd418d8831093211745028abb0dce0a9c0148115074a1404622440780020cfc69a4077800201dc11dcda507c2101c11d8d6f157510de2eb8136880f000446f8085068908ee350840711be00040e8833f047e08ea1d4c0950751101e00088df010a07f413c8c3903fe0eb40078c568607214c14a888c84f30c0c13c43db90da217c12c8872868b0f8419b4021867e0082181c80d05360a0443a42798fea1fac3f6423b9c2209e203bc47b0d4101a603481b8801f290c1cc839b10550006000833f06060abc4e180c90196027c050803700ed000619f83031386000400780c9013e02841db849683430d3c1db4001868a0674000407786f60242000c33f000208ec00788430476003c423884510761b7c0648dc31082027c03b83b706f606821dec5b502be05240a685b8868b111418140018a76370c46f83450b6a132411f8e15000103e614780f8870b10dc6f681848607003c41e823b82fa0c0c0b0823b084a0e14213857e870b0eec1ed8176847705840078abb00aa)) (q (ReplayFast.packedGroup 6 0x11f41f882af012a039c2a586910bb210a4301404b80c600a411c8daf00960f4c23e840902ea060c331404b82520d6c1f08c3b1886312c1b28882805308e46d78063037600a4106820b009602fe54183ad1aee0a5c10b83eb0b8e0e7a025c239041a025405f402984720ac406a82211b5e06ec20b813701b200a432885450b6e0eb410f851f04120d34254839506820d42014c2390562105c09b80d901ce1a441ad806307c203546d7847d009608e411081bb012a074c1b481fd034e114c01484e3007a031c0298882818f0ac41c58373018e12a41a086828097111c39c826d0846012c163412983fa1ce402740bf88ea11f405f83f0817705ac05d406989ee1352031c09502521abc157806303a2116c30786b108fa0fc4132821313c201a4032813680c7018c26981d28253018c2698daf0d3206ec0ce819303a610fc17a82fb02f606947198e2d0d3504361a086231881018e03185450c02039c348860e80a70a8c20a81550be2172c029810d0a2d019e0738095076e04240948067060e04dc311814914fa27a4517858b0261018e2a381d308ea08e406a809501ce018c0c9826f0a4201a22a3cdc500be018a1e0c5470781018e073847d08ea08e406a8095033a064c21f83f109d20834107806303a6148473281b88a43069c3244063942a018c35282bb074a2662150c2a10a41183e307819c814f029c0d28dc503a51ac621f816d82da0662357c16703251ab617e8e6703310cce199896c86470c8c31142bf81520afc68746ab91ea241447780f1120514665ad80b917250bae17585188d4b0eac0bd432f865e14fa34fc0a9065104a60848128818f1e243cf8795018e1e5a062cc8118c6031463c45e5866e179234dc53f0bed19be6298c81046a2ef2332c66510b10e161c2890c8ccb215c42e87dd0732322a324c16900510f1609e83c48c830cdc486460383a62784530806508391636137855889f304846b48068842f09e410b84f9086d13fe6328c6d06c6319a1b4c3691bcd13ae5e584ff176208ac5e341f3872a07ca253c55f0aca140c02843178aca192428640c78b62031a167c9010c06247a12dc2ff18bd07c6486825b094e175c0f882ce827304e418b441d9c4a0d020f9c6290c8107c670d841c820f07cc08381f10b26163404980d509d519665de8c7d031e2d62320cbc105fe319a314cbc1190e063c5ad45fb80ce2bca279c5fb1c5111fe51b87be81df100c077432f865e13cc3eb40a9815211fa302c8ff10260a1c4a245e599ae20645f745d98e7209da2e0c8870d4a2222092c1251655014602883f08b2b046c09b41a3880a068c0ae458b94fa2c741b28b148a4322fc26a40ef80ae03ba26acbe505fe331214bc60514860a5a151c2a309a913fe114823516c6063c65142a3854613fa21bc51709aa063c21b4509868635da14bc29717c2206466144f9917213e21cfc7ef073e223227fc94917d513e666e836319c513565fb893f17d110de6808ce106ca33ea1f5c6f9199d04360868b7106c62dd21c7c921071e24721f3c38d073224a21e3c90f071a24421c2c911073620021a8c6230cb10cde32c86650c510c866b482c08593190442d88590f2221242488786804300841648229046a0bfc64e42c985920a8e1b3836117e900860108bf70452328213ac45913fd09c622c8321086d097668f8ae682df05bc1ae425784ba0f1a10ac20b13a2162c13a41ff92d617944124135909e1f9c140885082530fac1c4411d826a047410a819b01ca04a40ff821484ab13e44988914842b04d404a82710546095423b84710a960854000811d04e2095407181350546066453884fd0306025423b84710a96095c0908bdf1ad203f4710835101da022212bc001023a09c412a80e3026a29c427e818308e212b408d828b026e231c076838484ab0a8c09a8255023a09c409a83370306066422b84c91076095c42143378b6a047c58942a381ca047212ac19b0545094612a84cb04be09444a04271826a0474072819904c204d408e80e50332060c071869b0a1600042e084fd04e20f9a174c88712c2220a12ac4cb126609544b9428b81ba038c08d8093026d08560cd8252823b04d40cd811c83cb07941458812823b04741748215012a11dc238859485d304d40cd82e8862f05043c541298252094a174c135023a085429882a384a63914126422399560d946594129812a1354126411d825204d40cd8095023a088c08e8135062d047609a819b066e04a409a819b012a047418b822388e611e42ca4129826a066c0008223065a085427f8129049a391423385208253015417482a30252176227fc13503050c5e0cd84fe842b04d410a869a844704d40cd821515e2088c28442a385460152174c05505d201cc18b466390ee221c44687ef11060a6c6c845e38f8e01cc412451b801e2c244d54215826a146c04a819b0cde11cc23c82150b2b152c1f0452187c209840a2869e83ff06ec09a818303fd146e09a819b042a13fe7228222842b04d40c1866f037607fe256838482530c5c17481ff027213fc0948214826b0bec09a436b86d62454483825911e5134e50b8d0689972454480825911e1109e6248c3b1766051c5c54421949237121e3c83b108a097c41a42a9855215ba1b5c4d304a2097c4a143558b6a0f1c2654345971a314c05c8b50844709341f041358326) (q (ReplayFast.packedGroup 6 0x2edc1fd8c68835315ac005408d811a03b20d2c59d14e90436207810c82f7059c31d41538d422e3a09ac03709f904be1b3836119090496450800d11510436293850c81e32d4c05c8b8e81df081c2fc40d18f4e1ebc3d487b303ce1ec202fc0470905014624f8ade808f06ec04a805f081e011c2b5847b01de0ac4028812f0a1a0f7c26e84df0a4612a409283810682188c0c98bcf03d603c40688cc680a3025402f8047081e03bc02882b108f604d428682530a4612a4086413580be011c20780ef037e140c20b81a881df025402f804700a211d423d856b081e04d40ce8193025e03bc21f815f02f6052418b815305f602b20a9c01b09be188418881d306962852028c5650abe11d420785870a96137c0284135808e11ec02f85650abe103c233814b02a636ac09a415384a614345d98c3909be09b4616818304520b2209ac04700be15942af80950442140c1f88135057a05843544135808e017c2b2855f029615ac0c1822101ca221c2708bc118ce30245ad82d302a504be23a81bf0a0603bc0ca4097996a32ac1b08cb2808f011c317805e808f017c0238445097e12ec2d08daf05620abc6b7811c808f067402f840f1b5e141c023811d098612f40af81e080bf017c23d800a80bf0254005805f087a0f3404b812f041e08e2097c00b00be12ec25f843d088a36bc04b847901be08e408e83c3026a0d7a02fcdaf012e04bc0d28dc500be017409b80db04710696005812f1b5e025c0e9819d03da0ab40d28239023a082c2c641ed833a0eb40dd8297047207f41ad81ec825f039404b40f98a3231ea04bcdaf001604740af8149025e084c2398479012a011c21e84bf09760f3415a8bc90b0e07c412985e0808f0474233809505fa07240fe850f012e10bc24f80471b8205bc0e880f8825f002c08e8339098212f4261821303fa04bc269820d81ba041a097c1bb03a611ac150815f0292142406e8217041a35a40978120842f057c0a480d915d20e8c12e8558842726ec005420d8cca245207cc0f904f20d120fbcc8306ca322a0f8c911121a0e6448b40b183d202c20f6c39f04f20faa0e4c2fd0c7204720dec84f10ba0a0c4284127824e0f9c4968393124d02de6728b7717de02dc67b4155855e05520a8c47102a1000e0de8002837f053425341a9812a07da029c0530b9102b60568e0c82eb163c1ce416b812a06a2034c45f00d105562da854e82a30534186413582a2091a098c037077104a61c1842a800708a40014127871e247a077c409087e0a9a062c21b179101ae173869e80cf2ef410c8c6280a70a44142829f12a100f617a819c80532f4c658402198762e2c60d8b4f189603bc620400b801600a424182210aa2149c03385fd004236bc6bb81fd0b720312010c0290016120c03385fd0442149c2338095065a0bdc1a080e501ce037c6bb808f015207f4300813700421074244899907161702010c02104e201ac56b810b007a026c0768053107d019e014800b137e039404785271aee36bc06f80e7044202543008129033a10241a482f515ee0afc0768623024e149c6bb8daf01be03942d284830ad20e9429c83e300ce147c096894c825335140ce4127866e233a062c0c51779031e0f286ec811b116c4c18dde801700a409385fd0016023c21a8915018e2ecc61c8b8b039218940464127824e00a4005819d08122bdc312808f05f606fc45141278052149c04a819d06920bec17a8d45064619ba063c2570bce14945e38c5d03922e62046c8a5114222a456787f680d307b4463402184ea1a74188400b8052149c2418021006e190c00587b91bfa046401b808d00ba1154063862500d103c61e3890c80d3228c03483c7115a132c167406980d21aac09380f311f6249c49280f111e5049e48a836b04b2125447640698996191a010c0290a4e120c0938e2b004217f4094812101fa026c07688a309d620f2010c0290906149c0938e2b1b5e043c0be81290242040407e827506ae026c07681f1114623640108068825300a42418527024e38ac0948e5b0516377a094c0290a4e120c09380ed1792228a093c0dd01c60b0408a8dfd0126116c463411585560b0203bc0ed114500a603b80e50051033e18d8223197101de01480770a8a031c48a80cf022a2a0c0fe8664822b03740c9860f020f057c0a48242819f15140638467023e074c22d8127019e0366158828a819f06740fe82c8818f02545e482c101aa086c07180ff08aa02a41a086230cdd02fe0af8192814f245c47f828311ed01de03b82b108fa11d401480e301ba36bc05381d10486041a053c2b101ba038c049860d0376074c06780a712ae0d64312828b1332107432040a7812a38b40b7854a80ef01dc21a862480ef029c57f8076814f01dc4df81bb0cde17da03bc47d086a04a423382c880c709dc0c1404b85e60caa014c06300962a0c1d68545005236bc2338d7700ee029c21a82c880ef171c08a8077001e10da053c46700c600a402585451506029c0fe82c117921912025c47d0096025423a802900c6152c23e873903fa16e413084350c99012e014806308ce02fc23e804b086a04a416440bf8052018c1298545075a2a0c10d8bc90c4a19341c285d0809711f4014806304a6029c0948e2d0b7204d432740299b5e018c0dd82390096083410580bf0472012c105820d00c600a46d7809508ea) (ReplayFast.packedGroup 6 0x1efc063809503fe0cd41e2839b0caa17740b183c1000a239c0b3816a82c71dec276806f02760a0400a87bf12b2139c0b1417b82f625640fd851503cb086c33582290d1a13b4037813b0502256406381ff043e22f4218866682f701bc09d828112b207ec28a868d09da090c45e896a827725640f2817b0276090e218819d09cd07960bd877b002a1ef419a81fe8277251400a87bd02f61dec037813b0e521c9410d81e503fe1a341cd873b11862964245848d09de13d4339423b8b5a098c43d417b82f610c410d866b018e11ec4ac806f128a04ec22285330ef213b411d417b843619ac11480c708f602541df856c8147031c21081dc813300543c6406f9026026410d866b018e11ec1148531043619ac2da80c708f6028c0bd857300de077211dc2630ff505ee10d866b012a0f62051c229043619ac06380a308f60d52051c81301331dec41289590476077c12c81fb002a1e340a185ad10121b1c36582a50436079445d86550cb619f4410851301322074051849102f61ffa051c335076216b415284b509460fd421980a2813322ec32d867d0caa18dc19a83b1091e1b5c04c84a307ea0b6c05141df802a077c3c6423b92b200543c683350ef2098c43142298c0a08a4404827d100108a6140829311ed088e08980c6843f204c4a2828711fe086c33580c7012a087c23d85b5077e293210fc9bf043d001612280051acd087e00a821f09da139c3bd81ff0e7e1d0c10d866b018e07943df80470aea0e2c6988685091612341fe867309de1a3210fc4e70ef600543df8163918607fa037c01502c601bc0c941638fde20a4409832d0716098c0b1882480df204c3c6813f101209f4400821b0cd6031c1968095071601bc0ff85b305c2196c33084870c3a10e43ff8167100e20a43c68a17142a096408b8827077e00dc1d5421b8436283c409421b8536293a109c00908ba098c1a94211886a214a0fbc0150d21056e202802d0466062c0ad409787f6063c020809683e7174c69341f1877618fa0f5c05908ca19ec6f5414f9b5e053c0ee8413020906de2ba8595192a07aa0b6c5b50989021e470856c810b02140438575023e05b20d0c0a90097012c6874087810e05b20c0c47f12d5021e2058085023e19e4072850d1c16137c71580dd020e021c06e82c510cd05b60ee8085808e021429a414f825e052e08f8574825f0774089c015008d04262b38561057a111a082c08705ad033e08f81dc81930abc0a5811c807f00fc0c08096818b13fc09781f6818702a409b40c1806236f404f40bd806200b459940b39cae19ec51540ad8b6a102c2af84710976148c33840a3895e14da050c459155d027e0188158812f00b42064091836e06d404982aa81072dfc599818f172901ee460874f11a9005603d8091055a0abc00a80e51c42058404180851cba0694044407b812205240af801501ba0254041807b140a025c179853a812f024403ac14902be066a026c04d00ea2352048c0150122039407180dd012e032a048c01501ca02440414097875204c2048c0c10261020e00a80c3013e0284220407d8802107c23640638b2e14f4076401580c614ec031814902be0bc450282fb055e00540cd808300fa02541db823a8107156c031c5f500c602446d58e1505da0be417b80bd010615d404b86290b8e0e5400784630fa9025e00080b3042219bc280821281070054048806301060b5c1ea8d4d07ae35dc17b83a51c220aea048c06305ee032a031c5f5002a033c04a807d0192041400a80cf010602f406480ad0002034c49b80b500c6028c0f8821104a6025c04840ad8192025400a80cf01060e94062831906fe02b408440c5802a02f404a80c9019e020c03e80c5020a018e06980b5014607c40318d6f009d031600a80950192033c03e80c5020b370c1db40c5802a02f406480cf074a0eb42a180830376000472980d30d3224dc0828389018a295418740cf8192032a062c113012a0bf44f38d8307a60f740a7854b04a6031431980ce82270f7c13689e6819302f4000832d05f6032403780c1026e03d40fe816d0fde221c270811282db1f4444c85af112d032606480150d0e0bec0dd80c3013e278423181f281ef21dc42588810bbe221a064c3ad074a0054343833b03ba074c2bf80c30bf611d404f82bb03720d6c6ba40bd802a06ec000817d0bea26fc6e780c91b86353c708809f13860edc49b80b515fe02f40b684430bf60aec00b83a5072a03dc2868bc90c7a17920b6c015137e032404f8dc313860edc6e7836f1c22353c2fa817d037602f421f8443002e101c07b85830a1a0aa415040bd8d5a05b44f340a591a213c442e4091912221e43f888650db6215a00bc30b0339005605280150a76024200ac0a504360bec05982f110d2005400b8d07044202f41f082af034102f66238b4f176602f461e421b814a270c4df80c9013e02841db8a66812300dc048412b98aa315c626812b18a10296065821b05f6030c050809f03fa029437383b6814b032c10d82fb03fa02942cb883c814b030c052809f01960cb42bf80010a4e2bcc6bb82bb04c20e4210dc9bf0195085e27285a31155084e67b8b7719ca02f45f7420f9272265412c89668417040c294414f87a6053a0f8c249049610b46d341ed880616fa001c451000507ae2c8856e83cf0a3c14441e18f7e00343e341bf85a6)))) (q (q (ReplayFast.packedGroup 6 0x230413e807a800701dc071806101ca0194087807d016a38ac09081011c96000c70589b08007165c2a88003027222dc62d8bb5171a01e460e407d80c237ec08c80e301ba0184072801700ee019404a81e7022a0dec04981ff00fa37f4705808480fb393c703824f009e0222030c06100ee0054058406180ca15ac072801700ee04846b4810101fa052c72c809b04ae278c6228c39116e227a02ec11d0211000e5e08c831912309462b80031869005e032801701ca01dc4dd810c803f0ed433f401780ee007c03e80950cf237ec08c805d00c211540fa801680bb046407180dd00ba024c0d7837a810b088c048407d81c6007c03280b501ca05f403b8dfb0b2e092c0ce84970455007e032856701ca007c106819c803f039403b80650b2601f41258e0b09be007c72c407d8236164c03285610ace064c0f7801680ef044c0428015012a039406e80e303ba394c08381190cf2060c16281d5032e15b409b85b9033e02a407b4065802a01dc023806500ee021403e814f002a02542a8810f0aea03340ec82c3011a02ac0618340811b0254061862280ef039421a8125023e036404681b307ca01dc1f280d9015a37f20d9c11f058206cc2cb88a2836737f422d801e811b228c046859680ef06cc03b4125824a15d20d7c347002d049600589bb00c903660db80d9035e04942ba41af81b2025407f8dfd035e0ecc21d837a824b049406c8998824b019404a854102d20d72055cc7518a6318c63f8b91039e07aa032c06501ca06dc21a88a280cb04940db8015029604dc058809501da116c03288c701560dea0a5c11901fe018a092c14b01ca06dc2cb85750716095c21a8124836f06dc042807d002a02541a08047018615d20dbc0e301ba021403e80e5002a025411880a9022606da118c62318a631f46408c410a4a08c448a40db81b607d433640b5846e137c05a423d8db2160421e85b5093612ec0f24239897a1292005c015001508ae22b82fb0d0631245a78bb3084e100417789fb008230f200fc0e301ba38ac6fe801f00ca0242114c13f0475089e049813681830bd417c80c1023904a62bc8215025227420fbc2dd005a0c12019c03303ed088e01983a0821300cc08441f1806607c200bc033002d087e01982cc843700cc2ca420d80660a720b8c03302e10826019855c82a300cc0a841ff80660eea0fdc03306f107b60198372836300cc0d841e780660d3a0f2c0330685075e019831c81a700cc06941bd80660af20dcc033056906d60198208826f00cc09b41ad866a294a0d2c0330a99068601983a10371022654f8088816f32d467c80b70a4a33da061c03301ba038c08d80c2832b2f0c0e58c8c830f011c6df4185802a1efa0bac5030a0a0a9a0b0c04703a905260008445008e391209cc8a511520e6c1c687f906ea229a099c24b04a102d619080b481831274719868a816704cc6f6846c815b00cc056407d88f6021a03cc031080202ca03ac1ad0a95016620c88ce80ab10041fd8c8c806729c402a8a9305f200ca02ac4310292057c1578075032a05d4097805480af011c0eb403380ae29f415682b114ea295c5308a850066377c72e81b3152e27f422483ff039e0ab40b08a13018201f414d82b280670ac41568a61150a29f40dd807513fa00cc02c8139021e01e42e985f114fa05840c34057833e29f403a8161034a284c4fe818500ae17c42e98deb021e04e20c3c185142505ee1138e4c828714940c88aac82730ab40378a74824707b409140038802000a09ac78100021a5a098c08b1492023a08ac075026103a613983c0816301d409a401f81ca0452008c01f0021018600a8060808b011405840e18286005409c406b829a0cf2008c01100d5029e0f380a6815b0e840da4005802a02b408984450db20fa420484a515ee35140be800b021a05ec68b8daf0442170c00280e901c206841a0862300cd05ee0568445002a002c0898237021902b608985fd0aa216d421e84bb05f2025424d8155023a057c0a480ad06860ad41f08c4317aa18c461d417996ba02e463e416b882228fa0b1c4c9008e1fe2099c3fb0962344c23440db849605e2014c0db0052330206dc0db19760d9465740db97a60d8c65640cd80ea00dc0cd820d03ed02fe00a808e80eb04cc03a8a7d017e033454d83651516047c03a80db017e00dc11c8936819b284c05f8a9b00ea036c5368133023e01d453e803502c239c42f78669019a15441d6413380ea036c53e80bf02c2284c01a8a9b14da2a3c1b38e710bde19a4066855714e901d60b08015026602fc03a8a9b0b220ab42c482af023e03942b88a751c4206f41158a6c8267058c2cc81331366371417585cd0cbd01d617c807482c716642c48163099a05240af82f70239058e0a4815f01930be408e40bf94e202fc064818702c603941578c9902920ab41578a6d14ea08f4267886082c70abc12940c9817e0abc64c8591055a162415882f90192058452a820114e2295c5368a7504ce0f6a05fc0bf029104ee25c84611b71031e5e08b93039a3222029c053018e2424455827f11f9031e2a88577051a0a6447a40a38072190a037c223002a028a002c06f02760a0400a87bf12b2086c33580c70d1a05ec00281ff043e07942558d350a2215f432a88e70b9e0932002c17b00de04ec14089590ef616a410d866b04521a342828223002a) (ReplayFast.packedGroup 6 0x102c0848052800b0174032805707ae0f9400a82f505f201d4002806700c500160238005090901d61eb83e507be0254086809b0189019e1f08077088a11fc4d6825901d9015e17a8e33012a0be401780331aee0314205850d1502289c14a82210c423624002805680cb005421887c5132a26343088513088a220c114896680af185402b4063805e00cc61e8c3b169e3124341826a80af01bc2d3405384d2352a026c10d0a1900fe06a80eb005f00bc059804c805f013406e80e3005e089c08c812e805f00bc530803f009a0394029807f040204ec00183d507ca0d5c082807a80a7013401f81dd03a2116c27c403f805e0374071811b007e014c22d82270341014e02680e501ba394c0e9403f819e0132017c04d002a011c02681d501ca000c285804d01fe00bc04a81ab06f607fc027825503760254625825300ea0fcc01f404d805e037407180e5002a025402b8003009a0aac28580a900a62a7c022804f0d2a222c15b80a518b9014e28580b704ae312a026c02f01ba038c0268137012606c4001805701ca014c61c8a9f04ad0136080811b000600bc072805300c6095c0268ca680c7040408c811b0006015c07280dd01c60fbc04283e5040a029c093806680af015c06e80e308b6021202bc0e500ae00bc12b80031872014c27980b71895015e00a808c805f067422280dd01c6039400a82fb05ea048400180b5005e0174032832f189500be00182f505f6037407180e5002a02540548329018604dc08a82ab13f204040318057005d048604a81db06b904361eb810c81fb03f44e84071888a01c2008c01d0021008e000802280d701ac6b7411787f22c3a031c1bb00c5043e0a6816e806700dc019410d87ca137c2c3410794be2e2a07ec51d025103e632d81c480f3221c2c185b510ee176c03c862701e627441f040d185ee0172045c2f91b5e0bdc02e84c901160674068408b85ee022a07bc51b148503b63dd893b066a24f206cc2ff18d1035e55b8c6881a307f42dc4081806e04ba01ac43d010100ae2eb8415167a00ac5c04031806a2e8c0188be8806b00d412040cd800210c422282130ff60022011c49f093a008a065c003001902de10b85f280d3065462c4067999a2f840e68ba080bb01740be80cb05f2318c05b8c4080bb01a406680cb05f2318c02e8c7b06ce0b54640405d81962ef403482f900ba320462086890466019a02ec4dd0816289c06c805c819731f40348b5901ae2ef432c802d1882032c63182ed18de03b411985250ce903360668c7d00d2035c5de8c4101a203b60ab8c8081a30fec0348b5902b614942f7866902f60342066c2f91882318c5de8689019a27bc64040d9884a053426e8a271a96102c26d849b0d4d03461ad8c3280d3034406c8c7d19022ef42028b591882032c0ad8c630bd616f40a1806881b331e40688c8105f2318c1b2868918c62ef433789e481a3310434480d105f202dc63140d196b22ef43448c4118fa032c631841305da31bc5408c33044a07da066cc63019a195c62082211caa136426f8132819b318c065cc410cb202de5de8219045e314a05ac0eb0006142a034c2ed18dd00be02680f90169002e00580010ad6158c6c28003011e02dc01782f70d062bfc2cd81fd0f1d00be23b8095005e0b2c24d81ed085a0472017c0010ad6158c6c28003011e11dc05b802f0472127c03481830b36181a017c4d10ad615a42a881e5005d02de2b485630ad615440de800b05f2361425d8471093608f4268802f83722d3c61d8c4b18862f5401783650245002e2b5800a816b03443d640b3802a0582058c17d008e08aa00fc513003d028e023816a8117032c01cc0150072047c045403980720be417b80a31b3e1322051c2f9033a005405880a3037626cc00182ed05ee00e431a82f903fa16e417480b681632bfc17682f7002a0be40fe80ad007218d401981fd00060ba43378cb519ee33945f78b7719f214940e340ad86a62c442dc4007839a001a055c4810682116458640a78442087202fc1a900bd027e204819c811700e4047808b008e292204dc4e904c902660c780b2800f02e4200809f13f617c400381f2812332442928c8c811b02c40764089888a0662038c3390181010e0008186801b01c441480430fde208428980010f1a204c412808d01e60cb40a0823b0862058c038882900861fbc410851300021e344098825011a03cc198881d06ee12746cd86170c960cb400688f9028208ec0dd8089075e0b641b68363103d022621881830992133457e817680e3209c04688291042144c02187ef0b561524349861d1026023408b80988087023440988250086077c41340439026023441488210a2620940708a1f0b5a366c30b868f0a5a0fdc305864b01e605f425680010f1a0cc4021880701122004038881e808705941b8841b0c12010c65e82de811b204c414825904c6097c40387ef10022094044c0150f1a26ec41381ad117601bc32a8145042a17740b3819f1ace1ffa01fcbc716c200fc606407d8c5a05ca03dc0a7025501e618185da80c3000423d8061011d01de4b5893b04b226a2034c19d04ed019629f87d704be0cca00bc2ff1789000e03080e5002e01dc032809501ba038c001838b0ace158408d821b1ca6165c04980a902e201a42c9820d030620f2034c077026a039400b8257036a01a46fe88a31166)) (q (ReplayFast.packedGroup 6 0xbb42cb8016801f31240048091178a01541be80411b56009c635400d801206741be888a801700241be8039002e00bc01b81bb1c122a7a004c2f9086200245e2818b189100266468005192231ac5e28219046a316a000c009001a06ec17d800f00660004005849f0932005400d861e801b002417d8033137600040fe81dd1079002e004832d1376002c0fe80788013003c045800d1b06002417e401593760142009c02f006e0052007c08b0239002600080088017000426340038226002c0078003022602fc00980190196010c1cd8d93172601cc0c240198026000c08980bf0002149c007805917260e542a187510142351408380648027000402f400f8006044c000846711ae1fe4007804b027a016c02e857b05f60bc40248063013e07f441e400f8006004c23381130002235c19a88bb0cb619f4259805d05e20bdc3fc805f00320e6c007401996b631146338c71008206441fc80268027044c46a400d8672004c22280c0801311140608019088a00cc17c811d005e0014011800d0012042c1ac826100860e94014400d826e01141f7808104ae0082004c44505f204740198005001204dc02283ef04c20082004c445005e10c402e80f504c2010c006806f0012013c6c681c31335006600282f9088a00bc060811d084a039c06f8309026e00fc02e8019075a01bc07b8061194d00fe085820306b20e9c062804280471094222869901d6034c01f8177015e008c022804680cb35ec4de4017802e31aa00ac0150261018e00a80aa80bf005402f4061802a084a02dc01505a1011600a804480b300542f14009802a0022029c01508dd013e00a845c809b0054192404b802a1eba024c0150f4900f600a8340807700543d54035802a1f32018c1c1009603ea00ecc3b176e062c5a940198032000429980190002021a00cc001000a02541e4856c802700042644011807600fa005c483000300bc6d7800109760124196803d05f90006024832d0016372c2da800100a60024222811301de0eb407b85c48017014c0248001001607f41a9400b8226002c4e782070026102425f82f90b02032400c81fb02ee0074002804d00220eb4062400b8092044c029832d0002025423b85b508e2133417c8035019201ac11e81b91246084c00581f8802701241968095025a00c42da8013099a372c21e80c902aa07c2009c053000212ec24f801308ee0124196803d05ae0bf2018c113139e014c2fd8001011e012401e8031025a0cb400084ad015a013c10f81e9042630f460d8c3f0bfe016a018c0490226014c19685fb025a0004047803d095a05f4222823f075a0e1c1cb8daf0061014e024832d007a000424e8b1100e213342da80a305f901260328048806300c4029404981a2017402484c10339014e6438c710a5e319a024c05d098207f4089883d00ba13040fe80010f32017426081fd110e0124110805d098207f444084c103fa0004029802f0d45014e0a081531c06018424380f91119012602e84c103fa084402e84c3097a04740eb81511c5100f602981130092081c17282ed05ea0bc401e81c900b202bc1f6405985da047417a82f102260724287832703fa2c641084049812a11dc2da847105da014c24e811d00920c4c26b81a480a70bb46c1811c809b160c1044033805e00ca023c49301b5001600a8005088a014c2768431008e26b429586930c3a060445a8d9b0f8d011e00280530816011c28583d101d2019a023c095000a10fc222805305f6102c3118067009a02ec0ba8111076d001602982fb008e016400a80050425016600a804700a60bec2768059000a188a02cc2fb08620304004845d019a22d401780e10f8d011e02982fb09da10c41c5804701820004004821303c222d422e405385f60172025cd2d02b9010e0078011008623a40258053132605246e9820e80a7259c025805300b2186c32e8991002a22ec3e2404b801e004402188e9002a1f144b38113037605f43a98063132601d45b98c471302357c31d84a9015e069c0b4804b06f6181c4d980b080eb259c00a87c5027e0044007811300c6264c53486170c16010c47484310336057c0b3893902ca2632021c967008600543e2813f0022003c0898063132629a430c867d092216c403a8611096d01d600a87c50022003c089804300c6264c2488967027e29a430985dd1c2e1a02031c1bb02fa12b4222808b188e312461d8189022d010e0088967001e014c02c861b0c2619742ee80630086022419c815f013a2602031c991002a1f1445d899280b3368c4c8405392ce003c017800d00de0a4c14d890d132e03f4107400f80a60054308896700221114007890d002a014c19688cf00b2083c072808913220c04081874d093a03dc1de816c80b300543e2800f121a014c072808f0bfd003e01788cf002a259c1488991011e0164031800f075a2e82031c05300ea264c2da806280eb005402984ad0c21019619c805c80a7259c467820b0006265c14c8528802300444c8896700a603ca008c0750022018e19680010602127403884cc802301d42c280010b6a26444b387c5027e014c4418995154a186c32e80f306020cb4008859f1b5a05fc032818d0992018c0c18101139e087c087807c80eb259c02989950b5a00543e2813f0572186c32e89910c221f3a031c1130991015e5638b5c80a7220c1318994808f) (q (ReplayFast.packedGroup 4 0x3c0088c37000e1282007c00d000a165c00582350b8e165c002800b001208d40a38c4c801b0bec0028597001608d45a8805d0b2e02e40094005801200340028b61001e31b40a3818b1895003e5b082f9191e001e04c80d0800b0004004800503fa0674444800f05ee001a007c001000a07f40ce88890012003c003c05d000e015a007c009000a07f4007814716a5003e004800503fa02f40a3800908da17c42e58d3305e2317a006c0010b2e02f4004840116662e640028083172a06740ac88890962017417b84fb171d002e005800d00ba0be4004800f09622e540bc801383ba00ea007c00103ba235a006c2f7001700240058b53005a00346338553001e318473181cb1899003e007800900160034633855316a600b41fe8031183e004c5c7833f1a4636dc2f485ed07960f3c226844b0b7619dc0d1827b0b520cb453d846b063e0c5462f8ab70082007c171400f8012002c0068c670aa613b402e801301e215d401a400d80162d4c004800d171e348c2f485bb001e0004178803d18be0c5417d80d6801f00240058b53001a2e3c5a9805d003a001a006c02d00120ff408f804d017e31840dd844f02ba17b433b85551899002e005800d023e02fc0dd8024801b165c012400b808600cc1b380c7004900265af800d001600241be800f18e6) (ReplayFast.packedGroup 3 0x18007001e06740fe80010016017400282f705e2003417f809716a5001600381fd033a2ce400180010016017417b82f1037e2edc5658bb88007001c0078003178607f417b80d88007000c00381fd1786001401c80088017000c005400f805e000c0dd859700a62a7a003c2fb000d00260ce80030012017400084b1178631a403482fe80030004444400d84b62ee2005c4b10011001e01980030012017417a82f9000a00ac59c8bb716fe358431585d50ca62eb40ee805d16fe2edc0048bb903c601b45dd40058b2e00140058235171a00142cb800b045a08842768009001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19429 : (runProg 6 (evenMask 217) (s19429,get4 s19429 0) p19429).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4477 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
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
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h38 h74 h76 h82 h88 h94 h96 h100 h102 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u76 (R u74 Z595 74) 76) 108)
  have u80 := (R u108 (R u76 (R u74 Z604 74) 76) 108)
  have u68 := (R u108 (R u76 (R u74 Z606 74) 76) 108)
  have u92 := (R u108 (R u76 (R u74 Z607 74) 76) 108)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u100 (R u76 Z2277 76) 100) 108)
  have u106 := (R u108 (R u100 (R u76 Z2283 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2288 76) 100) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s19429 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5106 u38 38) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1242,(R Z6060 u94 94),Z1242,Z1242⟩,⟨(R u49 Z2548 49),(R (R Z7310 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3536⟩,⟨⟨Z284,(R (R Z5277 u38 38) u102 102),Z284,Z284⟩,⟨Z1503,(R (R Z6366 u24 24) u88 88),Z1503,Z1503⟩,⟨(R Z2802 u102 102),(R (R Z7551 u24 24) u88 88),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3829⟩,⟨⟨(R u79 Z648 79),(R (R Z5535 u96 96) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1885,Z6596,Z1885,Z1885⟩,⟨Z2990,Z7850,Z2990,Z2990⟩,Z4310⟩,⟨⟨Z973,(R (R (R Z5789 u38 38) u102 102) u106 106),Z973,Z973⟩,⟨Z2342,(R Z6907 u82 82),Z2342,Z2342⟩,(R u127 Z3248 127),Z4700⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z5159 u38 38) u102 102) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1288,(R (R Z6192 u82 82) u94 94),Z1288,Z1288⟩,⟨(R u113 Z2622 113),(R (R Z7403 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3632⟩,⟨⟨(R u79 Z331 79),(R Z5329 u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1519,(R Z6406 u94 94),Z1519,Z1519⟩,⟨(R u127 Z2846 127),Z7629,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3880⟩,⟨⟨(R (R Z721 u80 80) u94 94),(R Z5571 u106 106),(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨Z2007,Z6660,Z2007,Z2007⟩,Z3073,Z4458⟩,⟨⟨Z1025,(R (R (R Z5807 u38 38) u102 102) u112 112),Z1025,Z1025⟩,⟨Z2384,(R Z6988 u94 94),Z2384,Z2384⟩,(R u63 Z3265 63),(R Z4782 u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5202 u107 107),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1356,(R Z6232 u82 82),Z1356,Z1356⟩,⟨(R u100 Z2685 100),(R (R (R Z7505 u24 24) u88 88) u92 92),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3696⟩,⟨⟨Z383,(R (R (R Z5364 u38 38) u96 96) u102 102),Z383,Z383⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6464 u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2897,(R Z7684 u92 92),Z2897,Z2897⟩,Z4138⟩,⟨⟨(R u15 Z767 15),(R (R Z5636 u106 106) u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R Z6767 u68 68) u92 92),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,(R u127 Z3152 127),(R (R (R Z4518 u38 38) u96 96) u102 102)⟩,⟨⟨Z1083,(R Z5870 u112 112),Z1083,Z1083⟩,⟨(R Z2477 u44 44),(R (R (R Z7211 u24 24) u82 82) u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3325,(R (R Z4855 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5236 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1409,Z6314,Z1409,Z1409⟩,⟨(R u113 Z2744 113),(R (R Z7523 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3764⟩,⟨⟨(R u74 Z491 74),(R Z5402 u106 106),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R Z1789 u36 36),Z6544,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2952 113),Z7763,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4208⟩,⟨⟨Z922,Z5706,Z922,Z922⟩,⟨Z2141,(R (R (R Z6805 u24 24) u68 68) u88 88),Z2141,Z2141⟩,Z3209,(R (R (R Z4608 u38 38) u102 102) u112 112)⟩,⟨⟨Z1141,(R Z5994 u68 68),Z1141,Z1141⟩,⟨(R u113 Z2532 113),(R (R Z7244 u82 82) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3458,(R Z4901 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5129 u38 38) u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1260,Z6080,Z1260,Z1260⟩,⟨(R u113 Z2568 113),(R (R Z7316 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3559⟩,⟨⟨Z294,(R (R Z5282 u38 38) u102 102),Z294,Z294⟩,⟨Z1507,(R (R Z6374 u24 24) u88 88),Z1507,Z1507⟩,⟨Z2806,(R (R Z7562 u24 24) u88 88),Z2806,Z2806⟩,Z3847⟩,⟨⟨(R u79 Z659 79),(R Z5541 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1913,Z6608,Z1913,Z1913⟩,(R Z3013 u124 124),(R Z4378 u96 96)⟩,⟨⟨Z980,(R (R Z5793 u38 38) u102 102),Z980,Z980⟩,⟨Z2347,(R (R Z6946 u24 24) u88 88),Z2347,Z2347⟩,(R u127 Z3252 127),Z4751⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5163 u38 38) u102 102) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1293,(R Z6200 u82 82),Z1293,Z1293⟩,⟨(R u113 Z2633 113),(R (R Z7409 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3639⟩,⟨⟨(R u79 Z341 79),(R Z5336 u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6414,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2852 127),(R (R Z7642 u92 92) u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3986⟩,⟨⟨(R u15 Z732 15),Z5580,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2028,Z6696,Z2028,Z2028⟩,(R Z3094 u44 44),(R (R Z4479 u38 38) u102 102)⟩,⟨⟨Z1053,(R (R (R (R Z5812 u38 38) u102 102) u112 112) u124 124),Z1053,Z1053⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z7176 u82 82) u92 92),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,(R u63 Z3269 63),(R Z4788 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5208,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1388 u75 75) u92 92),(R Z6248 u92 92),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨Z2700,(R (R (R Z7510 u24 24) u88 88) u92 92),Z2700,Z2700⟩,Z3718⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u88 88),(R (R Z5371 u96 96) u124 124),(R (R (R Z404 u68 68) u80 80) u88 88),(R (R (R Z404 u68 68) u80 80) u88 88)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6488 u92 92),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2908 u88 88),(R Z7719 u94 94),(R Z2908 u88 88),(R Z2908 u88 88)⟩,(R (R Z4154 u38 38) u102 102)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5658 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2089,(R Z6771 u68 68),Z2089,Z2089⟩,(R u127 Z3163 127),(R (R Z4538 u96 96) u112 112)⟩,⟨⟨Z1093,(R (R Z5962 u68 68) u82 82),Z1093,Z1093⟩,⟨(R u49 Z2510 49),(R (R Z7215 u82 82) u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3353,(R (R Z4873 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5245 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1464,Z6344,Z1464,Z1464⟩,⟨(R Z2776 u38 38),(R (R Z7528 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3773⟩,⟨⟨(R u74 Z502 74),(R (R (R Z5474 u38 38) u102 102) u106 106),(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R Z1817 u107 107),Z6562,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u113 Z2958 113),Z7793,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4234⟩,⟨⟨Z949,(R (R (R Z5720 u38 38) u96 96) u102 102),Z949,Z949⟩,⟨(R (R Z2159 u10 10) u44 44),(R (R Z6825 u68 68) u92 92),(R (R Z2159 u10 10) u44 44),(R (R Z2159 u10 10) u44 44)⟩,Z3217,(R (R Z4620 u38 38) u102 102)⟩,⟨⟨Z1167,(R Z6002 u68 68),Z1167,Z1167⟩,⟨(R u113 Z2536 113),(R Z7253 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3488,Z5060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5136 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1271,(R Z6176 u82 82),Z1271,Z1271⟩,⟨(R u113 Z2573 113),(R Z7336 u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3613⟩,⟨⟨(R Z298 u102 102),(R (R Z5294 u106 106) u112 112),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1511,(R (R Z6388 u24 24) u88 88),Z1511,Z1511⟩,⟨(R u63 Z2815 63),(R (R Z7566 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3861⟩,⟨⟨Z686,(R (R (R Z5555 u38 38) u102 102) u112 112),Z686,Z686⟩,⟨(R Z1922 u102 102),Z6624,(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z3018,(R Z4406 u112 112)⟩,⟨⟨Z990,(R (R (R (R Z5798 u38 38) u102 102) u106 106) u112 112),Z990,Z990⟩,⟨Z2352,(R (R Z6952 u24 24) u88 88),Z2352,Z2352⟩,(R u127 Z3256 127),Z4770⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5191,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1301,(R Z6208 u82 82),Z1301,Z1301⟩,⟨Z2647,(R (R Z7491 u24 24) u88 88),Z2647,Z2647⟩,Z3661⟩,⟨⟨Z349,(R Z5352 u96 96),Z349,Z349⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6438,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2871,(R Z7651 u92 92),Z2871,Z2871⟩,(R (R Z4014 u38 38) u102 102)⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5599 u38 38) u96 96) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2039,Z6712,Z2039,Z2039⟩,Z3124,(R Z4492 u107 107)⟩,⟨⟨Z1070,(R (R Z5821 u106 106) u124 124),Z1070,Z1070⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3273 63),(R Z4797 u124 124)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5224 u96 96),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1395,Z6272,Z1395,Z1395⟩,⟨(R u49 Z2707 49),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3739⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5384 u38 38) u102 102) u107 107),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6504 u94 94),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2912,Z7744,Z2912,Z2912⟩,Z4170⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5662 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2107,(R (R (R (R Z6795 u24 24) u68 68) u88 88) u94 94),Z2107,Z2107⟩,Z3177,(R (R (R Z4593 u38 38) u102 102) u106 106)⟩,⟨⟨Z1112,(R (R (R Z5974 u24 24) u68 68) u88 88),Z1112,Z1112⟩,⟨(R u49 Z2524 49),(R Z7223 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3375,(R Z4877 u107 107)⟩⟩,⟨⟨⟨Z249,(R Z5251 u106 106),Z249,Z249⟩,⟨Z1492,(R (R (R Z6354 u24 24) u88 88) u92 92),Z1492,Z1492⟩,⟨Z2781,(R (R Z7535 u24 24) u88 88),Z2781,Z2781⟩,Z3799⟩,⟨⟨(R u15 Z530 15),(R Z5514 u106 106),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6572,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2977,Z7814,Z2977,Z2977⟩,Z4262⟩,⟨⟨Z961,(R (R (R Z5724 u38 38) u96 96) u102 102),Z961,Z961⟩,⟨(R Z2214 u44 44),(R Z6842 u68 68),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R Z3226 u94 94),(R Z4636 u112 112)⟩,⟨⟨(R Z1176 u88 88),(R Z6024 u68 68),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u113 Z2540 113),(R Z7277 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3495,(R Z5066 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5145 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1283,(R Z6184 u82 82),Z1283,Z1283⟩,⟨(R u49 Z2597 49),(R Z7350 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3617⟩,⟨⟨(R u15 Z309 15),(R Z5310 u124 124),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1515,(R (R Z6396 u24 24) u88 88),Z1515,Z1515⟩,⟨(R u127 Z2834 127),(R Z7581 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3874⟩,⟨⟨(R u74 Z702 74),(R Z5562 u112 112),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z2001,Z6640,Z2001,Z2001⟩,(R u63 Z3037 63),(R (R Z4434 u38 38) u102 102)⟩,⟨⟨(R (R (R Z1020 u68 68) u82 82) u92 92),(R (R (R Z5802 u38 38) u102 102) u107 107),(R (R (R Z1020 u68 68) u82 82) u92 92),(R (R (R Z1020 u68 68) u82 82) u92 92)⟩,⟨Z2360,(R (R Z6958 u24 24) u88 88),Z2360,Z2360⟩,(R u127 Z3261 127),(R (R Z4775 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5196,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),(R Z6222 u82 82),(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,⟨(R Z2671 u36 36),(R (R (R (R Z7501 u24 24) u88 88) u92 92) u94 94),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3686⟩,⟨⟨Z366,(R Z5359 u112 112),Z366,Z366⟩,⟨(R Z1631 u24 24),(R (R Z6450 u92 92) u94 94),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2885 u24 24),(R Z7672 u92 92),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z4038⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5618 u38 38) u102 102) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z2062 100),(R (R (R (R Z6750 u24 24) u68 68) u82 82) u88 88),(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u63 Z3138 63),(R Z4508 u124 124)⟩,⟨⟨Z1075,Z5836,Z1075,Z1075⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3317,Z4823⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5231 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1401,(R (R Z6296 u24 24) u88 88),Z1401,Z1401⟩,⟨(R u113 Z2732 113),(R (R (R Z7519 u24 24) u88 88) u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3760⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5388 u38 38) u102 102) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1765,(R Z6532 u94 94),Z1765,Z1765⟩,⟨(R u113 Z2940 113),Z7753,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4184 u124 124)⟩,⟨⟨Z887,(R (R (R Z5678 u38 38) u102 102) u124 124),Z887,Z887⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R (R Z6799 u24 24) u68 68) u88 88),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3198,(R (R (R Z4600 u38 38) u102 102) u107 107)⟩,⟨⟨(R (R Z1126 u88 88) u94 94),(R (R Z5982 u68 68) u92 92),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u113 Z2528 113),(R (R Z7234 u82 82) u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3397,Z4882⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z5261 u96 96) u106 106),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1497 u94 94),(R (R (R Z6360 u24 24) u88 88) u94 94),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2792,(R (R Z7546 u24 24) u88 88),Z2792,Z2792⟩,Z3816⟩,⟨⟨(R u15 Z622 15),(R Z5525 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6580,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2984,Z7829,Z2984,Z2984⟩,(R (R Z4280 u38 38) u102 102)⟩,⟨⟨Z967,(R (R (R Z5748 u96 96) u112 112) u124 124),Z967,Z967⟩,⟨Z2318,(R Z6870 u68 68),Z2318,Z2318⟩,(R u63 Z3233 63),(R Z4664 u106 106)⟩,⟨⟨Z1181,Z6040,Z1181,Z1181⟩,⟨(R u49 Z2544 49),(R (R Z7293 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3501,(R (R Z5079 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5108 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1251,Z6064,Z1251,Z1251⟩,⟨(R u49 Z2549 49),(R (R Z7311 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3553⟩,⟨⟨Z285,(R (R (R Z5278 u38 38) u102 102) u106 106),Z285,Z285⟩,⟨Z1504,(R (R Z6368 u24 24) u88 88),Z1504,Z1504⟩,⟨(R Z2803 u102 102),(R (R Z7553 u24 24) u88 88),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3830⟩,⟨⟨(R u79 Z656 79),(R (R Z5536 u96 96) u107 107),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1894 u38 38),Z6598,(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z2998,(R (R Z4334 u38 38) u102 102)⟩,⟨⟨Z974,(R (R (R Z5790 u38 38) u102 102) u107 107),Z974,Z974⟩,⟨Z2343,(R Z6913 u82 82),Z2343,Z2343⟩,(R u127 Z3249 127),Z4708⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5160 u38 38) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1289,(R Z6194 u82 82),Z1289,Z1289⟩,⟨(R u113 Z2623 113),(R (R Z7404 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3633⟩,⟨⟨(R u79 Z334 79),(R (R Z5331 u38 38) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1520,(R Z6408 u94 94),Z1520,Z1520⟩,⟨(R u127 Z2847 127),Z7631,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3881⟩,⟨⟨(R u15 Z727 15),(R Z5572 u107 107),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2024,Z6662,Z2024,Z2024⟩,Z3082,(R Z4470 u96 96)⟩,⟨⟨Z1048,(R (R Z5808 u38 38) u102 102),Z1048,Z1048⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z6997,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,(R u63 Z3266 63),Z4783⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5204 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1364,(R (R Z6238 u24 24) u88 88),Z1364,Z1364⟩,⟨(R u100 Z2689 100),(R (R (R Z7506 u24 24) u88 88) u92 92),(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3697⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),(R (R Z5366 u96 96) u106 106),(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6472 u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2899,(R Z7693 u94 94),Z2899,Z2899⟩,Z4142⟩,⟨⟨(R u15 Z768 15),(R (R Z5648 u112 112) u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2083,(R (R Z6768 u68 68) u94 94),Z2083,Z2083⟩,(R u127 Z3153 127),(R (R (R Z4519 u38 38) u96 96) u102 102)⟩,⟨⟨Z1084,Z5922,Z1084,Z1084⟩,⟨Z2478,(R (R (R Z7212 u24 24) u82 82) u88 88),Z2478,Z2478⟩,Z3326,(R (R Z4868 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5238 u38 38) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1412,Z6318,Z1412,Z1412⟩,⟨(R u113 Z2745 113),(R (R Z7524 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3765⟩,⟨⟨(R u76 (R u74 Z496 74) 76),Z5411,(R u76 (R u74 Z496 74) 76),(R u76 (R u74 Z496 74) 76)⟩,⟨Z1791,Z6548,Z1791,Z1791⟩,⟨(R u113 Z2953 113),Z7767,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4210 u96 96)⟩,⟨⟨Z940,(R Z5707 u124 124),Z940,Z940⟩,⟨Z2142,(R Z6817 u68 68),Z2142,Z2142⟩,Z3211,(R (R Z4612 u38 38) u102 102)⟩,⟨⟨Z1142,(R Z5996 u68 68),Z1142,Z1142⟩,⟨(R u113 Z2533 113),(R (R Z7245 u82 82) u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3460,Z4902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5131 u106 106),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1262,Z6096,Z1262,Z1262⟩,⟨(R u113 Z2569 113),(R (R Z7317 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3575⟩,⟨⟨(R Z295 u102 102),(R (R (R Z5283 u38 38) u102 102) u124 124),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1508,(R (R Z6378 u24 24) u88 88),Z1508,Z1508⟩,⟨(R u63 Z2808 63),(R (R Z7563 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3848⟩,⟨⟨(R u79 Z660 79),(R (R Z5551 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1918 u102 102),Z6616,(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R (R Z3014 u106 106) u124 124),(R (R Z4388 u38 38) u102 102)⟩,⟨⟨Z984,(R (R (R Z5794 u38 38) u102 102) u124 124),Z984,Z984⟩,⟨Z2348,(R (R (R Z6947 u24 24) u88 88) u92 92),Z2348,Z2348⟩,(R u127 Z3253 127),(R Z4757 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5164 u38 38) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1295,(R Z6202 u82 82),Z1295,Z1295⟩,⟨(R u113 Z2634 113),Z7470,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3641⟩,⟨⟨(R u79 Z343 79),Z5339,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6426,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2855,(R Z7645 u92 92),Z2855,Z2855⟩,Z3994⟩,⟨⟨(R u15 Z741 15),(R Z5581 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2029,Z6702,Z2029,Z2029⟩,(R Z3095 u44 44),(R (R Z4480 u38 38) u102 102)⟩,⟨⟨Z1057,(R (R (R Z5813 u38 38) u102 102) u112 112),Z1057,Z1057⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R Z7177 u82 82) u94 94),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,(R u63 Z3270 63),(R (R Z4790 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),(R (R Z5213 u38 38) u102 102),(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R (R Z1390 u75 75) u92 92),Z6256,(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R u49 Z2701 49),(R (R (R Z7511 u24 24) u88 88) u92 92),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3719⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u88 88),(R Z5372 u96 96),(R (R (R Z405 u68 68) u80 80) u88 88),(R (R (R Z405 u68 68) u80 80) u88 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6494 u94 94),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2909 u88 88),(R Z7727 u94 94),(R Z2909 u88 88),(R Z2909 u88 88)⟩,(R (R Z4155 u38 38) u102 102)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5659 u96 96) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2095,(R (R (R Z6779 u24 24) u68 68) u88 88),Z2095,Z2095⟩,(R u127 Z3164 127),(R Z4542 u96 96)⟩,⟨⟨Z1094,(R (R Z5964 u68 68) u82 82),Z1094,Z1094⟩,⟨(R u49 Z2514 49),(R (R Z7216 u82 82) u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3357,(R (R (R Z4874 u38 38) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5246,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1465,Z6346,Z1465,Z1465⟩,⟨(R Z2777 u38 38),(R (R Z7529 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3774⟩,⟨⟨(R (R u74 Z510 74) u106 106),(R (R (R Z5477 u38 38) u102 102) u112 112),(R (R u74 Z510 74) u106 106),(R (R u74 Z510 74) u106 106)⟩,⟨(R u100 Z1845 100),Z6564,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2961,Z7799,Z2961,Z2961⟩,(R Z4238 u112 112)⟩,⟨⟨Z951,(R (R (R (R Z5721 u38 38) u96 96) u102 102) u112 112),Z951,Z951⟩,⟨Z2204,(R (R Z6826 u68 68) u92 92),Z2204,Z2204⟩,Z3220,(R Z4628 u107 107)⟩,⟨⟨Z1168,(R Z6008 u68 68),Z1168,Z1168⟩,⟨(R u113 Z2537 113),(R Z7256 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3489,Z5061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5139 u38 38) u96 96) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1274,(R (R (R Z6178 u24 24) u82 82) u88 88),Z1274,Z1274⟩,⟨(R u113 Z2575 113),(R Z7340 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3614⟩,⟨⟨(R Z299 u102 102),(R (R Z5296 u106 106) u124 124),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1512,(R (R Z6390 u24 24) u88 88),Z1512,Z1512⟩,⟨(R u63 Z2820 63),(R (R Z7567 u92 92) u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3864⟩,⟨⟨(R Z693 u10 10),(R (R Z5556 u38 38) u102 102),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1923,Z6628,Z1923,Z1923⟩,(R u63 Z3024 63),Z4410⟩,⟨⟨(R (R (R (R Z1017 u68 68) u82 82) u88 88) u92 92),(R (R (R Z5799 u38 38) u102 102) u106 106),(R (R (R (R Z1017 u68 68) u82 82) u88 88) u92 92),(R (R (R (R Z1017 u68 68) u82 82) u88 88) u92 92)⟩,⟨Z2354,(R (R Z6955 u24 24) u88 88),Z2354,Z2354⟩,(R u127 Z3257 127),Z4771⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5192 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1303,(R Z6210 u82 82),Z1303,Z1303⟩,⟨Z2652,(R (R Z7494 u24 24) u88 88),Z2652,Z2652⟩,Z3663⟩,⟨⟨Z353,(R (R Z5354 u38 38) u102 102),Z353,Z353⟩,⟨(R Z1628 u24 24),Z6442,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2882 u24 24),(R Z7667 u92 92),(R Z2882 u24 24),(R Z2882 u24 24)⟩,(R (R Z4016 u38 38) u102 102)⟩,⟨⟨(R u79 Z754 79),(R (R Z5601 u96 96) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2040,(R (R (R Z6717 u24 24) u68 68) u88 88),Z2040,Z2040⟩,(R u63 Z3127 63),(R Z4498 u112 112)⟩,⟨⟨Z1071,(R (R Z5833 u112 112) u124 124),Z1071,Z1071⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R (R Z7203 u24 24) u82 82) u88 88) u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3274 63),Z4798⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z5226 u38 38) u102 102),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1396,Z6288,Z1396,Z1396⟩,⟨(R u49 Z2719 49),(R (R (R Z7515 u24 24) u88 88) u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3756⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z5385 u38 38) u102 102),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1736 u36 36),(R Z6512 u94 94),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2920 49),Z7747,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4172⟩,⟨⟨Z875,(R (R (R Z5673 u38 38) u102 102) u106 106),Z875,Z875⟩,⟨Z2108,(R (R (R Z6796 u24 24) u68 68) u88 88),Z2108,Z2108⟩,Z3194,(R (R (R Z4594 u38 38) u102 102) u106 106)⟩,⟨⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z5976 u24 24) u68 68) u88 88),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨(R u113 Z2525 113),(R Z7226 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3378,Z4878⟩⟩,⟨⟨⟨Z261,(R Z5256 u124 124),Z261,Z261⟩,⟨(R Z1494 u94 94),(R (R (R Z6356 u24 24) u88 88) u92 92),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2783,(R (R Z7537 u24 24) u88 88),Z2783,Z2783⟩,Z3810⟩,⟨⟨(R u15 Z531 15),(R Z5517 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u100 Z1850 100),Z6574,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2978,Z7819,Z2978,Z2978⟩,Z4266⟩,⟨⟨Z964,(R (R (R Z5736 u96 96) u106 106) u124 124),Z964,Z964⟩,⟨Z2300,(R Z6844 u68 68),Z2300,Z2300⟩,(R Z3227 u94 94),Z4638⟩,⟨⟨(R Z1177 u88 88),(R Z6026 u68 68),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2541,(R Z7279 u82 82),Z2541,Z2541⟩,Z3496,(R Z5071 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5146 u96 96) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1285,(R (R Z6186 u82 82) u92 92),Z1285,Z1285⟩,⟨(R u49 Z2598 49),(R (R (R Z7399 u24 24) u88 88) u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3618⟩,⟨⟨(R u15 Z315 15),(R Z5312 u124 124),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1516,(R (R Z6398 u24 24) u88 88),Z1516,Z1516⟩,⟨(R u127 Z2837 127),(R Z7587 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3875⟩,⟨⟨(R u74 Z704 74),Z5563,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z2002,Z6642,Z2002,Z2002⟩,(R u127 Z3057 127),(R (R Z4436 u38 38) u102 102)⟩,⟨⟨(R (R (R Z1021 u68 68) u88 88) u92 92),(R (R (R (R Z5803 u38 38) u102 102) u107 107) u112 112),(R (R (R Z1021 u68 68) u88 88) u92 92),(R (R (R Z1021 u68 68) u88 88) u92 92)⟩,⟨Z2361,(R Z6972 u92 92),Z2361,Z2361⟩,(R u127 Z3262 127),(R Z4777 u106 106)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z5197 u96 96),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1341,(R Z6226 u82 82),Z1341,Z1341⟩,⟨(R Z2673 u36 36),(R (R (R Z7502 u24 24) u88 88) u92 92),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3688⟩,⟨⟨(R Z374 u24 24),Z5360,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1659,(R (R Z6452 u92 92) u94 94),Z1659,Z1659⟩,⟨Z2886,(R Z7674 u92 92),Z2886,Z2886⟩,Z4122⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5621 u38 38) u102 102) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z2063 100),(R (R (R Z6753 u68 68) u82 82) u94 94),(R u100 Z2063 100),(R u100 Z2063 100)⟩,(R u63 Z3139 63),Z4510⟩,⟨⟨Z1076,(R (R Z5845 u106 106) u124 124),Z1076,Z1076⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3318,(R (R Z4829 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5232,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1403,Z6298,Z1403,Z1403⟩,⟨(R u113 Z2733 113),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3761⟩,⟨⟨(R u65 Z452 65),(R (R Z5389 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1782,Z6536,Z1782,Z1782⟩,⟨(R u113 Z2943 113),Z7755,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4186⟩,⟨⟨Z888,(R (R Z5679 u38 38) u102 102),Z888,Z888⟩,⟨(R (R Z2133 u106 106) u107 107),(R (R (R Z6802 u24 24) u68 68) u88 88),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,Z3200,(R (R Z4602 u38 38) u102 102)⟩,⟨⟨(R (R Z1127 u82 82) u94 94),(R (R Z5984 u68 68) u92 92),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u113 Z2529 113),(R (R Z7235 u82 82) u92 92),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3399,(R (R Z4887 u106 106) u124 124)⟩⟩,⟨⟨⟨Z275,(R (R Z5264 u96 96) u112 112),Z275,Z275⟩,⟨Z1499,(R (R Z6361 u24 24) u88 88),Z1499,Z1499⟩,⟨Z2794,(R (R Z7548 u24 24) u88 88),Z2794,Z2794⟩,Z3817⟩,⟨⟨(R u15 Z634 15),(R Z5528 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z6588,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2986,Z7837,Z2986,Z2986⟩,Z4294⟩,⟨⟨Z969,(R (R Z5749 u96 96) u112 112),Z969,Z969⟩,⟨Z2319,(R Z6873 u68 68),Z2319,Z2319⟩,(R u63 Z3234 63),(R Z4684 u107 107)⟩,⟨⟨Z1235,Z6044,Z1235,Z1235⟩,⟨(R u49 Z2545 49),(R Z7296 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3517,Z5085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5111 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1254,Z6068,Z1254,Z1254⟩,⟨(R u49 Z2550 49),(R (R Z7312 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3555⟩,⟨⟨Z287,(R (R Z5280 u38 38) u102 102),Z287,Z287⟩,⟨Z1505,(R (R Z6370 u24 24) u88 88),Z1505,Z1505⟩,⟨(R Z2804 u102 102),(R (R Z7556 u24 24) u88 88),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3831⟩,⟨⟨(R u79 Z657 79),(R Z5537 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1896 u38 38),Z6600,(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z3009,(R (R Z4336 u38 38) u102 102)⟩,⟨⟨Z978,(R (R Z5791 u38 38) u102 102),Z978,Z978⟩,⟨Z2344,(R Z6920 u92 92),Z2344,Z2344⟩,(R u127 Z3250 127),(R Z4710 u112 112)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5161 u38 38) u102 102) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1290,(R Z6196 u82 82),Z1290,Z1290⟩,⟨(R u113 Z2624 113),(R (R Z7407 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3635⟩,⟨⟨(R u79 Z335 79),(R Z5333 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6410,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z2849 127),(R (R Z7636 u92 92) u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3885⟩,⟨⟨(R u15 Z728 15),(R (R Z5573 u107 107) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2025,Z6668,Z2025,Z2025⟩,Z3086,(R (R Z4477 u38 38) u102 102)⟩,⟨⟨Z1051,(R (R Z5810 u38 38) u102 102),Z1051,Z1051⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z7023,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,(R u63 Z3267 63),Z4784⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5206 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1366,(R (R Z6240 u24 24) u88 88),Z1366,Z1366⟩,⟨(R u100 Z2692 100),(R (R (R Z7508 u24 24) u88 88) u92 92),(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3703⟩,⟨⟨(R (R Z401 u68 68) u80 80),(R Z5368 u96 96),(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6480 u92 92),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2906,(R Z7696 u94 94),Z2906,Z2906⟩,(R Z4146 u96 96)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5654 u38 38) u96 96) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2084,(R Z6769 u68 68),Z2084,Z2084⟩,(R u127 Z3154 127),(R (R (R Z4520 u38 38) u96 96) u102 102)⟩,⟨⟨Z1085,Z5938,Z1085,Z1085⟩,⟨(R Z2479 u44 44),(R (R (R Z7213 u24 24) u82 82) u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3351,(R (R (R Z4869 u38 38) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5240 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1447,Z6338,Z1447,Z1447⟩,⟨Z2750,(R (R Z7525 u24 24) u88 88),Z2750,Z2750⟩,Z3767⟩,⟨⟨(R u76 (R u74 Z497 74) 76),(R Z5417 u124 124),(R u76 (R u74 Z497 74) 76),(R u76 (R u74 Z497 74) 76)⟩,⟨(R u100 Z1797 100),Z6556,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2955 113),Z7778,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4212 u96 96)⟩,⟨⟨Z941,(R (R (R Z5717 u38 38) u96 96) u102 102),Z941,Z941⟩,⟨Z2144,(R (R Z6819 u68 68) u92 92),Z2144,Z2144⟩,Z3214,(R (R (R Z4616 u38 38) u102 102) u124 124)⟩,⟨⟨(R Z1153 u24 24),(R Z5998 u68 68),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u113 Z2534 113),(R (R Z7247 u82 82) u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3465,Z5057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5134 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1265,(R Z6172 u82 82),Z1265,Z1265⟩,⟨(R u113 Z2570 113),(R (R Z7319 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3578⟩,⟨⟨(R Z296 u102 102),(R (R Z5284 u38 38) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1509,(R (R Z6380 u24 24) u88 88),Z1509,Z1509⟩,⟨(R u63 Z2811 63),(R (R Z7564 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3854⟩,⟨⟨Z669,(R (R (R Z5552 u38 38) u102 102) u106 106),Z669,Z669⟩,⟨(R Z1919 u102 102),Z6618,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R (R Z3015 u106 106) u124 124),(R Z4400 u107 107)⟩,⟨⟨Z985,(R (R (R (R Z5796 u38 38) u102 102) u106 106) u107 107),Z985,Z985⟩,⟨Z2349,(R (R (R Z6948 u24 24) u88 88) u94 94),Z2349,Z2349⟩,(R u127 Z3254 127),(R (R Z4759 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5177 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1297,(R Z6204 u82 82),Z1297,Z1297⟩,⟨(R u113 Z2635 113),(R (R (R Z7489 u24 24) u88 88) u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3642⟩,⟨⟨(R u79 Z344 79),(R Z5341 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6434,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2859,(R Z7646 u92 92),Z2859,Z2859⟩,Z4002⟩,⟨⟨(R u79 Z748 79),(R Z5583 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2030,Z6706,Z2030,Z2030⟩,(R Z3096 u44 44),Z4482⟩,⟨⟨Z1058,(R (R (R Z5814 u38 38) u102 102) u124 124),Z1058,Z1058⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z7188 u24 24) u82 82) u88 88),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,(R u63 Z3271 63),(R Z4792 u106 106)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5222,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1392 u75 75) u92 92),Z6260,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R u49 Z2705 49),(R (R (R Z7512 u24 24) u88 88) u94 94),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3733⟩,⟨⟨(R u1 Z421 1),(R (R Z5382 u38 38) u102 102),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6496 u94 94),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2910 u88 88),(R Z7728 u94 94),(R Z2910 u88 88),(R Z2910 u88 88)⟩,(R (R Z4156 u38 38) u102 102)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5660 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2096,(R (R (R Z6793 u24 24) u68 68) u88 88),Z2096,Z2096⟩,(R u127 Z3165 127),(R (R Z4548 u96 96) u124 124)⟩,⟨⟨Z1095,(R Z5968 u68 68),Z1095,Z1095⟩,⟨(R u49 Z2515 49),(R Z7217 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3359,(R (R Z4875 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5247 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1471,(R (R Z6350 u24 24) u88 88),Z1471,Z1471⟩,⟨(R Z2778 u38 38),(R (R Z7530 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3793⟩,⟨⟨(R u15 Z524 15),Z5509,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6566,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2965,Z7804,Z2965,Z2965⟩,(R Z4240 u112 112)⟩,⟨⟨Z952,(R (R (R Z5722 u38 38) u96 96) u102 102),Z952,Z952⟩,⟨(R Z2210 u44 44),(R (R Z6835 u68 68) u94 94),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3224,Z4632⟩,⟨⟨Z1171,(R Z6018 u68 68),Z1171,Z1171⟩,⟨(R u113 Z2538 113),(R Z7272 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3491,(R Z5062 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5141 u96 96) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1277,(R (R (R Z6180 u24 24) u82 82) u88 88),Z1277,Z1277⟩,⟨Z2594,(R Z7344 u94 94),Z2594,Z2594⟩,Z3615⟩,⟨⟨Z300,(R Z5297 u106 106),Z300,Z300⟩,⟨Z1513,(R (R Z6392 u24 24) u88 88),Z1513,Z1513⟩,⟨(R u63 Z2823 63),(R Z7571 u92 92),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3866⟩,⟨⟨(R Z694 u10 10),(R (R (R Z5557 u38 38) u102 102) u124 124),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1977,Z6630,Z1977,Z1977⟩,(R u63 Z3025 63),Z4420⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R (R Z5800 u38 38) u102 102) u106 106) u124 124),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2355,(R (R Z6956 u24 24) u88 88),Z2355,Z2355⟩,(R u127 Z3258 127),Z4772⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5194,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1306,(R Z6212 u82 82),Z1306,Z1306⟩,⟨Z2665,(R (R Z7497 u24 24) u88 88),Z2665,Z2665⟩,Z3668⟩,⟨⟨Z354,(R Z5356 u106 106),Z354,Z354⟩,⟨Z1629,Z6444,Z1629,Z1629⟩,⟨(R Z2883 u24 24),(R Z7669 u92 92),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z4018⟩,⟨⟨(R u79 Z755 79),(R (R Z5604 u96 96) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2050,(R (R Z6719 u68 68) u92 92),Z2050,Z2050⟩,(R u63 Z3128 63),Z4502⟩,⟨⟨Z1072,(R Z5834 u112 112),Z1072,Z1072⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3292 127),(R (R Z4817 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z5227,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1398,Z6292,Z1398,Z1398⟩,⟨(R u113 Z2727 113),(R (R (R Z7516 u24 24) u88 88) u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3758⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R (R (R Z5386 u38 38) u102 102) u112 112),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R Z1737 u38 38),(R Z6520 u94 94),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2921 49),Z7748,(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4174 u112 112)⟩,⟨⟨Z885,(R (R (R Z5676 u38 38) u102 102) u112 112),Z885,Z885⟩,⟨Z2128,(R (R (R Z6797 u24 24) u68 68) u88 88),Z2128,Z2128⟩,Z3195,(R (R (R Z4596 u38 38) u102 102) u106 106)⟩,⟨⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R Z5978 u68 68),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨(R u113 Z2526 113),(R (R (R Z7227 u82 82) u92 92) u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3380,(R Z4879 u112 112)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z5257,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1495 u94 94),(R (R (R Z6358 u24 24) u88 88) u94 94),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2788,(R (R Z7539 u24 24) u88 88),Z2788,Z2788⟩,Z3811⟩,⟨⟨Z618,(R Z5521 u96 96),Z618,Z618⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6576,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2979,Z7822,Z2979,Z2979⟩,(R Z4270 u96 96)⟩,⟨⟨Z965,(R (R Z5737 u96 96) u106 106),Z965,Z965⟩,⟨Z2302,(R Z6847 u68 68),Z2302,Z2302⟩,(R Z3228 u94 94),Z4648⟩,⟨⟨(R Z1179 u88 88),(R Z6028 u68 68),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u49 Z2542 49),(R Z7282 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3498,Z5072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5157 u38 38) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1286,(R (R Z6188 u82 82) u92 92),Z1286,Z1286⟩,⟨(R u49 Z2610 49),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3619⟩,⟨⟨(R u15 Z320 15),Z5327,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1517,(R (R Z6400 u24 24) u88 88),Z1517,Z1517⟩,⟨(R u127 Z2840 127),Z7596,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3878⟩,⟨⟨Z706,(R Z5567 u106 106),Z706,Z706⟩,⟨Z2003,Z6650,Z2003,Z2003⟩,(R u127 Z3062 127),Z4450⟩,⟨⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u92 92),(R (R (R Z5804 u38 38) u102 102) u107 107),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u92 92),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u92 92)⟩,⟨Z2364,(R Z6975 u92 92),Z2364,Z2364⟩,(R u127 Z3263 127),(R Z4780 u112 112)⟩⟩,⟨⟨⟨Z88,(R (R Z5199 u38 38) u102 102),Z88,Z88⟩,⟨Z1343,(R Z6228 u82 82),Z1343,Z1343⟩,⟨(R u100 Z2679 100),(R (R (R Z7503 u24 24) u88 88) u92 92),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3690⟩,⟨⟨(R Z377 u24 24),(R Z5361 u124 124),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6456 u92 92),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2888,(R Z7677 u92 92),Z2888,Z2888⟩,Z4124⟩,⟨⟨(R u15 Z762 15),(R (R Z5622 u38 38) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2066,(R (R Z6754 u68 68) u82 82),Z2066,Z2066⟩,(R u63 Z3140 63),Z4512⟩,⟨⟨Z1081,(R (R (R Z5848 u106 106) u112 112) u124 124),Z1081,Z1081⟩,⟨Z2469,(R (R (R Z7208 u24 24) u82 82) u88 88),Z2469,Z2469⟩,Z3320,(R (R Z4840 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5234,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1405,(R Z6302 u92 92),Z1405,Z1405⟩,⟨(R u113 Z2738 113),(R (R (R Z7521 u24 24) u88 88) u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3762⟩,⟨⟨(R u76 (R u74 Z486 74) 76),(R (R Z5399 u106 106) u112 112),(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,⟨Z1783,Z6540,Z1783,Z1783⟩,⟨(R u113 Z2946 113),Z7756,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4188⟩,⟨⟨Z889,(R Z5692 u106 106),Z889,Z889⟩,⟨(R Z2134 u106 106),(R (R (R Z6803 u24 24) u68 68) u88 88),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3201,(R (R Z4604 u38 38) u102 102)⟩,⟨⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R Z5988 u68 68) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨(R u113 Z2530 113),(R (R Z7237 u82 82) u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3452,(R (R Z4899 u112 112) u124 124)⟩⟩,⟨⟨⟨Z276,(R (R Z5266 u96 96) u124 124),Z276,Z276⟩,⟨Z1501,(R (R Z6362 u24 24) u88 88),Z1501,Z1501⟩,⟨Z2797,(R (R Z7549 u24 24) u88 88),Z2797,Z2797⟩,Z3823⟩,⟨⟨(R u79 Z646 79),Z5531,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u100 (R Z1867 u68 68) 100),Z6590,(R u100 (R Z1867 u68 68) 100),(R u100 (R Z1867 u68 68) 100)⟩,⟨Z2987,Z7839,Z2987,Z2987⟩,(R Z4298 u112 112)⟩,⟨⟨Z970,(R Z5751 u96 96),Z970,Z970⟩,⟨Z2328,(R Z6880 u68 68),Z2328,Z2328⟩,(R u63 Z3241 63),(R Z4692 u107 107)⟩,⟨⟨Z1236,(R (R Z6046 u24 24) u88 88),Z1236,Z1236⟩,⟨(R u49 Z2546 49),(R (R (R Z7308 u24 24) u88 88) u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3521,(R Z5086 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5118 u38 38) u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1259,Z6072,Z1259,Z1259⟩,⟨(R u49 Z2551 49),(R (R Z7313 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3557⟩,⟨⟨Z290,(R (R (R Z5281 u38 38) u102 102) u112 112),Z290,Z290⟩,⟨Z1506,(R (R Z6372 u24 24) u88 88),Z1506,Z1506⟩,⟨(R Z2805 u102 102),(R (R Z7561 u24 24) u88 88),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3832⟩,⟨⟨(R u79 Z658 79),(R (R Z5538 u96 96) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1912,Z6604,Z1912,Z1912⟩,(R (R Z3012 u106 106) u124 124),Z4374⟩,⟨⟨Z979,(R (R (R Z5792 u38 38) u102 102) u112 112),Z979,Z979⟩,⟨Z2345,(R (R Z6932 u24 24) u88 88),Z2345,Z2345⟩,(R u127 Z3251 127),(R Z4720 u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5162 u38 38) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1292,(R Z6198 u82 82),Z1292,Z1292⟩,⟨(R u113 Z2632 113),(R (R Z7408 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3637⟩,⟨⟨(R u79 Z340 79),Z5335,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6412,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2850 127),(R (R Z7639 u92 92) u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R (R Z3938 u38 38) u102 102)⟩,⟨⟨(R u15 Z731 15),(R Z5577 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2027,Z6670,Z2027,Z2027⟩,(R Z3092 u44 44),(R (R Z4478 u38 38) u102 102)⟩,⟨⟨Z1052,(R (R (R Z5811 u38 38) u102 102) u112 112),Z1052,Z1052⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R (R Z7174 u24 24) u82 82) u88 88),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,(R u63 Z3268 63),Z4787⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5207,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1382,Z6244,Z1382,Z1382⟩,⟨(R Z2695 u124 124),(R (R (R Z7509 u24 24) u88 88) u92 92),(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3710⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z5369 u96 96) u112 112),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6482 u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2907 u88 88),(R Z7714 u94 94),(R Z2907 u88 88),(R Z2907 u88 88)⟩,(R (R Z4153 u38 38) u102 102)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5656 u96 96) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2086,(R Z6770 u68 68),Z2086,Z2086⟩,(R u127 Z3162 127),(R Z4534 u96 96)⟩,⟨⟨Z1086,(R Z5956 u68 68),Z1086,Z1086⟩,⟨(R u49 Z2509 49),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3352,(R (R (R Z4872 u38 38) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5243 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1452,Z6342,Z1452,Z1452⟩,⟨Z2753,(R (R Z7527 u24 24) u88 88),Z2753,Z2753⟩,Z3769⟩,⟨⟨(R u76 (R u74 Z499 74) 76),(R (R (R Z5455 u38 38) u96 96) u102 102),(R u76 (R u74 Z499 74) 76),(R u76 (R u74 Z499 74) 76)⟩,⟨(R u100 Z1798 100),Z6558,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2956 113),Z7783,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z4218 u38 38) u102 102)⟩,⟨⟨Z948,(R (R (R (R Z5718 u38 38) u96 96) u102 102) u106 106),Z948,Z948⟩,⟨Z2153,(R (R Z6822 u68 68) u92 92),Z2153,Z2153⟩,Z3215,(R (R Z4618 u38 38) u102 102)⟩,⟨⟨(R Z1154 u24 24),(R Z6000 u68 68),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u113 Z2535 113),(R Z7251 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3467,Z5059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5135,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1268,(R Z6174 u82 82),Z1268,Z1268⟩,⟨(R u113 Z2572 113),(R Z7321 u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3589⟩,⟨⟨(R Z297 u102 102),(R Z5285 u106 106),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1510,(R (R Z6386 u24 24) u88 88),Z1510,Z1510⟩,⟨(R u63 Z2814 63),(R (R Z7565 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3860⟩,⟨⟨Z671,(R (R Z5554 u38 38) u102 102),Z671,Z671⟩,⟨(R Z1920 u102 102),Z6622,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R (R Z3017 u106 106) u124 124),Z4401⟩,⟨⟨Z986,(R (R (R Z5797 u38 38) u102 102) u106 106),Z986,Z986⟩,⟨Z2351,(R (R Z6949 u24 24) u88 88),Z2351,Z2351⟩,(R u127 Z3255 127),Z4768⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5189 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1299,(R Z6206 u82 82),Z1299,Z1299⟩,⟨(R u113 Z2636 113),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3644⟩,⟨⟨(R u79 Z346 79),(R Z5350 u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6436,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2860,(R Z7648 u92 92),Z2860,Z2860⟩,(R Z4006 u96 96)⟩,⟨⟨(R u79 Z749 79),(R (R Z5589 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2038,Z6710,Z2038,Z2038⟩,(R Z3097 u44 44),Z4484⟩,⟨⟨Z1063,(R (R (R Z5816 u38 38) u102 102) u124 124),Z1063,Z1063⟩,⟨Z2401,(R Z7195 u82 82),Z2401,Z2401⟩,(R u63 Z3272 63),(R Z4795 u112 112)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5223,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1393 u75 75),Z6264,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u49 Z2706 49),(R (R (R Z7513 u24 24) u88 88) u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3735⟩,⟨⟨(R u1 Z424 1),(R (R (R Z5383 u38 38) u102 102) u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6500 u94 94),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2911 u88 88),(R Z7729 u94 94),(R Z2911 u88 88),(R Z2911 u88 88)⟩,(R Z4164 u106 106)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5661 u96 96) u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2104,(R (R (R (R Z6794 u24 24) u68 68) u88 88) u92 92),Z2104,Z2104⟩,(R u127 Z3166 127),(R Z4550 u96 96)⟩,⟨⟨Z1096,(R Z5970 u68 68),Z1096,Z1096⟩,⟨(R u49 Z2518 49),(R Z7220 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3372,(R Z4876 u106 106)⟩⟩,⟨⟨⟨Z247,(R (R Z5249 u38 38) u102 102),Z247,Z247⟩,⟨Z1490,(R (R Z6352 u24 24) u88 88),Z1490,Z1490⟩,⟨(R Z2779 u38 38),(R (R Z7532 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3794⟩,⟨⟨(R u15 Z525 15),(R Z5510 u96 96),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u100 Z1847 100),Z6568,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2968,Z7807,Z2968,Z2968⟩,Z4258⟩,⟨⟨Z960,(R (R (R (R Z5723 u38 38) u96 96) u102 102) u124 124),Z960,Z960⟩,⟨(R Z2212 u44 44),(R (R Z6836 u68 68) u94 94),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z3225 u94 94),(R Z4634 u112 112)⟩,⟨⟨Z1174,(R Z6022 u68 68),Z1174,Z1174⟩,⟨(R u113 Z2539 113),(R Z7274 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3493,(R (R Z5064 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5144 u96 96) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1282,(R Z6182 u82 82),Z1282,Z1282⟩,⟨(R u49 Z2596 49),(R Z7349 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3616⟩,⟨⟨(R u15 Z308 15),(R (R Z5308 u112 112) u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1514,(R (R Z6394 u24 24) u88 88),Z1514,Z1514⟩,⟨(R u63 Z2826 63),(R Z7577 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3868⟩,⟨⟨Z695,(R (R Z5558 u38 38) u102 102),Z695,Z695⟩,⟨Z1978,Z6632,Z1978,Z1978⟩,(R u63 Z3031 63),(R Z4426 u96 96)⟩,⟨⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z5801 u38 38) u102 102) u106 106),(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨Z2358,(R (R Z6957 u24 24) u88 88),Z2358,Z2358⟩,(R u127 Z3260 127),(R Z4773 u96 96)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z5195,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u74 Z1324 74),(R Z6220 u82 82),(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨(R Z2670 u36 36),(R (R Z7498 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3680⟩,⟨⟨Z364,Z5358,Z364,Z364⟩,⟨(R Z1630 u24 24),Z6446,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2884 u24 24),(R Z7670 u92 92),(R Z2884 u24 24),(R Z2884 u24 24)⟩,(R Z4034 u112 112)⟩,⟨⟨(R (R u79 (R Z757 u75 75) 79) u80 80),(R (R Z5606 u96 96) u124 124),(R (R u79 (R Z757 u75 75) 79) u80 80),(R (R u79 (R Z757 u75 75) 79) u80 80)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6721 u68 68),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u63 Z3137 63),(R Z4506 u124 124)⟩,⟨⟨Z1074,(R Z5835 u124 124),Z1074,Z1074⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z4822 u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5228 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1399,(R (R Z6294 u24 24) u88 88),Z1399,Z1399⟩,⟨(R u113 Z2731 113),(R (R (R Z7518 u24 24) u88 88) u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3759⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z5387 u38 38) u102 102),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z6528 u94 94),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2932 49),Z7750,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4176 u112 112)⟩,⟨⟨Z886,(R (R Z5677 u38 38) u102 102),Z886,Z886⟩,⟨(R (R Z2130 u106 106) u107 107),(R (R (R Z6798 u24 24) u68 68) u88 88),(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,Z3196,(R (R (R Z4597 u38 38) u102 102) u107 107)⟩,⟨⟨(R (R Z1125 u82 82) u88 88),(R Z5980 u68 68),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u113 Z2527 113),(R (R Z7231 u82 82) u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3395,(R Z4881 u124 124)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R (R Z5259 u38 38) u96 96) u102 102),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1496 u94 94),(R (R (R Z6359 u24 24) u88 88) u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2790,(R (R Z7544 u24 24) u88 88),Z2790,Z2790⟩,Z3813⟩,⟨⟨(R u15 Z621 15),(R (R Z5523 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6578,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2981,Z7827,Z2981,Z2981⟩,(R (R Z4278 u38 38) u102 102)⟩,⟨⟨Z966,(R (R Z5747 u96 96) u112 112),Z966,Z966⟩,⟨Z2312,(R Z6865 u68 68),Z2312,Z2312⟩,(R Z3229 u94 94),(R (R Z4660 u106 106) u112 112)⟩,⟨⟨(R Z1180 u88 88),(R Z6036 u82 82),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u49 Z2543 49),(R Z7289 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3500,Z5074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5158 u38 38) u102 102) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1287,(R (R Z6190 u82 82) u94 94),Z1287,Z1287⟩,⟨(R u113 Z2621 113),(R (R Z7401 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3620⟩,⟨⟨(R u79 Z328 79),Z5328,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1518,(R Z6404 u92 92),Z1518,Z1518⟩,⟨(R u127 Z2841 127),Z7614,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3879⟩,⟨⟨(R u74 Z715 74),(R (R Z5568 u106 106) u112 112),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z2004,Z6652,Z2004,Z2004⟩,(R (R Z3068 u107 107) u124 124),(R Z4454 u112 112)⟩,⟨⟨Z1023,(R (R (R Z5806 u38 38) u102 102) u107 107),Z1023,Z1023⟩,⟨Z2367,(R Z6979 u92 92),Z2367,Z2367⟩,Z3264,Z4781⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5201 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1355,(R Z6230 u82 82),Z1355,Z1355⟩,⟨(R u100 Z2683 100),(R (R (R Z7504 u24 24) u88 88) u92 92),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3691⟩,⟨⟨(R Z378 u24 24),Z5362,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6460 u92 92),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2896,(R Z7682 u92 92),Z2896,Z2896⟩,Z4126⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5623 u38 38) u102 102) u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z2075 100),(R (R (R Z6765 u24 24) u68 68) u88 88),(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u127 Z3151 127),(R (R (R Z4517 u38 38) u96 96) u102 102)⟩,⟨⟨Z1082,(R (R Z5869 u112 112) u124 124),Z1082,Z1082⟩,⟨(R Z2475 u44 44),(R (R (R Z7209 u24 24) u82 82) u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3324,(R (R (R Z4850 u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5235,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1407,Z6310,Z1407,Z1407⟩,⟨(R u113 Z2739 113),(R (R Z7522 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3763⟩,⟨⟨(R u76 (R u74 Z488 74) 76),(R (R Z5401 u106 106) u124 124),(R u76 (R u74 Z488 74) 76),(R u76 (R u74 Z488 74) 76)⟩,⟨(R Z1788 u36 36),Z6542,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2947 113),Z7758,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4190⟩,⟨⟨Z917,(R Z5704 u112 112),Z917,Z917⟩,⟨(R Z2135 u107 107),(R (R (R Z6804 u24 24) u68 68) u88 88),(R Z2135 u107 107),(R Z2135 u107 107)⟩,Z3208,(R (R (R Z4606 u38 38) u102 102) u112 112)⟩,⟨⟨Z1129,(R Z5992 u68 68),Z1129,Z1129⟩,⟨(R u113 Z2531 113),(R (R Z7241 u82 82) u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3456,(R Z4900 u112 112)⟩⟩,⟨⟨⟨Z281,(R Z5267 u96 96),Z281,Z281⟩,⟨Z1502,(R (R Z6364 u24 24) u88 88),Z1502,Z1502⟩,⟨(R Z2800 u102 102),(R (R Z7550 u24 24) u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3826⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5533 u38 38) u96 96) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1871,Z6594,Z1871,Z1871⟩,⟨Z2989,Z7841,Z2989,Z2989⟩,Z4302⟩,⟨⟨Z972,(R (R Z5752 u96 96) u124 124),Z972,Z972⟩,⟨Z2330,(R (R (R Z6903 u24 24) u82 82) u88 88),Z2330,Z2330⟩,(R u63 Z3247 63),(R Z4696 u112 112)⟩,⟨⟨Z1239,(R (R Z6048 u24 24) u88 88),Z1239,Z1239⟩,⟨(R u49 Z2547 49),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3524,(R (R Z5093 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19429 ok19429)
