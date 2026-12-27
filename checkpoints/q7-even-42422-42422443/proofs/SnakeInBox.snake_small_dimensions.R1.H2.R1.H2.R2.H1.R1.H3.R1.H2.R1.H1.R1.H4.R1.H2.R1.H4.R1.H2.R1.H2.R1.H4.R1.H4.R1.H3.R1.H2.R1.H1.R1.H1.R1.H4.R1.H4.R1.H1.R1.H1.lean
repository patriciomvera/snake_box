import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s28335 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819744752848519196) (lf 8707854103567829532742) (lf 57349)) (node (lf 91277957943850287122137102) (lf 837765192095219752) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929206032956583854226) (lf 1008919572671742024) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2007157) (lf 909817289648767012) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 819750800632234030) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 136347764326440) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057755) (lf 122606553071652) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846119099) (lf 91265371078694) (lf 16846119099) (lf 16846119099))) (node (node (lf 990895282651873420) (lf 117658683621440) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 103916332482716) (lf 8265105209906579554348) (lf 103916332482716) (lf 103916332482716)) (node (lf 1925283) (lf 1044946177043005514) (lf 1925283) (lf 1925283)) (node (lf 3391773) (lf 909830483788398640) (lf 3391773) (lf 3391773))) (node (node (lf 57728186064937) (lf 1008892084880736284) (lf 57728186064937) (lf 57728186064937)) (node (lf 6241738765) (lf 8322089012) (lf 6241738765) (lf 6241738765)) (node (lf 8389533805) (lf 8560027921910960783380) (lf 8389533805) (lf 8389533805)) (node (lf 3539279) (lf 129754720993336) (lf 3539279) (lf 3539279)))) (node (node (node (lf 2617434119) (lf 107213926793256) (lf 2617434119) (lf 2617434119)) (node (lf 62126769446957) (lf 117653515960360) (lf 62126769446957) (lf 62126769446957)) (node (lf 134155184283858) (lf 1117024657037197384) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023543) (lf 6936804524210208047140) (lf 2023543) (lf 2023543))) (node (node (lf 1761431) (lf 107214866432052) (lf 1761431) (lf 1761431)) (node (lf 66524816023593) (lf 94562832252972) (lf 66524816023593) (lf 66524816023593)) (node (lf 123709890978005) (lf 1826864) (lf 123709890978005) (lf 123709890978005)) (node (lf 1007735) (lf 7674692302657953431590) (lf 1007735) (lf 1007735))) (node (node (lf 1564815) (lf 119859854393416) (lf 1564815) (lf 1564815)) (node (lf 96718788228421268019740704) (lf 95665833541678) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15906676901) (lf 7674584201973245181964) (lf 15906676901) (lf 15906676901)) (node (lf 3195179) (lf 114355115524144) (lf 3195179) (lf 3195179))) (node (node (lf 129205167022219) (lf 837755296490618908) (lf 129205167022219) (lf 129205167022219)) (node (lf 131405666967755) (lf 1117024657037197364) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194347) (lf 7748434233061047418900) (lf 16175194347) (lf 16175194347)) (node (lf 3473761) (lf 8707773033276978577468) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1155085) (lf 119857706909736) (lf 1155085) (lf 1155085)) (node (lf 1089971177395601554) (lf 116553870213160) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798001593970114710) (lf 1826879) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077785) (lf 111061680865316) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537361555) (lf 13087244340) (lf 10537361555) (lf 10537361555)) (node (lf 138001260109979) (lf 837764092986343468) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827035) (lf 12819300408) (lf 1827035) (lf 1827035)) (node (lf 1958079) (lf 93464394334250) (lf 1958079) (lf 1958079))) (node (node (lf 29140078370853) (lf 963886881576763476) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217821732469624815622) (lf 1116988373153153070) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 76971719917580) (lf 15503777959) (lf 15503777959)) (node (lf 3473719) (lf 846774592386596914) (lf 3473719) (lf 3473719))) (node (node (lf 59926403964941) (lf 1116978477548437532) (lf 59926403964941) (lf 59926403964941)) (node (lf 7583965257) (lf 1008908577555349562) (lf 7583965257) (lf 7583965257)) (node (lf 111225898279995991999184944) (lf 129752305074196) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3506545) (lf 129755660517446) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1712269) (lf 107213926957100) (lf 1712269) (lf 1712269)) (node (lf 64325255864357) (lf 1008919572671741992) (lf 64325255864357) (lf 64325255864357)) (node (lf 104576584825608357357895706) (lf 1004413777510744084) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315284712) (lf 8707800041680603316260) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 85837127663781805736280076) (lf 107214866481210) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570860077) (lf 927836086473392172) (lf 68723570860077) (lf 68723570860077)) (node (lf 942181) (lf 13960208464) (lf 942181) (lf 942181)) (node (lf 17248952545) (lf 828760191729549360) (lf 17248952545) (lf 17248952545))) (node (node (lf 88859811084653856798556166) (lf 1117012567442522202) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7181295691) (lf 1116994970222805044) (lf 7181295691) (lf 7181295691)) (node (lf 136355549880548) (lf 129751768203276) (lf 136355549880548) (lf 136355549880548)) (node (lf 3260743) (lf 1044932977064869938) (lf 3260743) (lf 3260743))) (node (node (lf 130303739125901) (lf 783720896249823272) (lf 130303739125901) (lf 130303739125901)) (node (lf 102158438020456222141603906) (lf 113258019799104) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1153054011597586640) (lf 7674593222366639472676) (lf 1153054011597586640) (lf 1153054011597586640)) (node (lf 3416479) (lf 129756465823826) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155659) (lf 89620667170844) (lf 8707854105766852788298) (lf 155659)) (node (lf 855780147877691534) (lf 954858784151683112) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48933972369429) (lf 981901273039798344) (lf 48933972369429) (lf 48933972369429)) (node (lf 68727329300533) (lf 1044925280483147812) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10182981059645553156114) (lf 927837191689322542) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 9076653869361651826838) (lf 783720897457799212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369947) (lf 14966636582) (lf 8389369947) (lf 8389369947)) (node (lf 68727329366077) (lf 6789203551122010554406) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 221207) (lf 123156241842240) (lf 221207) (lf 221207)) (node (lf 532543) (lf 8855419034664868462636) (lf 532543) (lf 532543)) (node (lf 8929278100447367282850) (lf 134155384815704) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522847) (lf 1062952873400696880) (lf 3522847) (lf 3522847))) (node (node (lf 32438747488267) (lf 6862963500321660567580) (lf 32438747488267) (lf 32438747488267)) (node (lf 7315529741) (lf 1080977167783411764) (lf 7315529741) (lf 7315529741)) (node (lf 132507057873069) (lf 801722100888240148) (lf 132507057873069) (lf 132507057873069)) (node (lf 3424597) (lf 1044936275599753272) (lf 3424597) (lf 3424597)))) (node (node (node (lf 5033271307) (lf 100066497314856) (lf 5033271307) (lf 5033271307)) (node (lf 11216124826914795126824) (lf 100059853537320) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 134155184283796) (lf 8855446074954330406990) (lf 134155184283796) (lf 134155184283796)) (node (lf 7986667575) (lf 8707691955289546227748) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237141) (lf 13086818356) (lf 1237141) (lf 1237141)) (node (lf 33539064487979) (lf 981879282806980652) (lf 33539064487979) (lf 33539064487979)) (node (lf 123160135155924) (lf 122610311200816) (lf 123160135155924) (lf 123160135155924)) (node (lf 2105595) (lf 11140792358) (lf 2105595) (lf 2105595))) (node (node (lf 6509830173) (lf 131954482479176) (lf 6509830173) (lf 6509830173)) (node (lf 680003) (lf 954858784151830574) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 9002749775282748817420) (lf 7449944167) (lf 7449944167)) (node (lf 3359023) (lf 127550328864816) (lf 3359023) (lf 3359023))) (node (node (lf 8633913990596238000266) (lf 1008892084880834588) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8191291231262545068174) (lf 954863182198341686) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943823) (lf 6936804515414115024916) (lf 16040943823) (lf 16040943823)) (node (lf 3162467) (lf 1044938474623008828) (lf 3162467) (lf 3162467)))) (node (node (node (lf 95118293049483) (lf 131954482479144) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339638579237) (lf 131948912050216) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332287348809) (lf 12818939916) (lf 53332287348809) (lf 53332287348809)) (node (lf 113643749955258445950943288) (lf 120957285662756) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12550627475) (lf 107214598111286) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029082) (lf 8855274919476792344620) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555800657) (lf 1099000916973879352) (lf 53332555800657) (lf 53332555800657)) (node (lf 8658067577) (lf 97867943788586) (lf 8658067577) (lf 8658067577))) (node (node (lf 88255274378863047984037892) (lf 1080980471888609364) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117661570228418) (lf 8265096203806836424750) (lf 117661570228418) (lf 117661570228418)) (node (lf 66528037642281) (lf 101164465455116) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440955) (lf 111062620389426) (lf 3440955) (lf 3440955))) (node (node (lf 33538393350157) (lf 963856087936204828) (lf 33538393350157) (lf 33538393350157)) (node (lf 15101206735) (lf 102262903472186) (lf 15101206735) (lf 15101206735)) (node (lf 111225898279994892218925104) (lf 9002947938064399990804) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3277173) (lf 13556711498) (lf 3277173) (lf 3277173)))) (node (node (node (lf 5570207763) (lf 954870334929666092) (lf 5570207763) (lf 5570207763)) (node (lf 64325524299797) (lf 1008922871206674472) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733439131) (lf 1099000914557960212) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410315186360) (lf 1062939679261392932) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 103914386186389) (lf 963877535123947578) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723839311925) (lf 1080958476085690412) (lf 68723839311925) (lf 68723839311925)) (node (lf 106994141370981130044981282) (lf 14966997074) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 1044932977064558640) (lf 3219847) (lf 3219847))) (node (node (lf 126455515504802) (lf 123156242071648) (lf 126455515504802) (lf 126455515504802)) (node (lf 99740291233317385788735498) (lf 117653516058676) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960491) (lf 8707800028486463782924) (lf 7449960491) (lf 7449960491)) (node (lf 3424585) (lf 7305757431078695960632) (lf 3424585) (lf 3424585))) (node (node (lf 130304812884109) (lf 94562295316520) (lf 130304812884109) (lf 130304812884109)) (node (lf 102158438020456222074355730) (lf 1117009263874179136) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7718199347) (lf 9002758795676143108132) (lf 7718199347) (lf 7718199347)) (node (lf 3539325) (lf 15838576728) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1597579) (lf 963877533110681628) (lf 1597579) (lf 1597579)) (node (lf 26941189365801) (lf 1116988373152940072) (lf 26941189365801) (lf 26941189365801)) (node (lf 51133264076821) (lf 116556554731592) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905641320661) (lf 6936777502612443775012) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10537312403) (lf 981880387217866798) (lf 10537312403) (lf 10537312403)) (node (lf 31339772813353) (lf 7895990184446622285868) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725987057749) (lf 12819185706) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658419772) (lf 6936804525309719674918) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86441664369572614215221262) (lf 136350381572160) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564859) (lf 9150666019036560490540) (lf 1564859) (lf 1564859)) (node (lf 7047258149) (lf 81373255860236) (lf 7047258149) (lf 7047258149)) (node (lf 3260709) (lf 720944) (lf 3260709) (lf 3260709))) (node (node (lf 102816082665643) (lf 7895981168451274506268) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535523139655) (lf 1080980466318344244) (lf 44535523139655) (lf 44535523139655)) (node (lf 1080994218402152620) (lf 936830091722620948) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3359067) (lf 115461338054716) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11476770955) (lf 10939334696) (lf 11476770955) (lf 11476770955)) (node (lf 92487031301390908245950482) (lf 1080963973643681832) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48934106488855) (lf 9150548947436481200212) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130743) (lf 7453331372673524531236) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 116561319460916) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 94566321913900) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510666338460) (lf 1004403883919212594) (lf 121510666338460) (lf 121510666338460)) (node (lf 2105535) (lf 8117477210822571278374) (lf 2105535) (lf 2105535))) (node (node (lf 319523) (lf 954876383787122766) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 1116988373153087534) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 93467883945996) (lf 16040927463) (lf 16040927463)) (node (lf 3162419) (lf 1062977062656868400) (lf 3162419) (lf 3162419))) (node (node (lf 33538393350187) (lf 837755297430192156) (lf 33538393350187) (lf 33538393350187)) (node (lf 1712209) (lf 963870381587365942) (lf 1712209) (lf 1712209)) (node (lf 16040714415) (lf 103364025614356) (lf 16040714415) (lf 16040714415)) (node (lf 3211625) (lf 9003002003250161090620) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1171595) (lf 878297596391964716) (lf 1171595) (lf 1171595)) (node (lf 64325524299827) (lf 116553870278696) (lf 64325524299827) (lf 64325524299827)) (node (lf 66526963769429) (lf 1062972117002059788) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955257345633878072) (lf 891802892078989348) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14698373275) (lf 963877534855512118) (lf 14698373275) (lf 14698373275)) (node (lf 35738222026805) (lf 927836086473326636) (lf 35738222026805) (lf 35738222026805)) (node (lf 106390194929471083827036192) (lf 1044940129527726140) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8658034801) (lf 103365502009386) (lf 8658034801) (lf 8658034801))) (node (node (lf 15302172834) (lf 1008923975214694486) (lf 15302172834) (lf 15302172834)) (node (lf 48933703852103) (lf 9150666020136072118318) (lf 48933703852103) (lf 48933703852103)) (node (lf 108807456308923179341512744) (lf 8707709956493916209164) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375425) (lf 120958225186866) (lf 3375425) (lf 3375425))) (node (node (lf 59927477723173) (lf 1116978477548503068) (lf 59927477723173) (lf 59927477723173)) (node (lf 1728595) (lf 116553870278720) (lf 1728595) (lf 1728595)) (node (lf 141303419347177) (lf 9003001981259928535060) (lf 141303419347177) (lf 141303419347177)) (node (lf 3424633) (lf 134153975529546) (lf 3424633) (lf 3424633)))) (node (node (node (lf 12013707411) (lf 1008900885470511148) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593222676) (lf 1008923970718318632) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 120410684874907) (lf 860288694903832612) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615723) (lf 9003056033251550101540) (lf 8389615723) (lf 8389615723))) (node (node (lf 121508719730843) (lf 107214866972730) (lf 121508719730843) (lf 121508719730843)) (node (lf 33538661785629) (lf 8265069181109560524844) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876163) (lf 14967079004) (lf 1876163) (lf 1876163)) (node (lf 3457287) (lf 12348489776) (lf 3457287) (lf 3457287))) (node (node (lf 31338833174565) (lf 136352529088632) (lf 31338833174565) (lf 31338833174565)) (node (lf 981897982089117834) (lf 8322023476) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906726091) (lf 738671705970737172) (lf 15906726091) (lf 15906726091)) (node (lf 3260747) (lf 9002857885863061717048) (lf 3260747) (lf 3260747))) (node (node (lf 1062952877763674252) (lf 963864884028997672) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 120410819158163) (lf 117656066375744) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662547) (lf 93469494558756) (lf 16443662547) (lf 16443662547)) (node (lf 3506559) (lf 134155183489116) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1409392645) (lf 89620667662364) (lf 1409392645) (lf 1409392645)) (node (lf 62125695688745) (lf 4295393320) (lf 62125695688745) (lf 62125695688745)) (node (lf 134705007206611) (lf 1080983764853276744) (lf 134705007206611) (lf 134705007206611)) (node (lf 136355885498580) (lf 7748434241857140441124) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 1237015) (lf 1116988376039227438) (lf 1237015) (lf 1237015)) (node (lf 66524279136297) (lf 783720901484331052) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057693) (lf 105015708942384) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792886373586534460) (lf 8560118003799113007142) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1826971) (lf 113262784528456) (lf 1826971) (lf 1826971)) (node (lf 96716463925156082222497824) (lf 95662343880750) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15906709733) (lf 6789140486433576091660) (lf 15906709733) (lf 15906709733)) (node (lf 3211559) (lf 16375513136) (lf 3211559) (lf 3211559))) (node (node (lf 129205167038635) (lf 774704906136551452) (lf 129205167038635) (lf 129205167038635)) (node (lf 100949364644900102929465414) (lf 1117010363385823284) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 6936777493816350752788) (lf 1957999) (lf 1957999)) (node (lf 3318163) (lf 129754989428796) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11476885643) (lf 116559171977256) (lf 11476885643) (lf 11476885643)) (node (lf 133602945163411) (lf 954865381221548072) (lf 133602945163411) (lf 133602945163411)) (node (lf 1108007568553951430) (lf 9150666042126304673878) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577781943) (lf 8560136017098110894116) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107144219) (lf 123158389325876) (lf 6107144219) (lf 6107144219)) (node (lf 103916399583387) (lf 8264961094718503436332) (lf 103916399583387) (lf 103916399583387)) (node (lf 778331) (lf 122607492595762) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 1044926379995103270) (lf 2023663) (lf 2023663))) (node (node (lf 1368227) (lf 1008919579315667022) (lf 1368227) (lf 1368227)) (node (lf 56630687899719) (lf 963865983540854830) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911047) (lf 828739301008605196) (lf 16040911047) (lf 16040911047)) (node (lf 3424565) (lf 7305739413381651562546) (lf 3424565) (lf 3424565))) (node (node (lf 24741897609229) (lf 85766739329052) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412361) (lf 8265096208204882935862) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722695729) (lf 108861583835156) (lf 62129722695729) (lf 62129722695729)) (node (lf 3408241) (lf 114362497499206) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13892968591) (lf 837764099630121004) (lf 13892968591) (lf 13892968591)) (node (lf 33538930286629) (lf 131948912115752) (lf 33538930286629) (lf 33538930286629)) (node (lf 1794139) (lf 1004400583371014164) (lf 1794139) (lf 1794139)) (node (lf 141303956283625) (lf 8560199067492894195748) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 33537050976269) (lf 1008913531129298998) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064504365) (lf 1008900880973955116) (lf 33539064504365) (lf 33539064504365)) (node (lf 1153045214564942032) (lf 13289119814) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 8657969217) (lf 936842186887659562) (lf 8657969217) (lf 8657969217))) (node (node (lf 25841275035655) (lf 117660831416406) (lf 25841275035655) (lf 25841275035655)) (node (lf 1477229061658452038) (lf 1116992771199516724) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 1117024664621465828) (lf 115458116829196) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3506497) (lf 936846584934170674) (lf 3506497) (lf 3506497))) (node (node (lf 95119232770189) (lf 954848891231698972) (lf 95119232770189) (lf 95119232770189)) (node (lf 63228026200147) (lf 136347495497792) (lf 63228026200147) (lf 63228026200147)) (node (lf 1153054011731837160) (lf 6789149506826970382372) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3187075) (lf 129756331606096) (lf 3187075) (lf 3187075)))) (node (node (node (lf 12013756563) (lf 1116987276527599660) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 1117015860944044072) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029609626) (lf 12819136548) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315739) (lf 828753594659766310) (lf 16846315739) (lf 16846315739))) (node (node (lf 121508719730829) (lf 113260637044800) (lf 121508719730829) (lf 121508719730829)) (node (lf 103916399599773) (lf 8043735273822407524396) (lf 103916399599773) (lf 103916399599773)) (node (lf 1892547) (lf 15839518828) (lf 1892547) (lf 1892547)) (node (lf 3195157) (lf 1044936275599491120) (lf 3195157) (lf 3195157))) (node (node (lf 57728185999399) (lf 837755296490520604) (lf 57728185999399) (lf 57728185999399)) (node (lf 6241787979) (lf 119852807815220) (lf 6241787979) (lf 6241787979)) (node (lf 16846250187) (lf 90169885884436) (lf 16846250187) (lf 16846250187)) (node (lf 3408207) (lf 115461069619256) (lf 3408207) (lf 3408207))) (node (node (lf 26941189349415) (lf 1116987273641295912) (lf 26941189349415) (lf 26941189349415)) (node (lf 133605361344659) (lf 1117024657037197376) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315731) (lf 801730896981262372) (lf 16846315731) (lf 16846315731)) (node (lf 774708756574732316) (lf 8707773038774536716358) (lf 774708756574732316) (lf 774708756574732316)))))) (node (node (node (node (node (lf 155653) (lf 878301993364799516) (lf 8707908146763358076998) (lf 155653)) (node (lf 91277957943849737030778894) (lf 95661806960680) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8929206034056095482002) (lf 1080977167783411784) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867093) (lf 936838887815643172) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 29139004465157) (lf 837765199141748782) (lf 29139004465157) (lf 29139004465157)) (node (lf 135801968418983) (lf 783720896652492844) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555816989) (lf 1062954526426628132) (lf 53332555816989) (lf 53332555816989)) (node (lf 1130536563082215610) (lf 990883183661023270) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 270363) (lf 117660831105088) (lf 270363) (lf 270363)) (node (lf 103916332482716) (lf 8855401020266358947884) (lf 103916332482716) (lf 103916332482716)) (node (lf 1990851) (lf 990906280049344592) (lf 1990851) (lf 1990851)) (node (lf 3490077) (lf 936852081955274800) (lf 3490077) (lf 3490077))) (node (node (lf 10920940896786848227366) (lf 1080949679992406044) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 7315480589) (lf 954876376337989684) (lf 7315480589) (lf 7315480589)) (node (lf 68727060930605) (lf 9002749779680795328532) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162451) (lf 134152767569976) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4765048839) (lf 95668450738216) (lf 4765048839) (lf 4765048839)) (node (lf 62126769446953) (lf 123151745187880) (lf 62126769446953) (lf 62126769446953)) (node (lf 120960574963860) (lf 136347764326472) (lf 120960574963860) (lf 120960574963860)) (node (lf 8121147507) (lf 7674674287159932289060) (lf 8121147507) (lf 8121147507))) (node (node (lf 12282159251) (lf 10939269172) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 927836086473228332) (lf 16711622839) (lf 16711622839)) (node (lf 123709890977949) (lf 111063492804656) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007727) (lf 8117414160427787976742) (lf 1007727) (lf 1007727))) (node (node (lf 1826959) (lf 123156241842248) (lf 1826959) (lf 1826959)) (node (lf 1597507) (lf 6863008546213539004462) (lf 1597507) (lf 1597507)) (node (lf 16443547813) (lf 738667310608580620) (lf 16443547813) (lf 16443547813)) (node (lf 3244331) (lf 1044949469739221040) (lf 3244331) (lf 3244331))) (node (node (lf 6862972516324592599178) (lf 85766202359836) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912858300559) (lf 131949717749812) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194343) (lf 801722103438393364) (lf 16175194343) (lf 16175194343)) (node (lf 3490145) (lf 8560226102284798001212) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9887652997285959254020) (lf 123156241842216) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1089973376418857106) (lf 117653516058664) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53332287348821) (lf 1004384090159480844) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528306077753) (lf 114360215797796) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537361547) (lf 837769597188259894) (lf 10537361547) (lf 10537361547)) (node (lf 138001260044443) (lf 837764093523214380) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827031) (lf 14966784056) (lf 1827031) (lf 1827031)) (node (lf 1827007) (lf 990885382684278826) (lf 1827007) (lf 1827007))) (node (node (lf 29139809902597) (lf 981901280086278228) (lf 29139809902597) (lf 29139809902597)) (node (lf 98531217821735768159698950) (lf 95665833705518) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266164902) (lf 1044912086343614476) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522871) (lf 8560136024794692288562) (lf 3522871) (lf 3522871))) (node (node (lf 33538393350181) (lf 85770228989980) (lf 33538393350181) (lf 33538393350181)) (node (lf 7584096337) (lf 1116994970222854202) (lf 7584096337) (lf 7584096337)) (node (lf 111225344864161882050265136) (lf 134150351650836) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3539313) (lf 134153707094086) (lf 3539313) (lf 3539313)))) (node (node (node (lf 13959807116) (lf 94568939323436) (lf 13959807116) (lf 13959807116)) (node (lf 64325255864341) (lf 1080977167783411752) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825607806998102042) (lf 1004418175557320724) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445854497302812360888) (lf 9002947946860493013028) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85837127663780156267462668) (lf 107214866546746) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570860061) (lf 954857684640268332) (lf 68723570860061) (lf 68723570860061)) (node (lf 876647) (lf 14966980688) (lf 876647) (lf 876647)) (node (lf 141303889133792) (lf 846774590507466800) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 127005875364007) (lf 119859854671962) (lf 127005875364007) (lf 127005875364007)) (node (lf 7181393995) (lf 102262903357492) (lf 7181393995) (lf 7181393995)) (node (lf 1925227) (lf 134149814779916) (lf 1925227) (lf 1925227)) (node (lf 3293511) (lf 1098976173398622258) (lf 3293511) (lf 3293511))) (node (node (lf 103915460010125) (lf 94561490010152) (lf 103915460010125) (lf 103915460010125)) (node (lf 102157552558725185994768402) (lf 963886874261880896) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852679251) (lf 747687704002871332) (lf 7852679251) (lf 7852679251)) (node (lf 3441021) (lf 134154512400466) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 77978150488493595035746308) (lf 107212853215260) (lf 8707854109065387671632) (lf 77978150488493595035746308)) (node (lf 1071961176664260774) (lf 963865983540641832) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672045651) (lf 1008922871206674504) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727329169461) (lf 1062939679261065252) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10182981059645083369476) (lf 954870335063883822) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653868811560468630) (lf 783720897994670124) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869853) (lf 1099000915765919782) (lf 6241869853) (lf 6241869853)) (node (lf 68727329235005) (lf 6936777503711955402790) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 221199) (lf 123158389325888) (lf 221199) (lf 221199)) (node (lf 516155) (lf 8855446056262632734764) (lf 516155) (lf 516155)) (node (lf 1876069) (lf 1062972122370768988) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 13288128560) (lf 3178789) (lf 3178789))) (node (node (lf 90068884532267570048622626) (lf 774704902110019612) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 7315628045) (lf 1117005965339246644) (lf 7315628045) (lf 7315628045)) (node (lf 132507057823917) (lf 828743699055116308) (lf 132507057823917) (lf 132507057823917)) (node (lf 3359063) (lf 108864268189756) (lf 3359063) (lf 3359063)))) (node (node (node (lf 5033517067) (lf 102265520603176) (lf 5033517067) (lf 5033517067)) (node (lf 11216124835161333661736) (lf 100060390408232) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1761367) (lf 1080977168588996686) (lf 1761367) (lf 1761367)) (node (lf 16712130803) (lf 9002839860469435924516) (lf 16712130803) (lf 16712130803))) (node (node (lf 1515671) (lf 113260637044788) (lf 1515671) (lf 1515671)) (node (lf 32439015923739) (lf 1008900880973856812) (lf 32439015923739) (lf 32439015923739)) (node (lf 1008927827197329564) (lf 127556167467056) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2105591) (lf 120957419880486) (lf 2105591) (lf 2105591))) (node (node (lf 6510092321) (lf 136352529055816) (lf 6510092321) (lf 6510092321)) (node (lf 1630403) (lf 963865983540789294) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 747674507178983436) (lf 7047274567) (lf 7047274567)) (node (lf 3178801) (lf 129749620555824) (lf 3178801) (lf 3178801))) (node (node (lf 8633913991695749628042) (lf 1116978477548339228) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092566125297806) (lf 1116992771199598646) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943791) (lf 101165002326036) (lf 16040943791) (lf 16040943791)) (node (lf 3228003) (lf 1062952873400926268) (lf 3228003) (lf 3228003)))) (node (node (node (lf 11611119757) (lf 136350381572136) (lf 11611119757) (lf 11611119757)) (node (lf 64325255864371) (lf 136347495432232) (lf 64325255864371) (lf 64325255864371)) (node (lf 66526963769431) (lf 14966423564) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445950812216) (lf 127554355527716) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698111123) (lf 927841589735833654) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150619963546) (lf 9150422824656682041388) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106390194929471084095537232) (lf 12819333180) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8658067569) (lf 6936804527508742930474) (lf 8658067569) (lf 8658067569))) (node (node (lf 88255274414891845003001860) (lf 1117009268907638868) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 126457663250626) (lf 8855392014166615818286) (lf 126457663250626) (lf 126457663250626)) (node (lf 62129453998121) (lf 8707691942095406694412) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506491) (lf 114361155321906) (lf 3506491) (lf 3506491))) (node (node (lf 59927477755949) (lf 981870486714122268) (lf 59927477755949) (lf 59927477755949)) (node (lf 16174948559) (lf 1008908579434659898) (lf 16174948559) (lf 16174948559)) (node (lf 132507192107241) (lf 990873288056700948) (lf 132507192107241) (lf 132507192107241)) (node (lf 3309941) (lf 120959835799626) (lf 3309941) (lf 3309941)))) (node (node (node (lf 5570453523) (lf 963864889196724268) (lf 5570453523) (lf 5570453523)) (node (lf 64324987297813) (lf 1080980466318344232) (lf 64324987297813) (lf 64324987297813)) (node (lf 138003542139083) (lf 105014366699556) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153058410180968632) (lf 1098968476817227812) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 121506572230805) (lf 1008908582051905594) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738221912093) (lf 1116987273641525292) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892581) (lf 1564760) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 1062947375842476080) (lf 3285391) (lf 3285391))) (node (node (lf 126456052375714) (lf 123158389555296) (lf 126456052375714) (lf 126456052375714)) (node (lf 129207314800843) (lf 123151745286196) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 1044912086343942156) (lf 7181262891) (lf 7181262891)) (node (lf 3457353) (lf 846777890921480248) (lf 3457353) (lf 3457353))) (node (node (lf 846771849111306380) (lf 94562832187432) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 120410953392339) (lf 116556554731584) (lf 120410953392339) (lf 120410953392339)) (node (lf 111830139851395719213236274) (lf 765702099828031524) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3359103) (lf 16375513176) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335443) (lf 981891931620196380) (lf 1335443) (lf 1335443)) (node (lf 35737416622125) (lf 95665833492520) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327403610133) (lf 1008923970718318664) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905641205973) (lf 97867541135396) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14295408787) (lf 1008901984982138926) (lf 14295408787) (lf 14295408787)) (node (lf 66524279136309) (lf 8264925065921484406828) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555767837) (lf 14966669354) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658288700) (lf 101166210285606) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269911) (lf 136352529055808) (lf 1269911) (lf 1269911)) (node (lf 1564855) (lf 1080958476891324460) (lf 1564855) (lf 1564855)) (node (lf 7852630117) (lf 6125057699778824273932) (lf 7852630117) (lf 7852630117)) (node (lf 3309861) (lf 14764703792) (lf 3309861) (lf 3309861))) (node (node (lf 96218878664843) (lf 8043555121041219354652) (lf 96218878664843) (lf 96218878664843)) (node (lf 61028331806791) (lf 1117009263874179124) (lf 61028331806791) (lf 61028331806791)) (node (lf 131957302050988) (lf 1044916484390125588) (lf 131957302050988) (lf 131957302050988)) (node (lf 3391835) (lf 12617187388) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13624254603) (lf 13086818344) (lf 13624254603) (lf 13624254603)) (node (lf 92487031319405306755432466) (lf 1116992771199516712) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 103367511432038939215151126) (lf 9150593983432754987092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880279) (lf 7674692301558441803812) (lf 16577880279) (lf 16577880279))) (node (node (lf 1946378259) (lf 117660831105076) (lf 1946378259) (lf 1946378259)) (node (lf 103916399648939) (lf 819749694476828716) (lf 103916399648939) (lf 103916399648939)) (node (lf 123160135106716) (lf 1004406082942500914) (lf 123160135106716) (lf 123160135106716)) (node (lf 2056439) (lf 8560199068592405823526) (lf 2056439) (lf 2056439))) (node (node (lf 352291) (lf 963883580894396494) (lf 352291) (lf 352291)) (node (lf 47834058006599) (lf 95665833639982) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577798375) (lf 7674611223571009454092) (lf 16577798375) (lf 16577798375)) (node (lf 3195187) (lf 1099005860212703280) (lf 3195187) (lf 3195187))) (node (node (lf 26941055131661) (lf 8264979100320919928860) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465225) (lf 1080963973643829302) (lf 5436465225) (lf 5436465225)) (node (lf 8855513644349823500462) (lf 846758099712180244) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342697) (lf 8707908141265799938108) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1433743) (lf 94568939159596) (lf 1433743) (lf 1433743)) (node (lf 29140480991253) (lf 117653516124200) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426865737) (lf 1099000914021089292) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905775554793) (lf 8560181053094384680996) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8043618171440365453450) (lf 981884785264377910) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738222026797) (lf 954857684640202796) (lf 35738222026797) (lf 35738222026797)) (node (lf 141302345474257) (lf 1062954528037240892) (lf 141302345474257) (lf 141302345474257)) (node (lf 8658034785) (lf 8707709972986590625834) (lf 8658034785) (lf 8658034785))) (node (node (lf 125355869642914) (lf 1008923977362178134) (lf 125355869642914) (lf 125355869642914)) (node (lf 57729796874311) (lf 100059853537332) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807751456828358694338600) (lf 108861046964236) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408193) (lf 127555295051826) (lf 3408193) (lf 3408193))) (node (node (lf 59926403915789) (lf 85770229055516) (lf 59926403915789) (lf 59926403915789)) (node (lf 50033618231379) (lf 117653516124224) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507057856721) (lf 9003056024455457079316) (lf 132507057856721) (lf 132507057856721)) (node (lf 3449251) (lf 13959364688) (lf 3449251) (lf 3449251)))) (node (node (node (lf 14161191059) (lf 1008913530458210348) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 1080981565829988392) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 1004403882979688484) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615707) (lf 765703199339659302) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914386137229) (lf 10939334720) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570810925) (lf 8855364991469339918380) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876131) (lf 15570821224) (lf 1876131) (lf 1876131)) (node (lf 3244301) (lf 891813885987192880) (lf 3244301) (lf 3244301))) (node (node (lf 57727112241189) (lf 774704900767809564) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053955576127045770) (lf 113254932742196) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906726059) (lf 6567779561946705330196) (lf 15906726059) (lf 15906726059)) (node (lf 3342667) (lf 108863999754296) (lf 3342667) (lf 3342667))) (node (node (lf 8707709974640019669132) (lf 981879282806915112) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 133604958691475) (lf 119855089664064) (lf 133604958691475) (lf 133604958691475)) (node (lf 16443662515) (lf 7674611236765148987428) (lf 16443662515) (lf 16443662515)) (node (lf 3539327) (lf 129757942218856) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 2483134469) (lf 107212853706780) (lf 2483134469) (lf 2483134469)) (node (lf 62126769446959) (lf 4832264232) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510330785941) (lf 1080987063388209224) (lf 121510330785941) (lf 121510330785941)) (node (lf 1117027414004498644) (lf 801730899531415588) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 5838921751) (lf 95668451377198) (lf 5838921751) (lf 5838921751)) (node (lf 35737953542185) (lf 819749693805723692) (lf 35737953542185) (lf 35737953542185)) (node (lf 6241820701) (lf 105015977410608) (lf 6241820701) (lf 6241820701)) (node (lf 1056891) (lf 9002839861568947552294) (lf 1056891) (lf 1056891))) (node (node (lf 1237135) (lf 116559171977288) (lf 1237135) (lf 1237135)) (node (lf 96718788228421268288241712) (lf 954858784151732270) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16443580645) (lf 6936714439023520940044) (lf 16443580645) (lf 16443580645)) (node (lf 3227943) (lf 1098987168514752560) (lf 3227943) (lf 3227943))) (node (node (lf 129204227498123) (lf 783712100559470620) (lf 129204227498123) (lf 129204227498123)) (node (lf 100949364644900102929465358) (lf 1117012562409111604) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211023) (lf 97866467393556) (lf 7584211023) (lf 7584211023)) (node (lf 3375457) (lf 134153036005436) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13624369291) (lf 116561319460904) (lf 13624369291) (lf 13624369291)) (node (lf 133603213598867) (lf 1008908577555300392) (lf 133603213598867) (lf 133603213598867)) (node (lf 999917328870719638) (lf 1080983765658763354) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577650871) (lf 8707709969688055742500) (lf 16577650871) (lf 16577650871))) (node (node (lf 3959644179) (lf 136350381572148) (lf 3959644179) (lf 3959644179)) (node (lf 138001394393259) (lf 8855256905078282829868) (lf 138001394393259) (lf 138001394393259)) (node (lf 778327) (lf 1099000916571226162) (lf 778327) (lf 778327)) (node (lf 2023647) (lf 846770192460939306) (lf 2023647) (lf 2023647))) (node (node (lf 1400995) (lf 1080977173353726030) (lf 1400995) (lf 1400995)) (node (lf 47833655336967) (lf 981880382318772270) (lf 47833655336967) (lf 47833655336967)) (node (lf 16040911015) (lf 846753699786522636) (lf 16040911015) (lf 16040911015)) (node (lf 3359031) (lf 7748461271151486107698) (lf 3359031) (lf 3359031))) (node (node (lf 59926403964965) (lf 954848888547180572) (lf 59926403964965) (lf 59926403964965)) (node (lf 62127843434569) (lf 8855392018564662329398) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722499121) (lf 115458653700116) (lf 62129722499121) (lf 62129722499121)) (node (lf 3441009) (lf 115462009143366) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1171597) (lf 94562295316515) (lf 1171597) (lf 1171597)) (node (lf 33538930286613) (lf 136347495497768) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133398278219) (lf 1004406080929234964) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283577) (lf 8707773020082839044132) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 51131384569877) (lf 100066497888310) (lf 51131384569877) (lf 51131384569877)) (node (lf 33539064504349) (lf 1080958476085624876) (lf 33539064504349) (lf 33539064504349)) (node (lf 140752589668560) (lf 14966898758) (lf 140752589668560) (lf 140752589668560)) (node (lf 8657838145) (lf 8707800044979138199594) (lf 8657838145) (lf 8657838145))) (node (node (lf 56628003282983) (lf 1008926174237950042) (lf 56628003282983) (lf 56628003282983)) (node (lf 12101532535098593321030) (lf 102258876825652) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 131957033582820) (lf 9395961868) (lf 131957033582820) (lf 131957033582820)) (node (lf 3522881) (lf 9002947954557074407474) (lf 3522881) (lf 3522881))) (node (node (lf 130303739125925) (lf 981870488995971100) (lf 130303739125925) (lf 130303739125925)) (node (lf 50033483997203) (lf 8322089024) (lf 50033483997203) (lf 50033483997203)) (node (lf 1085498367919587536) (lf 6936723459416915230756) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 3219847) (lf 134154378182736) (lf 3219847) (lf 3219847)))) (node (node (node (lf 14161240211) (lf 1116999921515298860) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 123153624596520) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956382669815962) (lf 14966620196) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 846767993437683750) (lf 16846315707) (lf 16846315707))) (node (node (lf 846763051944411276) (lf 113262784528448) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 103916332482716) (lf 8265096202707324796972) (lf 103916332482716) (lf 103916332482716)) (node (lf 1892515) (lf 16376127604) (lf 1892515) (lf 1892515)) (node (lf 3277077) (lf 1062950674377408560) (lf 3277077) (lf 3277077))) (node (node (lf 31339370061861) (lf 85766202261532) (lf 31339370061861) (lf 31339370061861)) (node (lf 7315529803) (lf 123151745351732) (lf 7315529803) (lf 7315529803)) (node (lf 16846250155) (lf 7305649324896429572116) (lf 16846250155) (lf 16846250155)) (node (lf 3440975) (lf 12348751928) (lf 3440975) (lf 3440975))) (node (node (lf 25841409253391) (lf 94566321848360) (lf 25841409253391) (lf 25841409253391)) (node (lf 8929206034056162730178) (lf 131949717749824) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315699) (lf 828752495148138532) (lf 16846315699) (lf 16846315699)) (node (lf 783715955829489692) (lf 936857580050448454) (lf 783715955829489692) (lf 783715955829489692)))))) (node (node (node (node (node (lf 286725) (lf 837759151358033948) (lf 8117504252211544850506) (lf 286725)) (node (lf 96218744414351) (lf 95662343831592) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 113258019799112) (lf 1744981) (lf 1744981)) (node (lf 68727597867061) (lf 90165859450916) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46732801187861) (lf 95668450885678) (lf 46732801187861) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 6715398563727063498796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869909) (lf 1099000915631702052) (lf 6241869909) (lf 6241869909)) (node (lf 68727732084797) (lf 1044926379994775590) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 270359) (lf 119857706909760) (lf 270359) (lf 270359)) (node (lf 12684984476) (lf 9150548925446248644652) (lf 12684984476) (lf 12684984476)) (node (lf 1990819) (lf 1099000918718709842) (lf 1990819) (lf 1990819)) (node (lf 3522845) (lf 990895278289027120) (lf 3522845) (lf 3522845))) (node (node (lf 1400875) (lf 6420241642551826022428) (lf 1400875) (lf 1400875)) (node (lf 7315628113) (lf 963883575726948404) (lf 7315628113) (lf 7315628113)) (node (lf 7584194605) (lf 747678905225494548) (lf 7584194605) (lf 7584194605)) (node (lf 3277139) (lf 8707755016679445807160) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9666409167489918418951) (lf 107214061027368) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 11215908654132681343016) (lf 131948911951912) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 134154714497172) (lf 7896161339924160348238) (lf 134154714497172) (lf 134154714497172)) (node (lf 8121147479) (lf 828752497295687716) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642899) (lf 13086752820) (lf 14429642899) (lf 14429642899)) (node (lf 16644513974) (lf 954857684640104492) (lf 16644513974) (lf 16644513974)) (node (lf 121510733455517) (lf 122609103093808) (lf 121510733455517) (lf 121510733455517)) (node (lf 974959) (lf 8560136018197622521894) (lf 974959) (lf 974959))) (node (node (lf 999903581216882830) (lf 123158389325896) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 581699) (lf 95662343979054) (lf 581699) (lf 581699)) (node (lf 1099008067021611172) (lf 8560027917512914272268) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3309867) (lf 1062963868517138480) (lf 3309867) (lf 3309867))) (node (node (lf 8633913991695816810658) (lf 85766739230748) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 131405666967751) (lf 136347764326452) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194319) (lf 8560090972305744085012) (lf 16175194319) (lf 16175194319)) (node (lf 3514795) (lf 8707800054874742849596) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10537246859) (lf 123158389325864) (lf 10537246859) (lf 10537246859)) (node (lf 8929061901273685835922) (lf 119852807749672) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48934106603593) (lf 105012756086796) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528305946681) (lf 115459727441956) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12550643867) (lf 100066497396790) (lf 12550643867) (lf 12550643867)) (node (lf 7010609527555859234970) (lf 7822257251347178405932) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827023) (lf 105015709204536) (lf 1827023) (lf 1827023)) (node (lf 9445859000902036996286) (lf 1062942977795948586) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 88253503491431971867082756) (lf 1008922875703066708) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023109831) (lf 8855364992568851546158) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 1062926485121531916) (lf 1908841) (lf 1908841)) (node (lf 3359035) (lf 9002857882564526833714) (lf 3359035) (lf 3359035))) (node (node (lf 26941055082509) (lf 927827290380369948) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192777) (lf 102262903406650) (lf 62128917192777) (lf 62128917192777)) (node (lf 111225898279995991998988336) (lf 8707754996888236507156) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3539315) (lf 114362765934666) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1204243) (lf 107213927022636) (lf 1204243) (lf 1204243)) (node (lf 33538661720085) (lf 963886874261880872) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510733439179) (lf 1004423673115541524) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410315284664) (lf 990882084149723172) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85837127663781805736230924) (lf 927843788759089210) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 35738221977645) (lf 963864884029227052) (lf 35738221977645) (lf 35738221977645)) (node (lf 942183) (lf 14093533247) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 11945787440) (lf 3162371) (lf 3162371))) (node (node (lf 100067236438178) (lf 1080987068958376032) (lf 100067236438178) (lf 100067236438178)) (node (lf 50033081278475) (lf 4832362548) (lf 50033081278475) (lf 50033081278475)) (node (lf 7315742795) (lf 8707754992490189996044) (lf 7315742795) (lf 7315742795)) (node (lf 3342663) (lf 9003056040948131495986) (lf 3342663) (lf 3342663))) (node (node (lf 130304812884133) (lf 819749693805658152) (lf 130304812884133) (lf 130304812884133)) (node (lf 102158438002440724053245970) (lf 1008922871206674496) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679219) (lf 8560036937906308562980) (lf 7852679219) (lf 7852679219)) (node (lf 3473789) (lf 14764703832) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1204363) (lf 107212853280796) (lf 9003002015344788996178) (lf 1204363)) (node (lf 1071961176664260750) (lf 1008901980485435432) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51132995624981) (lf 1080980466318344264) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434528969722038816768052) (lf 1098968476816900132) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 83418980840616371454885892) (lf 963865988708352046) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1515577) (lf 7600842279266732589100) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 105014769352746) (lf 68725718605853) (lf 68725718605853)) (node (lf 68726792364093) (lf 97867675353126) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 778267) (lf 131952334995520) (lf 778267) (lf 778267)) (node (lf 516151) (lf 9150593961442522431532) (lf 516151) (lf 516151)) (node (lf 7315726437) (lf 1099000919389798492) (lf 7315726437) (lf 7315726437)) (node (lf 3195173) (lf 13556596784) (lf 3195173) (lf 3195173))) (node (node (lf 90068884478223274941366282) (lf 774704902646890524) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249124504285802479628) (lf 963886874261880884) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 131957302051044) (lf 846758097833033748) (lf 131957302051044) (lf 131957302051044)) (node (lf 3424599) (lf 111063291478076) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9597722763) (lf 10939269160) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 954863182198259752) (lf 1466419) (lf 1466419)) (node (lf 48934106587207) (lf 8265105231896812109908) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130791) (lf 103365099356196) (lf 16712130791) (lf 16712130791))) (node (node (lf 1515669) (lf 113262784528436) (lf 1515669) (lf 1515669)) (node (lf 94905178124558541550665770) (lf 1080958476085526572) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1008927827197329564) (lf 129755190755376) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2105583) (lf 127554489745446) (lf 2105583) (lf 2105583))) (node (node (lf 1335331) (lf 13087244360) (lf 1335331) (lf 1335331)) (node (lf 1663171) (lf 1008901980485582894) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 765688905688498188) (lf 7047274535) (lf 7047274535)) (node (lf 3211569) (lf 134148203937840) (lf 3211569) (lf 3211569))) (node (node (lf 1417261) (lf 85770228891676) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125265038) (lf 100063880151094) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040911055) (lf 8560117993903508357140) (lf 16040911055) (lf 16040911055)) (node (lf 3342691) (lf 1098981670956761148) (lf 3342691) (lf 3342691)))) (node (node (node (lf 94568470126730) (lf 10939760680) (lf 94568470126730) (lf 94568470126730)) (node (lf 33538661834789) (lf 8322023464) (lf 33538661834789) (lf 33538661834789)) (node (lf 66526426882121) (lf 1004423672578670604) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643491687329514818043960) (lf 129753378816036) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12550627467) (lf 954870335600754742) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 837764097012875308) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106390194929471084095537184) (lf 14966816828) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067553) (lf 101166478721066) (lf 8658067553) (lf 8658067553))) (node (node (lf 88255274414894044026257412) (lf 116561319788628) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 126458200121538) (lf 981880384600621102) (lf 126458200121538) (lf 126458200121538)) (node (lf 66527500509225) (lf 103363488743436) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522875) (lf 115460666966066) (lf 3522875) (lf 3522875))) (node (node (lf 59926672416781) (lf 1008892084880998428) (lf 59926672416781) (lf 59926672416781)) (node (lf 16175079633) (lf 1080966173472718906) (lf 16175079633) (lf 16175079633)) (node (lf 132507192107217) (lf 1044916484390453268) (lf 132507192107217) (lf 132507192107217)) (node (lf 3252619) (lf 127556905664586) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10134659219) (lf 981879287706239020) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 1117009263874179112) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510733373595) (lf 122606552743972) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056315) (lf 8707854084876131860516) (lf 2056315) (lf 2056315))) (node (node (lf 103914386186381) (lf 1008913531397734458) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311917) (lf 94566322077740) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925349) (lf 1826904) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 1098976173398310960) (lf 3293443) (lf 3293443))) (node (node (lf 1035927981531652258) (lf 1117024662070427760) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120410416439435) (lf 131948912050228) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040960235) (lf 1062926485121859596) (lf 16040960235) (lf 16040960235)) (node (lf 3490121) (lf 8560136028093227171896) (lf 3490121) (lf 3490121))) (node (node (lf 1062952877763674276) (lf 927836086473162792) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 133605092925651) (lf 1080981565829988416) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577896691) (lf 6789167521225479897124) (lf 16577896691) (lf 16577896691)) (node (lf 3383707) (lf 127558113624156) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597587) (lf 1008895937198424092) (lf 1597587) (lf 1597587)) (node (lf 62125695688749) (lf 100059182432296) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327672045589) (lf 1080981565829988424) (lf 64327672045589) (lf 64327672045589)) (node (lf 1117027414004498644) (lf 7305712384087305895972) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14295474325) (lf 1080959579020197934) (lf 14295474325) (lf 14295474325)) (node (lf 35737953558569) (lf 8855220876281263800364) (lf 35737953558569) (lf 35737953558569)) (node (lf 8389402717) (lf 122606955724842) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792889672121417788) (lf 7674674288259443916838) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1269903) (lf 10939760704) (lf 1269903) (lf 1269903)) (node (lf 1564847) (lf 837765192095268910) (lf 1564847) (lf 1564847)) (node (lf 7315693605) (lf 6272631652368769122316) (lf 7315693605) (lf 7315693605)) (node (lf 3326245) (lf 15570108464) (lf 3326245) (lf 3326245))) (node (node (lf 129204361732267) (lf 8855211860285916020764) (lf 129204361732267) (lf 129204361732267)) (node (lf 61028197556295) (lf 116556554731572) (lf 61028197556295) (lf 61028197556295)) (node (lf 130307833233580) (lf 1062930883168043028) (lf 130307833233580) (lf 130307833233580)) (node (lf 3473755) (lf 120958896275516) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11476787339) (lf 113260637044776) (lf 11476787339) (lf 11476787339)) (node (lf 102816619585683) (lf 102258876825640) (lf 102816619585683) (lf 102816619585683)) (node (lf 103367511432038939215052822) (lf 9150666041026793046100) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880247) (lf 846766895805202468) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946378251) (lf 119859854393396) (lf 1946378251) (lf 1946378251)) (node (lf 103916399648923) (lf 819749695013699628) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826911) (lf 12819251250) (lf 1826911) (lf 1826911)) (node (lf 2056431) (lf 936839987864404006) (lf 2056431) (lf 2056431))) (node (node (lf 417827) (lf 963883583041880142) (lf 417827) (lf 417827)) (node (lf 56630151028807) (lf 927837185985019950) (lf 56630151028807) (lf 56630151028807)) (node (lf 15638257863) (lf 765688908372852748) (lf 15638257863) (lf 15638257863)) (node (lf 3227955) (lf 6936804531906789441586) (lf 3227955) (lf 3227955))) (node (node (lf 59926672416811) (lf 9150422815860589019164) (lf 59926672416811) (lf 59926672416811)) (node (lf 6510223439) (lf 1116992771199664182) (lf 6510223439) (lf 6510223439)) (node (lf 1974385) (lf 8560136008302017871892) (lf 1974385) (lf 1974385)) (node (lf 3285391) (lf 9003056046445689634876) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1695887) (lf 107213926858796) (lf 1695887) (lf 1695887)) (node (lf 64324987412517) (lf 119852807815208) (lf 64324987412517) (lf 64324987412517)) (node (lf 66526963769417) (lf 1004392886789505044) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775554745) (lf 8707755005684329529380) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1286173) (lf 981891933365026870) (lf 1286173) (lf 1286173)) (node (lf 35738222026781) (lf 963864884029161516) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709958095056) (lf 1062972120223285308) (lf 123709958095056) (lf 123709958095056)) (node (lf 8658034753) (lf 114360618450986) (lf 8658034753) (lf 8658034753))) (node (node (lf 1368103) (lf 1080981571400237142) (lf 1368103) (lf 1368103)) (node (lf 57730333745223) (lf 100060390408244) (lf 57730333745223) (lf 57730333745223)) (node (lf 136905372803303) (lf 111060070252556) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440961) (lf 134152364916786) (lf 3440961) (lf 3440961))) (node (node (lf 59927477723149) (lf 8265069172313467502620) (lf 59927477723149) (lf 59927477723149)) (node (lf 63227757764691) (lf 123151745351744) (lf 63227757764691) (lf 63227757764691)) (node (lf 141303419347153) (lf 747687701318516772) (lf 141303419347153) (lf 141303419347153)) (node (lf 3506553) (lf 120960238452816) (lf 3506553) (lf 3506553)))) (node (node (node (lf 12013723795) (lf 1080958479508570156) (lf 12013723795) (lf 12013723795)) (node (lf 31339772796967) (lf 1117010363385823272) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191345281055680184474) (lf 860290893927120932) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615675) (lf 6936741474914936373286) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506572181645) (lf 4832387136) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570810909) (lf 927836089560449068) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925351) (lf 15571083368) (lf 1925351) (lf 1925351)) (node (lf 3293453) (lf 936849882931986480) (lf 3293453) (lf 3293453))) (node (node (lf 31339370061863) (lf 783712100156768284) (lf 31339370061863) (lf 31339370061863)) (node (lf 1053962173196812426) (lf 116553870278708) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943819) (lf 6789140490831622602772) (lf 16040943819) (lf 16040943819)) (node (lf 3391821) (lf 111063023042616) (lf 3391821) (lf 3391821))) (node (node (lf 1062952877763625100) (lf 1008900880973791272) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 120410953375891) (lf 1080987063388209216) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880275) (lf 765702102512386084) (lf 16577880275) (lf 16577880275)) (node (lf 102265520676922) (lf 134155988795496) (lf 102265520676922) (lf 102265520676922))))) (node (node (node (node (lf 2483200005) (lf 94568939094056) (lf 2483200005) (lf 2483200005)) (node (lf 35737416605737) (lf 113254932578344) (lf 35737416605737) (lf 35737416605737)) (node (lf 134704470319253) (lf 1117015860944044104) (lf 134704470319253) (lf 134704470319253)) (node (lf 134706416615636) (lf 8560090981101837107236) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1237139) (lf 100066497314868) (lf 1237139) (lf 1237139)) (node (lf 66524816023605) (lf 837764092583641132) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718556701) (lf 103360468844592) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056887) (lf 7305757421183091310630) (lf 1056887) (lf 1056887))) (node (node (lf 1564823) (lf 116561319460936) (lf 1564823) (lf 1564823)) (node (lf 96718788228421268288241696) (lf 1080959575597154350) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638241445) (lf 90169349013516) (lf 15638241445) (lf 15638241445)) (node (lf 3424553) (lf 1062960569982206000) (lf 3424553) (lf 3424553))) (node (node (lf 102816082649227) (lf 6862972507520915324956) (lf 102816082649227) (lf 102816082649227)) (node (lf 100949364644900102929432590) (lf 1080987063388209204) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584210991) (lf 7305712375291212873748) (lf 7584210991) (lf 7584210991)) (node (lf 3408225) (lf 8707755018878469062716) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13624500363) (lf 117658683621416) (lf 13624500363) (lf 13624500363)) (node (lf 837769598262853778) (lf 4832362536) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1108007568553951382) (lf 9150666047623862812768) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9150697582724241866934) (lf 9002857874867945439268) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3959644171) (lf 136352529055796) (lf 3959644171) (lf 3959644171)) (node (lf 138001394393243) (lf 9150404810258172526636) (lf 138001394393243) (lf 138001394393243)) (node (lf 778319) (lf 860290895269298232) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 909820588183650346) (lf 2023615) (lf 2023615))) (node (node (lf 1466531) (lf 113260637421646) (lf 1466531) (lf 1466531)) (node (lf 56629748359175) (lf 1008901980485648430) (lf 56629748359175) (lf 56629748359175)) (node (lf 16577781959) (lf 9395634188) (lf 16577781959) (lf 16577781959)) (node (lf 3408183) (lf 8560118010396182773810) (lf 3408183) (lf 3408183))) (node (node (lf 33538124898317) (lf 1008892084880932892) (lf 33538124898317) (lf 33538124898317)) (node (lf 62128917192783) (lf 9150539923744552026166) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129454063665) (lf 9932832788) (lf 62129454063665) (lf 62129454063665)) (node (lf 3457393) (lf 13288276038) (lf 3457393) (lf 3457393)))) (node (node (node (lf 14026924173) (lf 94568939257900) (lf 14026924173) (lf 14026924173)) (node (lf 64325524332597) (lf 8322089000) (lf 64325524332597) (lf 64325524332597)) (node (lf 67626072694859) (lf 12819005460) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905641238713) (lf 936838888352776228) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 85835946946058649289785356) (lf 107214598537270) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723570860085) (lf 1116987273641459756) (lf 68723570860085) (lf 68723570860085)) (node (lf 843877) (lf 13557555274) (lf 843877) (lf 843877)) (node (lf 17249018097) (lf 1062942977796276266) (lf 17249018097) (lf 17249018097))) (node (node (lf 56628540203047) (lf 1008926176385433690) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 102259413696564) (lf 1663051) (lf 1663051)) (node (lf 136355080093924) (lf 120955675049996) (lf 136355080093924) (lf 136355080093924)) (node (lf 3547567) (lf 9002956961756329164850) (lf 3547567) (lf 3547567))) (node (node (lf 103915460059277) (lf 8855446047466539712540) (lf 103915460059277) (lf 103915460059277)) (node (lf 63227623530515) (lf 1008919572671742016) (lf 63227623530515) (lf 63227623530515)) (node (lf 1153054011731837136) (lf 91270471270436) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3375485) (lf 14093582418) (lf 3375485) (lf 3375485)))) (node (node (node (lf 14161436819) (lf 94568939749420) (lf 14161436819) (lf 14161436819)) (node (lf 101717107859607) (lf 1117024657037197352) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 1004411579561197604) (lf 1810525) (lf 1810525)) (node (lf 16846250203) (lf 11140464678) (lf 16846250203) (lf 16846250203))) (node (node (lf 990878240020267148) (lf 116559171977280) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685099180) (lf 8855392013067104190508) (lf 12685099180) (lf 12685099180)) (node (lf 1990891) (lf 16376389748) (lf 1990891) (lf 1990891)) (node (lf 3293461) (lf 1098979471933243440) (lf 3293461) (lf 3293461))) (node (node (lf 57727649128485) (lf 85766739132444) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436432397) (lf 131948912115764) (lf 5436432397) (lf 5436432397)) (node (lf 15772246187) (lf 7674584206371291693076) (lf 15772246187) (lf 15772246187)) (node (lf 3457359) (lf 120958627840056) (lf 3457359) (lf 3457359))) (node (node (lf 61026049810471) (lf 95661001654312) (lf 61026049810471) (lf 61026049810471)) (node (lf 8043744303020015894674) (lf 136347764326464) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16309182643) (lf 846766893926055972) (lf 16309182643) (lf 16309182643)) (node (lf 89620667072540) (lf 1044943972181147718) (lf 89620667072540) (lf 89620667072540)))))) (node (node (node (node (node (lf 155655) (lf 878304192388087836) (lf 8707809069770579001418) (lf 155655)) (node (lf 131403384971431) (lf 927837185984806952) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610195) (lf 963886874261880904) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528305913909) (lf 990882084149395492) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10182981046450943836164) (lf 107214061174830) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651925142) (lf 6862972516317008347180) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398294557) (lf 12819152934) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329366109) (lf 1098969576328527910) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270351) (lf 119859854393408) (lf 270351) (lf 270351)) (node (lf 1564735) (lf 963864886579478572) (lf 1564735) (lf 1564735)) (node (lf 1597603) (lf 129757338239064) (lf 1597603) (lf 1597603)) (node (lf 3490079) (lf 1044938474622779440) (lf 3490079) (lf 3490079))) (node (node (lf 32438747504683) (lf 774704901304713244) (lf 32438747504683) (lf 32438747504683)) (node (lf 6241787917) (lf 1008919572671742004) (lf 6241787917) (lf 6241787917)) (node (lf 8389500973) (lf 6936723450620822208532) (lf 8389500973) (lf 8389500973)) (node (lf 3342675) (lf 936849883469054008) (lf 3342675) (lf 3342675)))) (node (node (node (lf 2885787659) (lf 10939170856) (lf 2885787659) (lf 2885787659)) (node (lf 91882494649641645491191848) (lf 136347495333928) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1098999269653364884) (lf 8265096221399022469198) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121147447) (lf 8560118002699601379364) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429905047) (lf 10939334708) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 963864884029063212) (lf 1531963) (lf 1531963)) (node (lf 123709890928797) (lf 114362027737136) (lf 123709890928797) (lf 123709890928797)) (node (lf 115457138689183988937637950) (lf 8707709970787567370278) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 4362346525) (lf 131952334995528) (lf 4362346525) (lf 4362346525)) (node (lf 614467) (lf 927837185984954414) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 8707601870102859120652) (lf 1892455) (lf 1892455)) (node (lf 3326251) (lf 1098992666072973360) (lf 3326251) (lf 3326251))) (node (node (lf 8633859947400709554314) (lf 954848888547082268) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8781650092566125297862) (lf 100060390490166) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194287) (lf 9002812830075578630164) (lf 16175194287) (lf 16175194287)) (node (lf 3539297) (lf 990895278289256508) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11610988683) (lf 131952334995496) (lf 11610988683) (lf 11610988683)) (node (lf 33538930286643) (lf 123151745286184) (lf 33538930286643) (lf 33538930286643)) (node (lf 66526426882133) (lf 122604942131212) (lf 66526426882133) (lf 66526426882133)) (node (lf 66527500640313) (lf 11006574628) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698127515) (lf 100066497462326) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150620029098) (lf 8264979109117012951084) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 122607895248952) (lf 1843297) (lf 1843297)) (node (lf 2105473) (lf 6789203553321033809962) (lf 2105473) (lf 2105473))) (node (node (lf 88255274414894044227608610) (lf 1008922877850550356) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1035945575865442498) (lf 7896161322331974303790) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66528037642313) (lf 6936804511016068513804) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391803) (lf 108863597101106) (lf 3391803) (lf 3391803))) (node (node (lf 59926672416805) (lf 954848888547246108) (lf 59926672416805) (lf 59926672416805)) (node (lf 132506252353743) (lf 1080966172667084858) (lf 132506252353743) (lf 132506252353743)) (node (lf 111225898279995991730552880) (lf 9002902902068126203924) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3178869) (lf 115462277578826) (lf 3178869) (lf 3178869)))) (node (node (node (lf 3422724115) (lf 954857689941966892) (lf 3422724115) (lf 3422724115)) (node (lf 64325524299813) (lf 981901273039798312) (lf 64325524299813) (lf 64325524299813)) (node (lf 138003542139091) (lf 1062972117538930708) (lf 138003542139091) (lf 138003542139091)) (node (lf 1121531563521933496) (lf 1044925280483475492) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 86322065875085) (lf 954870335869190202) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738221977629) (lf 1008900880974020652) (lf 35738221977629) (lf 35738221977629)) (node (lf 942187) (lf 14094426194) (lf 942187) (lf 942187)) (node (lf 3187075) (lf 936846584397054000) (lf 3187075) (lf 3187075))) (node (node (lf 1035927981531652258) (lf 1117015865977405536) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 58829979607051) (lf 116553870213172) (lf 58829979607051) (lf 58829979607051)) (node (lf 7315742763) (lf 936825694213242892) (lf 7315742763) (lf 7315742763)) (node (lf 3375433) (lf 103366441533496) (lf 3375433) (lf 3375433))) (node (node (lf 130303739076749) (lf 837764092583575592) (lf 130303739076749) (lf 130303739076749)) (node (lf 102158438020455122562727954) (lf 1080980466318344256) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255332403) (lf 8707610890496253411364) (lf 8255332403) (lf 8255332403)) (node (lf 3506557) (lf 15570108504) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1335435) (lf 954870333855924252) (lf 1335435) (lf 1335435)) (node (lf 1071961176664227982) (lf 1080959575597105192) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135158293) (lf 1117009263874179144) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434676557187076642734132) (lf 6789203550022498926628) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10182981059645553156100) (lf 963877534318641198) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 35737953558581) (lf 7822203208151649861676) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321749) (lf 1004400584847409194) (lf 6510321749) (lf 6510321749)) (node (lf 114852675792889672658419804) (lf 9002812839971183280166) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 188431) (lf 131954482479168) (lf 188431) (lf 188431)) (node (lf 516143) (lf 1008900882853265452) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 1099008066416705644) (lf 7852597349) (lf 7852597349)) (node (lf 3227941) (lf 13959299120) (lf 3227941) (lf 3227941))) (node (node (lf 90068884532266470469812234) (lf 7822194192156302082076) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1695823) (lf 1008922871206674484) (lf 1695823) (lf 1695823)) (node (lf 1080994218402152620) (lf 9932505108) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3211609) (lf 114361826410556) (lf 3211609) (lf 3211609)))) (node (node (node (lf 10403029131) (lf 13086752808) (lf 10403029131) (lf 10403029131)) (node (lf 32439284441139) (lf 1008906378532012072) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426915254343) (lf 8855401042256591503444) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712130775) (lf 7305757420083579682852) (lf 16712130775) (lf 16712130775))) (node (node (lf 12349259924) (lf 116559171977268) (lf 12349259924) (lf 12349259924)) (node (lf 94905178124558541550665754) (lf 1116987273641361452) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123160135155868) (lf 129757338239024) (lf 123160135155868) (lf 123160135155868)) (node (lf 2105567) (lf 129753513033766) (lf 2105567) (lf 2105567))) (node (node (lf 303139) (lf 954876381639639118) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 1080959575597252654) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 6936741460621285212172) (lf 6912794663) (lf 6912794663)) (node (lf 3244337) (lf 1062970465587003440) (lf 3244337) (lf 3244337))) (node (node (lf 26941055131685) (lf 837755296893321244) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092016033906830) (lf 954863182198407222) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911023) (lf 9002839851673342902292) (lf 16040911023) (lf 16040911023)) (node (lf 3178857) (lf 8707854098070271393852) (lf 3178857) (lf 3178857)))) (node (node (node (lf 5301985295) (lf 783720904101576748) (lf 5301985295) (lf 5301985295)) (node (lf 33538661834773) (lf 113254932742184) (lf 33538661834773) (lf 33538661834773)) (node (lf 53332287332425) (lf 1044940126306500620) (lf 53332287332425) (lf 53332287332425)) (node (lf 113643749955258445145505848) (lf 134151425392676) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14698111115) (lf 963870386754863158) (lf 14698111115) (lf 14698111115)) (node (lf 1548349) (lf 94562832351276) (lf 1548349) (lf 1548349)) (node (lf 106390194929471084095471648) (lf 1004423675799896124) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067521) (lf 9002839863767970807850) (lf 8658067521) (lf 8658067521))) (node (node (lf 11544076450) (lf 981902379597906006) (lf 11544076450) (lf 11544076450)) (node (lf 1035945575865442498) (lf 8855446057362144362542) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 108807751488355205487820840) (lf 846753701665669132) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3350935) (lf 11946098738) (lf 3350935) (lf 3350935))) (node (node (lf 33538124849165) (lf 1080949679992668188) (lf 33538124849165) (lf 33538124849165)) (node (lf 131956429430990) (lf 113254932742208) (lf 131956429430990) (lf 131956429430990)) (node (lf 132507192074449) (lf 1098959680724205588) (lf 132507192074449) (lf 132507192074449)) (node (lf 3375481) (lf 129755928952906) (lf 3375481) (lf 3375481)))) (node (node (node (lf 10403094675) (lf 981891932693938220) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025198314593337364) (lf 116556554731560) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 138003407855819) (lf 1004400584444756004) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615731) (lf 8707908128071660404772) (lf 8389615731) (lf 8389615731))) (node (node (lf 121506572230797) (lf 102265521143866) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311901) (lf 7822347323339725979692) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990885) (lf 14765514844) (lf 1990885) (lf 1990885)) (node (lf 3326211) (lf 846777889042399280) (lf 3326211) (lf 3326211))) (node (node (lf 26940786663461) (lf 131952335093872) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053962173398212802) (lf 136347495432244) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846266603) (lf 8707908114877520871436) (lf 16846266603) (lf 16846266603)) (node (lf 3162443) (lf 8707709980683172020280) (lf 3162443) (lf 3162443))) (node (node (lf 1062944631225090188) (lf 954857684640038952) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 118211795902611) (lf 1117010363385823296) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846332147) (lf 6936741473815424745508) (lf 16846332147) (lf 16846332147)) (node (lf 3408255) (lf 129757136912476) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 106663500726410) (lf 1008913529384468508) (lf 106663500726410) (lf 106663500726410)) (node (lf 35737416622121) (lf 102258474123304) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544200349672429731860) (lf 1117010363385823304) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 136355885498596) (lf 7674647265562168016932) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 116558702747794) (lf 1080971124630487086) (lf 116558702747794) (lf 116558702747794)) (node (lf 66524816023607) (lf 9150368781461153497132) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510321693) (lf 105015306240048) (lf 6510321693) (lf 6510321693)) (node (lf 114852565098911132447113276) (lf 828753596807315494) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1564827) (lf 13087244352) (lf 1564827) (lf 1564827)) (node (lf 35738222010417) (lf 95661807009838) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852564517) (lf 738667307924226060) (lf 7852564517) (lf 7852564517)) (node (lf 3162407) (lf 15838576688) (lf 3162407) (lf 3162407))) (node (node (lf 102815948431499) (lf 9150359765465805717532) (lf 102815948431499) (lf 102815948431499)) (node (lf 43435743043599) (lf 1008923970718318644) (lf 43435743043599) (lf 43435743043599)) (node (lf 131957302001836) (lf 1098959680723877908) (lf 131957302001836) (lf 131957302001836)) (node (lf 3490139) (lf 127555966140476) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13624270987) (lf 113262784528424) (lf 13624270987) (lf 13624270987)) (node (lf 133603213631667) (lf 102259413696552) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116164807) (lf 8855446079352376918102) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781975) (lf 8117414159328276348964) (lf 16577781975) (lf 16577781975))) (node (node (lf 3959660571) (lf 123156241842228) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393267) (lf 7822239236948668891180) (lf 138001394393267) (lf 138001394393267)) (node (lf 794719) (lf 14966734898) (lf 794719) (lf 794719)) (node (lf 2056415) (lf 8560226090190170095654) (lf 2056415) (lf 2056415))) (node (node (lf 1351843) (lf 1008919577168183374) (lf 1351843) (lf 1351843)) (node (lf 43435608825863) (lf 954858784151896110) (lf 43435608825863) (lf 43435608825863)) (node (lf 15638257831) (lf 8707628891700623392780) (lf 15638257831) (lf 15638257831)) (node (lf 3375413) (lf 101167015591986) (lf 3375413) (lf 3375413))) (node (node (lf 33538124898341) (lf 837755300919853084) (lf 33538124898341) (lf 33538124898341)) (node (lf 7583965263) (lf 7822347328837284118582) (lf 7583965263) (lf 7583965263)) (node (lf 62129722695761) (lf 9002857866071852417044) (lf 62129722695761) (lf 62129722695761)) (node (lf 3375473) (lf 111063962566726) (lf 3375473) (lf 3375473)))) (node (node (node (lf 11745222795) (lf 819749701120606252) (lf 11745222795) (lf 11745222795)) (node (lf 64324987412501) (lf 123151745351720) (lf 64324987412501) (lf 64324987412501)) (node (lf 12691792317210438565960) (lf 105013292957716) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 136905775456441) (lf 9002902910864219226148) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 33537051025421) (lf 1008906383028650038) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311931) (lf 981879282807078956) (lf 68723839311931) (lf 68723839311931)) (node (lf 140752589668572) (lf 1099000917242314812) (lf 140752589668572) (lf 140752589668572)) (node (lf 8657969249) (lf 11409227818) (lf 8657969249) (lf 8657969249))) (node (node (lf 30239724216359) (lf 1117010368419266646) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333810761) (lf 954863182198259764) (lf 57730333810761) (lf 57730333810761)) (node (lf 136905372803301) (lf 114358605185036) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473729) (lf 9002902918560800620594) (lf 3473729) (lf 3473729))) (node (node (lf 103915460059301) (lf 8855364982673246896156) (lf 103915460059301) (lf 103915460059301)) (node (lf 47834460741651) (lf 131948912115776) (lf 47834460741651) (lf 47834460741651)) (node (lf 141303419314385) (lf 6567788577942053109796) (lf 141303419314385) (lf 141303419314385)) (node (lf 3539321) (lf 127557308317776) (lf 3539321) (lf 3539321)))) (node (node (node (lf 14161207443) (lf 1080971124496269356) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 1080987063388209192) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675162) (lf 1004406082002976804) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255135803) (lf 801731996492890150) (lf 8255135803) (lf 8255135803))) (node (node (lf 121508719730837) (lf 13086818368) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570745373) (lf 7896161321232462676012) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990887) (lf 15839256684) (lf 1990887) (lf 1990887)) (node (lf 3178773) (lf 101160975794224) (lf 3178773) (lf 3178773))) (node (node (lf 57727649128487) (lf 85765396955164) (lf 57727649128487) (lf 57727649128487)) (node (lf 8634058124478159274122) (lf 117653516124212) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943787) (lf 6936714443421567451156) (lf 16040943787) (lf 16040943787)) (node (lf 3359055) (lf 114361557975096) (lf 3359055) (lf 3359055))) (node (node (lf 1433647) (lf 1080958476085461032) (lf 1433647) (lf 1433647)) (node (lf 133605092909203) (lf 123153624596544) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880243) (lf 8707628904894762926116) (lf 16577880243) (lf 16577880243)) (node (lf 89620666974236) (lf 134156257230956) (lf 89620666974236) (lf 89620666974236))))) (node (node (node (node (lf 2617368583) (lf 94562496643112) (lf 2617368583) (lf 2617368583)) (node (lf 62125695672361) (lf 116553870114856) (lf 62125695672361) (lf 62125695672361)) (node (lf 134705007206549) (lf 123153624596552) (lf 134705007206549) (lf 134705007206549)) (node (lf 136355885383892) (lf 9002812838871671652388) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 1499287) (lf 102265520603188) (lf 1499287) (lf 1499287)) (node (lf 66524279119913) (lf 94562295382060) (lf 66524279119913) (lf 66524279119913)) (node (lf 8389369885) (lf 1564720) (lf 8389369885) (lf 8389369885)) (node (lf 1056879) (lf 7453331373773036159014) (lf 1056879) (lf 1056879))) (node (node (lf 1826967) (lf 117660831105096) (lf 1826967) (lf 1826967)) (node (lf 96718788228421268288176160) (lf 1116988373152989230) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16443613413) (lf 7305649320498383061004) (lf 16443613413) (lf 16443613413)) (node (lf 3162411) (lf 1098989367538040880) (lf 3162411) (lf 3162411))) (node (node (lf 129204361715851) (lf 783712101364776988) (lf 129204361715851) (lf 129204361715851)) (node (lf 114912858300615) (lf 1117015860944044084) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449731119) (lf 7674647256766074994708) (lf 7449731119) (lf 7449731119)) (node (lf 3440993) (lf 7748542341442337062972) (lf 3440993) (lf 3440993)))) (node (node (node (lf 7453250302387237781643) (lf 117660831105064) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1089973376620322978) (lf 113254932676648) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1108007568553853078) (lf 1080987064193646688) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2039929) (lf 108862657576996) (lf 2039929) (lf 2039929))) (node (node (lf 6107389979) (lf 10939760692) (lf 6107389979) (lf 6107389979)) (node (lf 102816351084699) (lf 819749698503360556) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843423) (lf 1004406083345154104) (lf 1843423) (lf 1843423)) (node (lf 1958111) (lf 936842186350526506) (lf 1958111) (lf 1958111))) (node (node (lf 1351717) (lf 963886879429279828) (lf 1351717) (lf 1351717)) (node (lf 47834057990151) (lf 1080959575597318190) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781927) (lf 936825693676109836) (lf 16577781927) (lf 16577781927)) (node (lf 3424567) (lf 9002839868166017318962) (lf 3424567) (lf 3424567))) (node (node (lf 59927477723179) (lf 1080949679992602652) (lf 59927477723179) (lf 59927477723179)) (node (lf 6510223433) (lf 102259413745722) (lf 6510223433) (lf 6510223433)) (node (lf 111225898279995991999184976) (lf 120956211920916) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3482023) (lf 127556637229126) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1712271) (lf 94562496806956) (lf 1712271) (lf 1712271)) (node (lf 31339638464533) (lf 954876376337989672) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584825608357357961242) (lf 14966489108) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956185273) (lf 8560226089090658467876) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85837127663781805736280084) (lf 102265520652346) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33539064438813) (lf 94566322012204) (lf 33539064438813) (lf 33539064438813)) (node (lf 876645) (lf 14966931530) (lf 876645) (lf 876645)) (node (lf 17249018081) (lf 8707854088174666743850) (lf 17249018081) (lf 17249018081))) (node (node (lf 88859811120685952419553314) (lf 1080983770423492698) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 6107553867) (lf 1008908577555300404) (lf 6107553867) (lf 6107553867)) (node (lf 136355549880550) (lf 127552744914956) (lf 136355549880550) (lf 136355549880550)) (node (lf 3162439) (lf 990889780731117618) (lf 3162439) (lf 3162439))) (node (node (lf 130304812884139) (lf 1116978477817331740) (lf 130304812884139) (lf 130304812884139)) (node (lf 63228026216531) (lf 1080977167783411776) (lf 63228026216531) (lf 63228026216531)) (node (lf 1153054011731804368) (lf 7453232293481722200100) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3391869) (lf 120960372670546) (lf 3391869) (lf 3391869)))) (node (node (node (lf 7748434236364146507923) (lf 95668450787374) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 131949717749800) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321755) (lf 1004418176631062564) (lf 6510321755) (lf 6510321755)) (node (lf 16846250171) (lf 936839987327270950) (lf 16846250171) (lf 16846250171))) (node (node (lf 990895282651873428) (lf 116561319460928) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685099164) (lf 9150539918246993887276) (lf 12685099164) (lf 12685099164)) (node (lf 1925315) (lf 1099000917913403462) (lf 1925315) (lf 1925315)) (node (lf 3375389) (lf 12616958000) (lf 3375389) (lf 3375389))) (node (node (lf 57728185999397) (lf 954848888546983964) (lf 57728185999397) (lf 57728185999397)) (node (lf 7315628107) (lf 136347495497780) (lf 7315628107) (lf 7315628107)) (node (lf 1941613) (lf 738671708655091732) (lf 1941613) (lf 1941613)) (node (lf 3490127) (lf 127555697705016) (lf 3490127) (lf 3490127))) (node (node (lf 91277957943850287122169870) (lf 819750793317302312) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8929188018558074372242) (lf 954876376337989704) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9224480056519836713138) (lf 11006246948) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 107212853116956) (lf 1062958370959065158) (lf 107212853116956) (lf 107212853116956)))))))
set_option maxRecDepth 524288 in
private def p28335 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf9e19483e6899b12dc26644cb896e132a873c12b21cd4276261909ca1830cbc86050fd8a8241d2190c6db064142662b59098a0e70cb483950798bfa41e2831c32d20c5410e09e9042a0d30cb48344341864a0d0281ac3152069082e18a820a829f04dc0a743af898a0eba0d1c13b0345069e09d81a6834b04ec0d24473898211ca1bbc32d06ed0dc6196837086df0cb41b7461f827a187a1d4c4c507510e9e26283a6875b13141d6428986260a22145c31305150fee19783fa859b0c4416642c786220b1a162c311058905b609c816c835304ec0d4423d827a08f2120c13d0481100e197840287fb0cbc1fe4165827205921a6c32b069911062618440887f130c21f443d898610f2142c31305090a1e1898286848b04f4122423f827a08fa121c13d048506ae09d81aa86970cac1a5434786560d1a1a4c32b06910dce196837286eb0cb41ba4401865e100221cc4c3087110ee261843a89af12fc26b447b898211ea23bc4c108ed11d6260847488f3130423c44d5897e135226cc4bf09b10d3e195834ea18f0a8c87450c58a42431a85dc32f217542c609d90b08a0f141c86250fb8a46001281fc4c3207d416609e905884fb04e413e420d8b4e177a0b5c16502d614ec10650f9891a12645cd8b9f0982135a87bc0e9024943d627b86168e3b1f4c38e473f8fa61cfa819d033046143ce2d385d8a1e3031407d434f8a820d3a877c057002d43b62789024a1d713e40b450e9862618c404f8286a1cf12dc36d84cca1cb439420384131b75438e16a90e2a1cb3f742078dbc87ff0cbc1ff50e389262f0a870c31500a640d286fc13702d613ac81250dd881e3f7a86dc0cf00a2049286cc5190ab9435e09487a701be1c163ae8704978704ac5e144d1896e134286ac451088e29c2869c5370ab943462d185a10a11433e189809f050943363cf87d18fa61f42865c4b70252124c2664acb9b863fac2048fe287ff17f41ff49b5865e10924cbcacb138226d416989968093030c02480faa193130c848816b0c6e10fa1ffc07d07fd2f0e25b86db099a41745d54acb97862b7416a8acaa18f079c81250c589f205aa164c3110591430e2b3802709d206343d687278e9e1c9a860c073080142fe85c816aa17b091400b819d019a0b2a85dc4c109860fea85cc53f0a761b12118c13504612f0e16f82eb178542de0e581d51a2d42d619783fe9e3f027c1444f1b9e363c7c1c88f2682cf04e429b816685970c4416550b3818a0402858c57d007a06a2857c6c90c0a1a4a856c04b00c5083e18a820e82a704dc2918152a157082c854c5af0b561422853c133004e063a852cba1173642345d250a39aba35841bf8d54a1431acc3548668a13f1b2c349509d814210f284dc3811fdd4266099802b031d425e034801d04d6103c37590408dfb1e6437e50958a3e185a849c4f509ee1a0a848c5411f89423e04280de875712fc1e480550755423636586730b02122434a85c521171f7c3f087b8a113014c031431f8d9a0c2409582ed063d421e367831ca10b1c7c38550838a3a146472650818bca104c033808b04621cc437b507f86561314261834ea0fb195c32f86c4a0f700ac0c647318fb21cc283cc07d080509de1868276a0ef1474812432186120c8283ac27b1f8941ce0198370a0e3130c2cb906f802e030409247298fda1ca2836c79d20d71f843804169827205a2834c03306e53f1609c816a9aaf3f646ab8fc4a0cf15e41b9836f001e19e42845065817211826abc3831aad40c626280592061418e0198374a0c33f641c58d56a0bf12dc0958321099e41763ac87a38f4a1e8a190c12b0641416e188867f0b421b1282cc5fd00fa090282bc51102950d0629780230681415601c84fb09f213d40d590538192005a335c5a70bb9199e33586ab0ccd41460be81af0291413e27884eb069541362dc8228a0970ae4092504980da005a823c0a9024941162e885cb0d89410e2fd86810485410628b826b029940fe31d80a7087940f6046903b8e221bee3da86fa8dd71c4437586fb011540e632986590d8940de2d285dca06b169c10744db897e136a2f0c32d206909f629b827d02d5176e2ed86ad0bc140d62be803d06e501b6037806d024940ce39887d90f8d40c62d883aaa05f0c542d8820ea05b0c541065015898a16c41d747b1827a40523b7c4c507551d8e81081248ebf1e643b146e78fb21dba0a8c6e70ebd001609b815080030014000852d02c11c7e3ec871e8f0b028409247338dd61e12374c6e90f611c6638c87db0e6540ae3ed8718a05314742908ff284130c5410450278e321f6c39047178fb21c5a391c7cd0e45409609b81528b2f029400b45938b2e13b42c950238146005a810c09d002d407e2ee85190bbd2eae184831e8c3f01c412046198c3e13bc30c4a3397560a74147829b14652eae80f8bab0522292a80fc293053e28a280ed01b1a5a074c762501b838e07140d78d36a033345c70581c11bd5405e7348e05039a348a80ac0710be60902809cf7507063e0279fc32d1f1a0e0c7cc4149825e0522707ce0f1e7e404c71e82491e89383e707825d048e096470f5013849609847084f3fa026383e79f825104ce383a79fce2b049a3cfa809ce211e6a09547b845b7a02616ec2db8f06a0273c242de8fb298030f041e183b7180140460df81cb03a237aa807c12b0639) (q (ReplayFast.packedGroup 6 0x457489587798f261de28b3c59d09462e6c5d2915d0b021ddc3db85c4a2cb0254057516385da164c784505f96c22e9436c831f0b0219d416b913b08fa122482f5161892a2e928afc1871d7545761af915b8b3e0e6a2fbc5f70d8945662cf81fea2af152c51351558aa61ba438651538eb21e8c268510b818a442a8a8cf1307023c3282fd05f0201453e2e281850afe07c28a6c6e50e1605328a5c2ef0d9e2eaa8a4c6810595451e24c86cd099d442e0c8910b228b1ad416551438cea0ac28a0c6e109b144fe2b981a48f0b130c3c2513d8d9e44ee5d5869522731ed43a951378ed61e8289ac091002d44ce3c68434a2630f245bf900f171544be1f5909ca25b082410785ab035144ae33b835f08c144a6027839ca24f1a0423d51258b161422891c047002d44861f584b2a23f026c21a5117813e0a1a11dc67b019208ec166510b832240b287cc5810d96127c05c867306be1a5488784609a671a54382c7050fd12d660e98d32863f445c8858b9f16de04ac5d286cd16b2289c1678495099e440c3ce87a7043a085c3da875b155e2c7c3e690f90b4e014c0c0817b05fe2d84816831f2236012c33a81d7032606542eb83cb0d2a0dcc72c83831a4944760d581eea237087410b8aaf163e446602990aca22f442c5cf83bf16fd420684084cea22b0f34889510ba2162d64889c6e109b5444629b8168a2170f345ac50ab8b4a01542ef901f21560eb287bc5212049419e2a0834c96b3419c3718a271742419c36386af0d62442c5b78223174a1604167911116fe152c2e187c30eb60c6c146829516b2027c87b84d501ee02ba87bc09f015e017c87b51118d3e2e82887c76d0fcd442e5b78223174a160416789ab093e44343a987570f6a1ef434a86a30b8a1a7e1e08b7e8b93025407e45c38b921a7c2e15067944e2e845bf854b07822e943658581221e17243e087a320ce2e7c24a84cf214b04ac5b7506796fe289c5d083c10a962e9488785810d9617243dc87b50f861d6c88889ab059e444c2c990670d2a1a8c88590a4a2271b2c16782f916c219d48338694a2232e841678b6f221b049c886510f84462dba886c6d91755442e2518f2ea213014c81651078db62eaa882c0532191440e36d8bab216f41742675087813e02ba828c7bd0b8d4106019804ca01f166c199839c9c0f1d6c3e1431f863e2e948209067063f2e945b786cf20a22dfc51382cf216e2abc17e821d062203147038b9f02560c7c5e1875908921e8c5cc84cf098602841dc812500aa2e2a703ca2716de2e945bf9051216e2abc10e82cf029e381c251900f210d42de36782cf117a22ec17c8b610cea421c5cf812b216e1e7c3ce87a70ed21ed43ad86950eba2eac2bf8181052a088c10b8b5917422c7c18980530b4e19ac81683b10796064c5c5907117321124880c33306b5421e84384daa0a32e944d5905113562dfc5d28b6f060a0bfc3678127059e289c87c8bab0eb21e8c85b8b9f059e289c87c8bab0eae1ef451384db21ff0ec41e683c917422e2c2a5859b0b8d43e6111821717422c7c86dc053032243262d3902ca18716c481650bf84460f345d050bd8a6e3f1285bc3bf099d42ae29a855ca137439478c509783c6053a845c67308bd421e1d883cd07922e845c586cb0a9616042cd85bf21161a52840c69520f71ed43ce506788fa135a832c7270de1418628e8004a0bf031c5cd47a982221ea282bc5a50759414623e90f8897319cc25c5041892a2e7a807c67317353f5603e85fd04853c7e3148278959704f485e47f38266430a0b5c13902d51fc61898f1e8fdf0c5485547ed827242fa09ac13521011fae09c90c88fc3439456543098612417a3efd0611fa91f6e26090da8fb30e0c84d47d383a242da3e6c309210d1f2609790968f8b15ac83d44b9897241923dfc01d20811e9609790568f330cb483347978a2241420a2c12f028907fe18781fe831704cc0c5418f8266063a0c6c13303190da61938368899f12dc2674279861a09e20afc13102bd0586098816084030c3c10042ad86160ab2101c30f0405052e097814a828f04bc0a3414d825e0532119c13504651d76184900e863b0c2418e431b86120c6a18cc30906310f9619483e486870c941a143e186520f821f4c32907d10f8e19483e288c312e4230439b897a0e6a377c75d0ddd1d6e3ae875a8e9b1d743a647438eba1d0a088c7a502211c0e3d287028eff1e943bf476d8f4a1e5a3a7c7a50ed9002e3a7800a8e2b1d3c38a46ed8f321bb237ac7990de900963df80248f7b1efc3de477d8f7e1df23b5c7bf0ed51e263e987888e731f4c39c478d8fa61e323b4c7d30ed11ed63f087de8f271f843c947758fc21dd23a3c7e10e8d1c263f687088f231fb43c8478b8fda1e2a3bbc7ed0eed1d163f687448e771fb439d47ad8f6a1f22397c7cd0e5d1bce3e686f28f1f1f6c3c7472d8fb61cb2383c7d90e0d1b963ec86e48f071f643c146a78fe61a9a3d5c7ef0d4d1ea63f886a68e131fac35345eb8f8a17aa274c7ab09d11c1e3d484e88de31eb427441118e0e0442377c70902210096378802480171bbc00546ed8dda002a372c6e500151c0609484b7099e1e743f08701016e037c3ef86750d261e6c3f6874504ae0abe18582ae85630c2c15844638972118a22fc4b908bd10ce25d8432886b12ec21a4399897a0e621cec4bd0739) (ReplayFast.packedGroup 6 0x8b41228ce723fa06b43e4822d238d47f68e08c91035e1f248e351fb86220c4c85f422783f2089a8fcc311062a476a8fbc6430c1947d664891f383f2327a8f8c311062a15cc8ed51ef83a605228f6cc4903723242158c213056147ae2f890b4a3d3009c0148c9123b233728f3c1f503d615cc0d550998ba61562832c56b20ca42628f2c4f50b29321e8d48c86a3c713d42c651e18a3e185427e858c977b0a545de51df8ae241a28eec4fd0c2d46c618991b0a38f0c441898cfb238e32d28edc03103554766188831523af15f401e81aaa3ab0c4418991c6a397143c12b91caa3a71ccc3b051558a2245543d2503b80ce094c81d51cb8bca472a8e8c57120c5473e1cf85e0a39b1bac0a651cb8c82104c306424586220c4c03e85fd048947262b8858ca3830c4418a91c0a27f0c4418a913ea38f17cc11f4b6385aa2d8a379c6f30e1d471607a8096a38717c430e49ad9346268416b89aca38300c40d1503b811640ec3d251bf8a6a0d328dec5e900d60f928ddc6b10d7a19928dcc6eb029546de0a6860d236b1eb438851b386220c4c11f84ef000946c68d582a4a35f17c486051ad823a02ba8d5c6b10d7a19828d4c313062a0592889c3c72225415e1e59056a34f0ba43e651a5861619d43844b5da34a2d9416b8b5ca34b0b741748bbea3470b5c04d8629045e0a3c13b87cd0e761d428d0c9a517020b8c5ae43f789ee0d2c1fb519f827604e410543f787ee11022fbc5fb0bed43be33a8694944f005c8778a26a33b00740a2519b8dc20f3426c51998142135c355843ea32f1ab426d51958dee022a8adc04f22b5464e35586b90bb111863d1876d099e040c230505f890219cc3668129228e0bd482f50818d9a42028c8c6df0cc9463e0288016a31b129c8c5c6df09ad462605b8675055d461e31c828aa00b11fc1af83b5200909e6314809b04f1461624c80e0a3071c54378518189322aba83dd07b0d312abe1718aae9e633cc40c0817b1cdd3cc6705817f1e6141262cb843ea02f00c409d904893af0f141dc89d6939f0ef44e74f2b9e56074c0e68e089e57350c0e38d249a733cac69c81c71a313cae0e981cd1bf5352e6a581c51c5135be7378f31038a35ba4c9c4810932264a6b6d0171ada074c0e38d409adb3cac0e28d6ca2ff029c220517d8ce634ca8bdc6250c953f2e85187d91f9545e603d80770249276e24a849708fe276a8bbc6cf0ce6122489d5175862203140925173894613628b8c0c5059545a60dc8c6aa2cf37f469d81b91d752e6e04d8b9aa20f42fc70742b1830e0b4c33b80bf220e0ac43a38752a2c700c48b0c573034d45660d380350062018a847c12b220d15862f9861a890f02e4243908e8abf157c2758560a29f024c00b514987d610f25d0c5b1174144ce2bd81a881ff025407f513182520f0c8a3511b8ce61a525b7cb6f01bd440e0518284a1ff1df43d050c3845e0aba85fc071047942ce053843ea103133482fd07b0d2537463a186a69a671b348404baba1de083a5d2c32f065a11d25d0c059041d2e7e2f99094973718a413b4b998c1602146e84b93a2661dea377c6ef0f012e2e065812496ff1c140704b6f8e061d2a557c0b70cea34cc070470189321c02513c193205926ae02c90c28d3f0784335441785d61e2218fc41717420c7c1d88b7f077e2e4a20bc69f063f105c18f89ab16de446c51348bb8256440a18fc417063e3c0c45d8aaf21662dba45ec05100c522ee18f89ab0096105c85688bd117601440604b61819a414a4d5c9ab174a2d845c54b93a2262e7a5c5c417063e3e3a5b0c2ef16dd2c7e3c6879e8f871db423047899756170e07087030eb1105e3e18b6f082e2abc10e8a26882f170c18f88bd11762d840258417163e169c029902d0326030600b80c1012203ea20bc5c3079a2e7c18f8b6f0db604ac5b09161099e1e6c3bb879f0f12012c1e58b8b16fe167c027916922ba0e6c1ce8b9b06ba0cc419980c7094a2e6407d8b930102113c20b83d108f61acc21c4b618b860f345cf8b6f02561b6c4d58497099e1e6c3a2905f163e169c02990db205a2d840c280b705aa0ac433a8ba4a0bf1f0c5b78217144d1f0e2e183cd173e2dbc0958b6f0f862abc82f90b385da2e9282fc5c3079a2e7c8b091028f87170c1e68b9f16de1b6c3e189ab22c2133c881879b0e521ddc82f8b1f21b62d8416b8ba4a0bf170c1e58b8b063e013c8ae9159173606140638ba505ae45245b047c38b860f345cf8b6f092e440c1778ba48b872dbc3e185c3217e289a3e1cba116de1b642e18b7f0f86417c3bb87b721fe289a82fcb6f024e26ac0838ba10b860f245c5859b22620e741cd8b9906620d741af80a1173610fc06384a30d6611e23e1cba116de0c7c8b190b3163e014c5b78ba1063e1f0c4d5804b2216417a3e1cba116de1b642e18b7f144e43fc3e1875b22e142ce5d08b6f0db2170c1e48b8b063e013c8ba914f22e626ac02591672166417a8bacba1063e458a8a7c061229d45ce5b79171a2962e928a7c04f0b361d443ab87290f7a453c8ac45c38b862e845b78223144d450e0c290a5816e450a2e1cb9f214a170a8b1caaf0b0a458c5d245c39742170c5cf516f824a45b606080c3002d455e06481248b871b5c5d284950b02133c3d087bd0b86455c5bf516b814210fa8a1c2e3228545a618f90b302022d8405880c71736))) (q (q (ReplayFast.packedGroup 6 0x35fa7adc265049e386a6e4c52d02c1367e6cf825304d63d6a6cfcdc904aa367a6e3cf6504aa094c6e34f659b3a09ac7ab4dd39ba63d941358da49ba709541298dd2a47743ec002851d2361046608c81170bee090a917c4c500aa0492911c11324450dfe7ca837f1f1926a616882d5135148ae117826e882f04a436d8416a44703f4022902086131b6c18452118b061b2c2e251b98b360e728bbc03b08da0dd285dc031035140ce3ed8017171713045c54d0f879a018a3e1c4890ce6446c8bb87e702061f0a633c4090826319c67e4d0b8172342a686c12901bd342e09480e099ab1e9c3ad8320999f09ac12b8c6e996710b48de4cb194ca112c5344caf8be2100a632c7d10c951a3634684c3098232c467485f108063194645d0fb18f531960328c650a2200746458cae99631a3463290fb18f6322c2888069003a32be91791b88d1b33b462685450d12317c63d868d19d210b467686af09861aec2a280ad0cd2330c323817f14e932a62f98616994b019c2f290332395322e361812304d6099412f8253194a322c66b8cc91976314613d907509ee3142652c25304be09946448ccd198632dc2f986bf024609ec0b2823f056640b2632cc6519fa104c6764c6598ca1014633d0bb19d131962048cec98c31d7c3894c5380e2025a628c23f056605aa626d21b19b5311e53b83b914c5310e00e808a987f03d42554c3b823e02040574bfb89fa13bc2ca4bf38062069a5e6c0f3012d1ade35b824904b232ca35bccbf049a32c2346c41d24211a2662f86878d0e1a2407a92228d170d5467646898dde312a343cc4324561bbc35b8687212e1a2487d868a8d0f3134628868721f6314a345cd0f1a1a1a3466b46898d121a1c3458c51179a3352344cc4d1a161a246678bcd83c62e8e07983048f53090416646b7a4561bbc67a86bf0d6e1abc08c85d9029e311c3d48c3f189a342c0f181d90b72333c1658bfb179a0b445d147a98d7e048c2608c3b0b7231440ec902d0f522fca61fcc47187e16e467c4c3f897e30fa623c4c1098a311c6578ca906fe41cc6524c3f88fe30fa621cc652456319c3778c4309821314839837f18c148ae37790c5189547fe20c90ba8ddf47fc90486bf0d5e176437751ffa456317c91d91ff19ea144420f923d0b6a32840be92430e1a1ba4676834f19fa19042a75243803614440e2817d029148f600d8511097e1314650834f19fa33b40e2817d0c82052438686e90aa60d5c1e78ce28ddf12fc26283cf0ddd48ee91d923d19f149060d6814ea47f06b487b523da41e31ea91dc38319bd48e690d8c7ca46f03dc25f84c1083e12b291ac573035148ce20d9210a46317cc20f91f88ddf010409180628a571bbc1cd434f89861314296852b19120d3c66d522f82fa3282916c0ad199148ae678838119bd48a6288801b0299489e2f980710485489626084c520e5488e25f84c1095d4336866864ea443078c0a951e589d647925a6c4bf0982107c25447a984362d321cbc4c1098a00f42be8376872b0e5c1ca87a8a43f1ed4348521d8986130483c521b898613141a45219820a134290bc6d9063541468288756a42b04ac36d867309020ba48d39213a2721a4a908c4c30982484285dc5f12175484603983fca0f30cbc83c520f8a420012906c1e521ed482626084c5240715c41b751ff897e130425451518d9a1a6289dc6cf0ce644ea4ebd1511a79179e2f386750465273e866864a938b275c4e789c4a3eb1b7433451f3835a16528f8c02302c1473629b90748e8f1d1c15751b38a6a0d2a81ec1cf207946768e983e0a2ff099c0e7814ca14f15cc0ef8594a07b099406c903d029933be2b8837299d713d40b44ce78afa0dd23e4c4a9018e12ca39ac0c708f51c6e2b381c1214d1c66050843a8dd718ec8bf4563832e033416244e189c20532272c16104521cbc38d418b801a01320aec4652181036e0d682fc811b05742028c79048a32d46248c5d003a094c033808d241a324406d920919ee06ec8e6414b86220bf206dc3110a2a46cc67b408d996a321c62e808d00ce094c00e8ccb01b6480c26f84e10a2a33dc8f88c91036e0aa48ce823302ae1cd4391818a81b732d462e806704a6007420286ea811b321c3e4806704a600740a58cfb09ca332c04685630289023603384050e161c4c39886fd046202342f480db19ce106467744e5803a094c0338c8723ea13920aecc7902ba47cc675414b8a2e17940a582310e621c2a272c4e50e16052c27084dd04621c640af44e58e2e1cc427251f5a41a47d28f9cc49048a32d462e8253062a47fc58d920d192247cc64351ff98ba10448ff8cee8f13049c3c4520d83ba4702905c5190b29482618891b2a40f01ac90351ff862247fa903c5e907cd05760ae8ccaa3f3147c30e415d82ba3122590c311153a2a7c16a898682bb31e40ae8c5c8ac706b40db91c1192105761228cb5049a321c188831502ba324415491f316290576033801d049a47648f891f919ba33dc2b184ed09fa0c9c28a92030e161c543988c8702620c5430e8cfb0bca1a24378823102ba2c82902c5710b29480e643814b029a05bc0d681b7238232328e1c51f23851f5e3ad87d6a40315fc0f651ff81f20bfa8d9c1e905f913960af84e50461091612291b318f147f638b8160a133146484c4245a3f631241228c5c8f9305bc64f4245993e) (ReplayFast.packedGroup 6 0x1de94a85b113da27d41de89e902561b6440f8041027e04bc28586b50b3227ec03b897324da12643e287af0f361e7400e877720d6052468591850e1627cc08580b1016602d4898839b0dca0d7419f847b08f244844f84077a52a16c44f683bd13d204ac02986d9008213c427784ed0d821ad435f8599008a41a42c08495099e1e743d087750f7a0e342df835f0a8a27cc29280c708f6049423c80770832165c85a40e381c6040c0725027a04e27dc4f486d9252a0a34020827d09e241b44b9812705ce0c743ac87530e061ed49448581093e1a6413580e4a0db014c36086bf008a40848b75027a56227da728c5b90b7a49c47d24e4d8b0216fa6e4c6c10d7e408c8374d1f873a344e198843e8f5f12643e2906d01c91c0636687008ec7409c0b4427d9ca209f43b186ad0d721ebc28d92c08f5f49ec0fb850b029e395c6b792c724d20604689852d211249bc68f80231b921c5c3d78d6f257a4b142a84763a4d609f484b84f10d821afc93d805b1c9a1d8c9434de5830205d46f24e4da4d239323b1c03104121d8a963cd391c514ace51f83bd148d49fe93f821d043e2fe272bd2c72591394613e8e5124f649ac959855e9af7395c6bd82571c2939369698e4ca5ab3f5414543038186033418152c59ade16e472652bda552073468e4e5184fa053c728926f00c2347c6b78d6d06aa4b4268fcd1f039a3952689cde7039a344a728d26b04fa49ec02985b1029e13b496892bd24d24b147b28df51ca20d4472952d3836a37c293dd27b0442085410f8a02a59f4b3c10a821f14094b469688221043e28f2968ca59043a2f5a967cb3f04262f5a966c0d105994b2e5248a770eba1b6c09587590f46133c24a8a7ea4f749ec5248213141d39a65ef83b917e9311e6238a589beb39a40da8df4a59337dc0d98d26a537015c94d52c7839a06d468a52c59cc24a8c0e6820717e63482951ce61036a37ca104c11525460822948c2b5048549ee10e8211165d3f662dc8fd8a04f16c47b2427d829e409c13e89f724f62c449488b1113ee2ba42af854d1c4d49ee35686b924f64b0e35686b90cd149ee28d8664a1071b24302864a84fb409c935814f04f9378e73381771bc509f64fb82cf15b6085c54a92c30b622bcc56d828d09da1ae457491b3210609f4585812b0772454c22492bb160509f602985b10d821afc35684db09ae018493d85e122ee082413e8124a58716c457989f70d724acc58880ab15d23d942a6843f1ca60ccc58152b380a61ad435f86ad05461fb495e5027829e49ac95990270a361ab435c92c18cca157a958c9e304462a7a954d2b11cdd409e95486ad0d72409c1118a9f053e4afe334928ea04f4a5402986bf13d2278c147929f013e0bf48ba83049baf095c6eb4161a04e058295ec6c10d7e4a1c05592a302491fce0fc87f2a55f4af42dd92aea57b39bc2de8e60a5674acc0a786b9252a16c48d992bb254e38fa959c14f0d724a5495a85b1256616ec2dc8e5f24de394c95392bb815610fa95cc12b22a54ade01780ed00994ad6567822313d54ace73785bd1cc249bc958ce5506aa39a2957c5b91cbd4ab6199916b15a94aae21a878b0ecd4aa671485b91c4d4a9e950822315a22b3c1998ad4a54327b495089eaa54b440489bd13709a14a8e15c803922594a8619989f0a53f2acc11189e4a53b046c810929b8062082294cc0f908514a5e1998434a52b4a5410d822313c14a564f4821915114a4e095845522a54a461508adaa0bb439c82e875ca2a71b6c8a9875ca51f2b7411189f8a51b45e420152838d5a1ae4330526ba4d64a0a866d0cd09a14a2e1d085e0a4d74a2c0e5926b03961604944528b829e38b2944c9fb04462b7a943c05304114a1654182e915314a0e0a78e4ca5031e843de85bea4ff29f41108a4aa4ef49dc566d27f05d20b44566527f95820b7456f527d93d227ec16b89e6a4f739041c18d1ca4f30b2c8b880cd009949de5588a9d05ae2a7a93ac731046549ae9358b12a4e749cc0e581c91a4d49ce68d81cd1c7549c66e480231f3a49be1d2904ea4d313ac934526d93f625cc17789e8a4d72ab41748ada95932c4c56482d715b549a61038168a4cf00e40d3506584322ba23e1c6cf0f850c9e1939064944f467c51347f383821fca8fbc50f23ed40f600d903ca2fb12048be503b803a40ea6b7cf2b1add46160949184973312745cc470185ba1c023f6d1a90fd904d612b8134823301e408c4d0b8906342a8f7c01b23dd329612b8ca4a2bb013c8ae510b85f2442a895c0bf2255403e1dd900ea4af070492b51898832470a633c40518cd452e1719188a28f049c8a547c58252451a099c1330f891efe09787be8ebb1b6c3ae516383c2458a343c0810d0d46be20e91aea0af015482b5265822a018a931d26324ca23bc16a8818a4cb0b5c1778804a4c7237c48a82e3101139461ab83531ca1498649183b3126d497e92f8213042e207292fc82d0422217292ec13d0276496e17e9259860a03141665257804e159c0c6525588ca0dd2929d12d0345494607b8096a49f01b404b50b38c7642ca926c5310a661b1223bc4a508ed492e3138276a493128c8a05247806200b48165131899e43fc1ce447787d611da83dc6d70b0241ec8984477818e11da922c6b90d6a17fc868523d89f213c42ac43f7814a0fda7b2c53906953d6e7ad8da3049a)) (q (ReplayFast.packedGroup 6 0x181436986a0939f1b4c303848f139d2cee03b85a50b4e4a545a18b3b166b131c1df8b349687169c14e8a0296771ae42d38b3b08aa35ec5014b3b964a2d0c14e91f10c0a11442259215166e2ce48978b3aa52b01dc948c5a713c1347e09582e71a3d4a3e24a84caa51344544fa528181420d2c21f464b8ca2192c3138ab50a9a2792350c4cb0f3e1e743e887b50c961a84857527d806a069a938d0ff22b9488e10b905d13e9308e6119223042608445265223966608745094c23953227ec10b8ade9823308c6088607170130161df83b5180937d66fa8bf31ad91de6895877922b92cd659e83b516693b760e392229beb3b746fa526f951a0ee4549526d809e2e4e04d8b9298cb189c632526b8ce602e4382c6930e0a037a934c60b063d488e76d81af1cc12e0e1d98b82a3fb281c1d98a04a3e30bb495c5101a3e2084488051f1965a0874506516f876a0efc5e7512d8aae176c890c51f0cc138763e887b51c39446e14686010cc511861af8673223611843f34e1d8c0a3872880c213148d2e4e19986291725435e86b821d04222cc286bca110426292a837d0b3148541b6836821d04222c92836ca05042628f276ec1af038e3b72813c2e920b9406e2ed85210b4e13ac0b48e50952f27e456e8217152d404e549821715b1403e72f89ea9f0b12544fa4e719ce20efc1d98af09dab3fd41a98fc29ce32b9c1da8ae0939f273c2654e5f959e085c5454e519ca2397a186c6750619395e73882171cad3ade541821713c5397e72f816f1d6d39c64fa8e63876a27b272bca8d076a2a4a728c17d02ee3782726d01b1cad385e15981a49ba7029c1454dc9a53644b26cfd0d7099d342e6e98d0b1b9239c26becd9f1cc635f412b8e169c3b1a44350864a9ba306cc68e4dc984ae09ac70e4995878a2652186c30d0c52374413c40778b2601da5c9cb930739348e0e181c91a45371e24c82ef20b90e661dd86d10a8e11342df83992201371672181af1da93606089828a9af70b9495c4d1f892e347a6b2c6db1a3f42dc3ae4d0b9ba636025bfcdc71af526562a38994952b0ccc6e3439b873649ec94a8adb042e2a5203bc4f300ed2c261dc92b8932b11544ca4acba1f22de2564c3bb17b92aee15f812493e70f2426d49958dae4a04268410f821e198240fc07902491f062f087bba02635223bac2e720b91d3e06880c908011c5e05382888a4b47f438543998e9e1f0213ec52f23e1039603c929080ef01dc13e80e5038a071c6b040e580ee09f40728adb13ee085c0bd817d02de2a542d8805315e613c43568ae907661dd4585806324de1494581833307321d443b3835b088a135c57e84a7132a2c4c21ac12705de1f321ccc6c10b321cec3bb827907322aec1af809f20662c22087c61315a5039694a85b101ca088c568827d02fa014c03b84ed0d5a166495a80631eca0f3c29292a715aa043c22284d715a612841b78ad715be0d7c2c08ff8821f0edc1ad87670f761ddc3c5869d201e043c21a40e5a52a014c2d880770b321ae44f489ed0db20edc40f89f500c649bc95a80e5051a14944f892a10e2e1eec1ad8445089a27bc947861323211c5e35686b90a8a151c95f40e584fa01dc40f89f5252a014c03192b524de16c44f683b713d21b6435685990a4a27c495087170f760d6c222844d09ae27bc94784a1231a27cc4b980e521f227ea3ddc3b70ece1da43bb87bb073216fc1c18d528e2f4a540fb86c10d6a1afc35685b90a8e35947c2928f248602ac05682a30e1604946e287ed13c61c5c1048eaf04ca394240fc4c7252a16c402983cf00c51ebe3c987528eeb1b6c0958af315d20ee47b285251606112495245258d7245aa072c9e901ca25ca1cdd27b252a27da072c2e7256101de0728076871b02e45bf911a80ef01dc93d827d071a0e6c292821d02822db2292c27d00ee49ec1c6839b0b62070c0208a4914c629dc4c1812b0db6125c1da84cf25961e7483580e304be28921cdc5b1038e070c09f85990442087c1cd8a4712f61b5c0948497099e1e843de85bf0a8a1494300907b14990e6e11092b2871b01dc93d805304fa06bc0e381c309e21b0435f80451b920e3407680f901e6488c092438d80a613c427784ed0d6a1afc76990bb22ea0314164807515950cfe03084da80ef01dc072c061232d01de13e807702de05ec0728adb1616085c54a85b115e61b6c0958b1309e20cfc4ca82ef09320c743ac87a3076a133a19fc217152a16c457980530db604ac58986bf008a372455d83b5092a133c3cf87a70e7e1d6c13c875d16062b242cb917481cb05bc0be817b09e2088c56c8adf01ca262c2cc92950b622b441de86d70f8a1e843de8e4c81cb4a542d88ad1077a1b5c02985990d7201146e4929f0b0212542df87bb0f821cfc3d1877f04f2133c56a81070b2e347a03bc27d13ee409c03b92950b6227b402984ef09da1b0435a86bf13f603944b9926d067e0c0483490f913e6034423d847922f212843c290b4867f27dc24f89e9024e4a542d889ed00a61b6402084ef09da1b0435a86bf20d2160487c8aaf1f5e27cc4f384a101a211ec0929179014242d2072c9fb252a16c402989e909e213ac36086bf008a37242c0833f071a03b4072438da52a014c0228dc9253e3dbc14792b0867f4a5402989e909e213ac18b927d22ea165c1a392a71f0903960928fc52539) (ReplayFast.packedGroup 6 0x403c23b8af7068e10cc0b490250bfe27a495086a115b63fea57bc5a30b42192c43b80770d72194457986a110ba434223bc4771cc510ce43b8a910b4616942d080770b32261435084330e552b6e56d829d0542278a56dc5a10d6a0ec495c82cf223649da548cad513e2085c5484ac1809e0ee45c94a85950a115457b865110e52a16573886510c6112c284865115c9273e4fa89e113da398c936464b8c9644543ba498b824e0b9c18e498595122b4456a926d1565214676a8fda8eeb21dc1cd464b90ee2a5c43b8af90c96114442d472b950a085c4f246a18d42142492f884e8d43214410b88208c9721dc42d8877130a2b6c57c86070eea1b4c2d2887715fa1a84395812b1cae13443cf87d10c951cae57e8ab30e56189c4e746a195fa21dc57c85a500ee1a840958e5722a60b3c168907b225a2a1a350c8770b4616942d080770d6a217443085090e562bf461184910d420b3c88d8acc8eeb2b6c57c88770eea261675b8a9e8eeb1b4c43b860715fa2c2c4c2849321962b043ba879f18ca2aca4c2c985042e262a560c6070da6168443b80770d6a124c04290cb0eea1e7c42e88610e721f44868864d158205f41384b0b92e627a44f0849305ce488a57ec29f053a27a257cc877021d2b6e80d8b0b15b62c4457e8451155a0a745898aef8922409a3bac29d0ee92a76251919a93df2bbc1af8af8821f043c4f74439887243424c4c989130e0b5454e498985ce0b444c44ac1859e0b6c88d8ac0a25b085c4f3511b846e0b1c93382c8821f043c56950b78236018a83dc5a10d6a03148b882c90276069c11b907a87db0fb421e507b80224342382c49d0e09406e43b8fff8b6a0e6a7fec49920f53e162bb8bf28f571e4c3d54b6fa2960b8c05b8b6e8ab314c42ac4edd8ada164275cc601084910ce09586db052e112c26884330f3d378e008804c9af70bd44c54b3b95ae2b94575844715c52cd604d929688671f44219860122f52c0e42e88610a1110e61f6834b08712bce197832b08712a8e09e832f0bfa142243dc87910f61422439c87110e6142243bc5a70b5e16c403b86ad0d721a746bd855b154621dc57990a91cbe0d1c5818333166a2c44330861115fa11147de4b359af616c42d38aa315e601dc72f8b03066616bc1a3855b16692a8e2d380770b5e35ec2ad85ab0b62397c1a38aa3254e088c2a585912006160456f4aa38b5e35ec2d885a71cbe0d1c55180770ab61ab435c92a113e22cec3308de30c2211144f74e5f8b5e16c435c92809c371ab435c80a10cc217c421e4aa38d3a16ac2d780771546142411188609bc7169c2d580771ffa16e42c88ffe9af7169c95a8ae8886718a404d86b50d721e3439f84329a270a744f14b4384ae386a59dc9f913e24a8459ac9f7089a3ff2582caf7161a11245824af788aa11345804ad795ae11342228afe95af2bdc2298b0493ef151c2a689f68d3b04ec09c92868bff378c0be869c886710cc5cd83d1045a17fa34ec16f1d7119461f6909c8c9b194434e864c9547207441090a8840701dc2c8410f842e2a3a03bc10f00ee080c03b810f0b4e445442dd01313e91f1676e92a28407169c88a9100821f01dc2d285a7021e216c03b85a5021e1cac1d882030b4e1ab435c912d21ad043e10180770b4a169c08787c5043a084455190d70aae2c5c0a08ad70b0e2cca56bcb2509d64a0c291834b25511f1603b85a7021e1f1410982031422155c4fe8c2305ca04ac36d86ad0d72161c24a84cf0f3a1e9c3da875b0d32446c8d347c580ee080c2d3810f149641b42ab8a19250618043098a41089e308c36682f3092a161c34c87e70f46142a087c0770b4e043c3e2821715062a6409586db092a42dc14d91a68f8b01dc94885a5021e04ac36d84c70b321ae44f6804f045644c47c289fa821f080c03b85a50b4e166435c8a8915a22b742ab89e91cbe1f1489487770f36043c56f850b8d9a4a3a087c6ad0d72113c087420380ee16942d382030a16216e42d82131669216e2638e708a17080c03b85a50b4e1cac285885a90bf2c9c1dc8b248e572b441dc8ace8407080c03b85a70e56217c10e8211162d2a8e28c85cd2035217e03b85a70e56216c109820313f9216e1018a188fab085c54147c586624ab2395c2030da601dc2d285a70b321ae454f812b15422a0c551845509a21e6c3bb912906620ccc8b58aa684570cc48b592a0840701dc2d285a7040608ac23b821d0a17084483683b9164d11de2638e5f24de0ee410b8ad0845701dc2d38203053e08ac10e821120da11542858b32845701dc2d38203053e397c1158217250a4a4a115c20300ee169c2d28e5f0a9a0a7c5448ad115be115436986b50b32181432887d50f461dfc3e284cb2252262c248848106662b4c56b847715a9080e03b85a50b4e2cec11582130406188e83683b9147d080e11580770b4e080c22a906c8a170bcc24a86a084072cec11582130da618fc03b85a50b4e166435c8c23147e1814179804f092a080c3508155051a1fc4519422b80ee16942638e7100ee169459d85990d7208ac14e850b25261d7495c8ae10eb2112c3bf8ae522520284689450b85d227ea115c0770b4a0c3c36984b70b6a142c2cc8ad10456216c42f8acf15be1cac22a849509961e6c3bb915b22520d8419a87070cde188c384420389961e6c3ce87290f6a080c0da91508d43)))) (q (q (q (ReplayFast.packedGroup 6 0x2aca896c53b02d1446e0b99154a21f3e0c2078f78a21b3c6478884131b1d43fe1098a06a1c741b41df91009e4b30345ff83bd18153afe79281bb1d7d2fd622684531281225e52783b514ad21265fa8219165920be53b821b14192096412882f121e0864443482f8446085c44b48259092209410d882e9827111c60950cd940a28f410d8a589303291c4c082d51475212e41c88431096114441c8843105a1fdc871882aa197296c52b844b14a52e4e5c9844d08aa29c22d4c5a920c60ea2851c3b51805124e5288a57092625f27fbcfe91fee101c7f04c65827a319283dcf111e2a0d547854ec59d8a41ea813c37b1e192b0e56189b9159e0b7c5df50119e1e409c78a4ec5a0223b140db8e0aa0f73aec78481bb1bf9406e80d83c307822f52828c6d920a24432561d07b05d60b54561507b931a0b4c4d8504b9aa23b4c0dc8e3aa093003c0264c019802306a734c0b9090634325e7cac917aa2f3c5eb4ac99cd20f14564502786a63c2a796cef71e52190c7964bcf877a2f3a80dcbd7077e2fd22e0c6d90b81403e7ca83791f19400e03e84249fff01040f54ffb89de090a7edd149095d11e6065847889cb14bc2724c238226046c01f90208e9b15d41d0836e8e8f1d1c92546a78d821afc2bb81ab184600d4092430b8616189c149822f0d4e1d0c3a68fcba4963cae08482ae8fb3428c7e587d907163f3a3ebc6cf05ae44ac88790ee8c9b1f5c3264edd8fae420a76cc13b026e07aa76ac74522851d1e3a3873c9d6f16048774eb585b60b744e14e638ada163272fcda91e6a094c7104e5782561342632cc65002d347e36d8d1e9ca71b4c312844b2199386e25391409317262c1da83bf123137d6177838c9adf08bc5b744e5804613926b3c2db177d352e28f858c98cb1b0435f8075103d30e60cb803e985f01541e48062984700e45b54c21a26e0d6a5fbc26b115d2fbe00e8dbc97831b5418e49bd937a2f041718bf697cb3e942dc8fa288f311e423d430d89760c325eec5f304810ea602a83a897a71b4c36a8bf488f311e41f884b297970fbc21e4b6b8aee06aa5afc483092630222d9c4eb0b652d1e5799048936f23dc1d988fa93670b4417382e9136d26a64d48bcb13660bd45af4b39827604dc0f74afd95fa277e4ef8b390896247a57ecafd12cd2ce622a89de9617114c2268b47043630ba581cb03161611342238bd0962711542258b3895fb255c224892a93bf254c22689248f1b01c43c6499588aa112c5e945b389da16ca3c6c78d231d262e49c83b31249217e17382e913bd170e09382e70b86262a3c6c50304811dee5f28bf716d62e644de472b8d821ad435f86ad15f9192e2ba83728b3323dc40682e711510e76199839d0ef61ddc3c6879b24324a5a2acc02f005a04921fbc6c10d7e1cac93e904a873301e415a823c867f043c03b86ad067e087411083990b62169c029869d1eca49fc21c90a90ab2018c1fb8a7309b6169c10e82210b62298c52c8333089a311c7fd43f78d821ae43c283f7005e005a2acc077021e169c110821d14b216c48128061162629cc226864a873301dc812810f067e084c10e839b21ae16942d0839922b247f46e24399821e41b41cd8077204a0f3442f845522010cfe08780770d5a0e6481285990b62169c72f8f650ab249fc19f810f25a201dc76e8d6f17ba188e2a68a488b330e6c88a839980ee188c2da8559021e087c8128fff0b62014c34e927f08724b4451f8a470a8e0e642bf81c71e56018495743998d8216644ca83990252290c4bd916d0f092f7610f85b525a228fc52185470666394c0e3900295f315dc0d34623821e01dc3119025073616c47b292d10d72043c93f80770ab229245b68bf50a9a050457c8e668c47169c087862321ad2e4e53c844914e9188e03b90250c4521de1a592ba8c4716842d385a5021e41b488084550c4621dc42fc5a10b4e217c0874b358072049242fc5cd1be9188e88086230422217a58fc21116552c4e35c8f6522d52c2e5ec844517d12c0e5f78bd308a62f8a57ed0b902d92be68b58af9187211246104af988aa112c60a485f90be2cb256dc1c71da52a46282840084770054009823b21a1273e8b78bdd07662f524c2c90b076a23ea43bce5d038a06bc6b38bf31db1219693280fc90c7129c8cd485b81320a2a3bac16905151cae2bb81a48d4301dc76e464b9dba35b2243c1b51bdd11de69c8d4a887310e4487821d109110e610f8221105d10ce09e828a84570b9c243410f8eea168c2d285a1086621dc03b86ad0d721a84807911510b611dc115810f0ca2184454886650cc2112415185cf087205b48128af6845721dc3ba85a50b46445442d8477201e166435c844f10c6219411592810e5508ae2cc86b913d227844f6822b02561b6c32548658b461ae404f81690511218e03b8433204a21dc3ba85a3054605b42d086a1201e16942cc8477089e218c432872b95222614395821702561b6c3148a8d09a22c7c59a48659c36173c57b486390ee403c227828d15b5208643288630a1110e62d185a50b321ae440e882113d627944e7843913e12bde72e816f1d692b6e4f489e315de308a350c6a116052a5e1dc83330c97192c2684a858a62156a219c877152e21dc2199115073526165688acf07722612325d0ff225110ce3ba85a30b4a1684325887700ee1ae442d855d150a) (ReplayFast.packedGroup 6 0x21c09980230e421c7c66c902b0e1646cc29a81490ede137428b909902be33ec8e3865d04ea3302000cc9f190e33cc0bb8ccb00420abc64883150002312486281e918f2007e0d789e08003327c6438cf302ee332c01082af19220c5400f8cdd036604cc4f087210e3e0794815870b18f200043cb402183be44fa00fd1e90082327c6438cf302ee332c1888121060e0c541ae91d919220abc0d989e11402280c0f28c7900361e5c05d870b0e26008c010801f0e3e1bd466c818d0ad2018c02183b1073e049c05b84bd140d0c2e8ec804118f247b400d91e9190e048464f8087004633648d9839f00c5021e6488c87055e05bc04342af990e07e464842ad8dba177213bd24f01d6411a136cfe91b8210247f04119813e0c4c362828b058204620b0c59f24d9043614a81571cf104262e9806282070f0c95a40bd8d9e0a743e687551c3a1d4a05dc027010f021c26f84dd02c20632043c149010e1c2c271871f0319021e2928148804b0a4c11786270cea1b2430282771f96040c39b87cf0fba1f34915826d210619243498691003a04bc208850d25ce1d248a582af055a042c084810d017602f42b381bb24960c2c3a087430a524ba42a68173010e1bdc37c878f092a115c47a87070dca17ac2168024a5d300740a487130dfa021a973c6050cea08bc1498fcb0e6e48ac04082730c7e1cfc925809925cb0a940574103852608bc0814fcb8e761d147e550818a5601648424613893204a484046118c26184428452e3862a16bc36252e1a1a2177a96bc0cf25ad4b7e27e861ca5bb00dc1b952db818e03f296cc3b109a92f06349913917814b1e196851f258d4b5e0658016a52b4a54284512780aa1dba33ec0d1224d19e633c867d0a114b5602a83aca5a700ec1ba52cb80aa42b2964c5330c661422963c5710a114b1625184d4a183106c86052c18066005a016c02d00661dba95fc073002d4af629a834d0aba4aee317909c846317a411843fd88d210041fe863322d54ad636b84cea5670014958c4eb02d135960958d64a55b0c4c31886c4a24b162489252a98dc244141e6869f0cd6407c2b9859499cf00f467352a7814240ca952c3cb00a6421481a52a38aae155428452a180ee407a6bccd7904d609546cd50858a820d2a740d085029917fe2ff8e80887f18dc21f5133857644ca6bccd7904ae384a94fc4f509da157294ed1870ab930466088cc716ea181460751b78a2e46da303d29d129a25c430388c0a53b331c4a58605116149a602b8fc52069331e30192688beb17e42fa86c4888318cc36285f9088117b62f785ed0d89331636e866a94d7331c66281248d3f441437083cd0d3e29aa315c62d0c56142294dc63b23f94a5e15187f08d4b1b842ef45c78d4a171a94ac00f06e94a4e07e929180820232687c62f087d2e9e1fc847a94d7014c687417994d62e9c0bf81791ba91d1e3a38a50a51f14f4362527f96ba49fa942d19f002d2a0618f8a6d0c162a02940c54714493a660b7817b1d3132be2148caf084549fe5ed82d1179149de27d834aa4df499c5508acf05d22bb2933d26716ca0bb45c0526785ca0bcc5ed5223888a252a795c4f70695355e27584f50b1d29ae77c8d571bf51d1e536854714d515e62bc836e82070414081874684ef1d543a8873f0e8a3cac13b52198d6a1aa42ec51fd814e42cc81f852b25a947c60ab8e7aa3df1aa43598660a36b1ad435485dc9307027c145468d8d1a33d2047c6df09b502260478003011125ee29a855a92eb25d44c1821b12f545ee03480671e9945c651b897d05aa28f24dec97b149a0b8c51a49a9935226f2417c849105d45be8109032a2ab05d40c08eaca2530ecc1e08b4517be085c53150cb9422086c52542b182560ac2609ce4d18250fb631983ec97a71b445e94c178b3e44a25acc51523dd194631986508e2f18ec38b452b8a8205a225ec4bd0a552d3e5a78b59183a110c60b4ba79d0a05c47044763a2aa45bc14c82a1174d14ee29d876297272e4c865516f976a0a545ec43a5874a3d926abc1731cf1355675481711c8d07466ab81d107120dec6aa51379f023ddc1c48d48a1c73cb432286471e65412e762907b1041407603085da9b8b438c6e25019837e412a6b4c3791e19304e80c9137203a06e46a24b59969e11446094b4f9816303c2258c06956f2d645a78d6903723982547cab702ae2a3a898c06103e9257e38e87548aeb25544af83d3129106fe0df913083ab15d41b741d19ac20df47e741bf83aa06fc0e88d14a26344c468d81bb1a5d44c60e99130a19b29641e18a569fdb3ee41aa8fd69e4739447914f0780f2034a740ce051e5205cc7404eab8a321642592d0cd164a2cfc10b8bd6964b08641118b248c1f46d43074c2987820efc1d98c289c933aac72481731fd93b6e76d8f06a2b30e1c7874b4b842e088c5a54f239c063c8c0b98e7e9db737f40b98e7a969f2d6476d4a2d852e28b2424c849042e088c5a75155947a296c14b8a2a905f20bc5234a31945227fc10d8a30a2a714c428e855a9be7454c690cae915ce0ef45704b599a4206ec5ac4d219a4207046f95153959e0c245735143947a0c2452b5137a03206ec80e5131838207546f7500d948e28bc14b8a78986b04ac094897a95a715342a58c34958b1024208900c931f2b4c4c782d5158944be5048a41043629aa559c2a10532)) (q (ReplayFast.packedGroup 6 0x11942358f4d11ea070481c907d1eaa3cdc2f18f4f080e08a42f083cf1d924414772817503f22822114c38f073e3d1c2978023085a46741a141c187163d441c18f491d1a207c2328f4d08d60f843e883891e96000465b8851249a07041c7839f07460dac1b68f470a5e008c3f983430eca1c9c2af8e8d07163d441c18f49206a3b943978ec923ae069c16482f9096507061c48f4b07063d242f083cf1d9216d40e08ee503f21cbc390872d045205bc2ae851d1c2523d62e783a1079d21460008cb70bae0f3c1d19046903f0f841c584a91ea105762fa815c8a270e0c7a4838b1ea232dc00085131ea51fce2168f4e8fa311b407584aa8a4f043c94581ee8a2714dc3b087f309da45da1f0c3891e96000465b838b1ea20e0c7a48405083e106c7aa8f4d1e9e144c2f181451e8e10b429387d109da45dc77283e11d1a1fce0b48053208d0f8629783e08a4f0e0c7a483891e9605147a385270a6e3a3477283e186520e0c7a483e1071e17843f98ec88fa30e2c7a88f4f08363d341c18f4907123d2c0a28f47085a107c7aa85e3080a082c1c787611d1a0f847724761815a42f4874855c87c30e0c7a4852f00460d0c3b287610e4e1ccc39783e11d921164673420b87063d241c48f4b000232dc2f087991d923b942ae855b0bae173c36292ad20fa18bc85e8f371d1a082c0ba81f914151f3e77287270e5d1f0e2f191b68f2f0954133826b1b311e3e3c7825304ca3d123c7cdb7049a369a3abc631252d1d0e33486670d6246bc96b81248e83127c55780e10afe1bfc76a81ec81c302dc17180e0871b12341c6473789da4b7a397c1f924ad1c4e4d689b31d6a26ba387c2e316b51be627b84ef0ab91bd61178f348de701048c246c987961782348c4ef0b19193e28b917e875700cc8cb83aa8b8f1b443aa87570fa21ef42e3864e8c931b3c05c848d0f11189e12b8e0c8bd71b2c75b4569a0c207ba2b3c053250e40b42d78fc48a5313ac27b861c804b0b740124525834600d459a43fb88ce0fea283d10f1b55104670184111a2d1376807837f1f490e1e1c383851ac108c6035823088af390c208c37d1c81043610b810c875b3e5c7c783531f150c2e28084f30b290c1e6a48f7706fa3dd2112cd27036e34da077c225258a135425384db0d5603bc3589115097e02842c98af3087a0abc092922f00a2016c0a442a980c6046c0574225a58a135425384db0d5603bc0479119044a0aa402590b685532bcc21e82a9055f01ec548916c8553012c07d82f923fa4b92137c1851671089602592c509aa136c35580ef0d6212fc07590b7087a076c28290c083b72bcc21e812500e6463a09fc13f1af23d541298dc28087006c91486f3008506361af87c2826743bc89c831a81df136c35886ad09aa4454962808f097e04cc025805b008a03e40778593024a02ec2af809d013e076c27c84ff09e2140c8768507041e2fcc0c641db802e4a1409d84fb0a0213cc09b8505031b0e6c82541858a0213cc2c64133a22a13540c28245044a04cc88c84a709b61ab4962808f00c6063402880550176076c76c80c0848b13fc278858c83b7157c8f080f7048a2c9488681da848b40448948fd2844b445426a84a7011e06148f081332232136c35692c51606157c0c683ab0692018c02882450b1a13ac27784f109e614840b483fb226a0892122c3490abe2c0c88c84f509fa13fc280816907f6030489a81e5044b1f840ed901110a244a45858f231501076e5928bff18223c6a0c6d203239201541d684eb069906169628c2f00c6052e028814986e20742099d2c5026630bc45e8370826744542c981d081770d241a683ab09ea0dd2051c29d05d2181413740878626028c40f8631050d00868b680fa803f43442ec40018266327c01082af06220c5450080210002091465a8c9f055e0c4c18a89ff045e27f2000c021003e000464f8c87008207bc04381770175021e0108c91000233dc64f82af24ae1c848158c8704fa33640438cdd071233841cf872d003e06b48d9904d19e505161cf91b2810f00041c18cf68043000467b8311062a475c66e8087004104ce64f8c8702de05dc63c80bba0c233ca043c00119ee0c5418891d719ba0dec0308ce0803f000467b8311003e42c48e08cdd00430e0c624401f800233dc64f8c91055e06d400f814b1995007e18a83110041000664f8311062a000400f913f19220abc0d8802195122a1c1688a82803f00041678c9f022e0c5400f81db03ce32441578c49004232d48ea91fb19f6317407d826901b2266a010cc8706220c4c18a82a9164609d491d8cc0803f000464f8c79003e0abc0f08c490042021c133824d238d021e63c801b190e05bc0d681450e261bd4056831506220abc8eb8cdd005206b462e80d90085008600f8c9f18f200046608259062e0c4418a82af0ae606ac0068087196a321c189827516a5007e64f8c7900020c4418a801f1922475c2b981e119ba06ac6248029004202b4660831704b22c5a010c01b190e05bc0d682cf06220c5462e804904ca03640a280211339021e188831304790086387872f0e261bd411282d50085007e63c82cf06220c540c281eb0082091465a82a9049a2c52000cc9f199600841578c91190e0c54000808720ee31e40b7801e810f00841578c91190e1b0409081ad03d207946248c79061647a400d816f19ba) (ReplayFast.packedGroup 6 0xaf4341497587d6208c1cd828d07ea018402f83b124360cac35886df105e26b40558513024a40cc0f781eb22da15fc1678975186a45f424c8d6514891e2e2de862994120fac1fa805f076214ac90d833106561d5c5188b2510461d0c1a4873d079218a44178449223e1e2c3cd850b13591d0e95d80a10e8602ba509c03b06ed144e09d921b0a260492504c53d0c5e0d3238fc57b057606aa289d21b0656415401c834d002e45e495d446d88da379428945bd8a56153a1f5c3f5074a1b741e591b30bb20d2c1a4871f24ee017c90d832b257619848e180a1257616f41f580170002281e3c286c5019a424a3eac21d0fa911be1dc8b9c87eb0fd436e897f08de177a4bfc5a51ec911be36e921b0a6a46cc1a68055206e0e8431792bb00c647442378001208901966bc806487eb0fd40318055069613ac27a897e93ff27fc50c4a01905e2c941dc8ac9078a2d1410b8c4692ff149c2c681d087eb023c4178b250a560efc4bf83f509e604dc4bd8f2287eb25fc047882f164a0e6c1df804b008e016c90d832b22464084500834d07ea16f42478622940314ac2758535000a39424bfc97f011e20bc592839b077e012c023805b24360cac41189751402448c81084970a720fd41a6497f811e20bc592839b077e012c023805b24360cac27a8501069a448c81083f50b7a123c24b862312fd280659283bf098e208c1cd921b0656016c023804b224640844ba849707ea0d24893906300022e2a1fad2bb0b7a0fd48bc84ab1a05208e4238823043620b24ffca25043627f24d6ca1314fe086c526456d8ada15bc36248f591ea0e6a4ceca5f200a299a4cdc4eb23c523d619f83a290a3373c6bf82551b45207e102915724690a061408aba8fe715b42b991088fa738d40e28d4e8fa313b48ee419f833e16ac8844765814a130c8bc876509b51f3e0ae807d207d1e4e2218aee8b7b18bc5e545bb8b7616f47ec45bb9fae16ec7f947658d5610f23afcf931b62104c7cd474d85ea2f122dbc5b717c91cf65398a0b0436290a397c451088629d2396d22125311c9e7bc84071f051c860eb814e8e3f14f431783468e1b1e4c39e46e98c620a2a311cb4b165208645f345798dba4b822a8c465084911e623c84ae87c315cc1f0454f8a9e37740bb8e4a8a9f05f40b78eac8a5b14b40be816f1d6514b672c81771bbd149e02a92dc8a2711b46ec81771c4d14362ca85da88db05f474c446b8d561ae42ef43e1a46a069401a820e8747014c10743a180aa16941e5876e86d718bc21e43258ae6078485d427d85322d4a114c5470c45089e04f8fc482bf0b3c0af81c324e5057e3e98e0b039e35120aec63b1ba504fe77682531b2d019609f8e4e806f0e0c7a4815d007600dc0008cb7024a00f404f806502d63a32032c06507063d240ae803b006e000465b812501563cdc01e8ec902be3b92105c39f0691073607884ae82bb3b941058e8d00ca057492182291c25057e0bb85b9039a14b4286872f03f21c8481586e90e5a057c2a78297044d057603281770b7214b428683891e960e0c7a4870b0e1a1c7c374872f0aa23b248e7815d1e8d08a6032820b1d1a3b940bb85b907063d2419683891e9604dc00b809d1dca0cb4000805f2066339c1b881311d920e7c82b81f9141d082e1c18f49065a0e247a5800102720704105805f2065082e09c902083830dd40988cea82bb0d547a7406587063d241c48f4b00ca3a347a9805f0a6e15fc0208ee5039a057401e8169205a173c8a9852682bb3d4c0328e8d07063d241c48f4b07163d4402f853702d23f14098846d02720cb40008cb7204604920a2c5570c5504c667389ab06e101960ae8d9b00320e247a5838b1ea20e0c7a4813100ca00dc1d181c106e6178423284f51d9245ec7a6834b004e0ca47a380230dda1c941b5406582aa05147a380230416019476483831e920e2c7a8857d007a49547a68ce708d645dc1c7852f1dca40bc8eb81a70592075c709816f16b21c2c0a887f3068501961c48f4b07063d2410583a1071e05147a380230a5e0c94098815d1b3600647a98001196e0e2c7a8802704fa175c772872f0e4a1d7c376834300ca45ec2158465045109f601383891e960e0c7a4820b07420e3c0a28f47004614bc192813102ba366c00c8f53000232dc1c58f511dca1cbc0fc87250e421d7c376902b068601948bd827d085611940ba84030abe3cdc32f85f4845317d4201420b87123d2c0a28f4704160e0c7a485e11d92009c0118325026205746cd80191ea6000465b838b1ea23b9439781f90e4a1c842af86ed205645ec13e846502ea1d342bc907d1e6d082e1c18f490bc23b240138023064a04c40ae8d9b00323d4c1c48f4b000232dc1c58f510b9e3b9439781f90e4a1c84376902b22f609f4232817506de15e479b907d253d05167a983891e960e0c0a28f4882bb3d4c1c48f4b07063d24289815d028a3d1a0e0c03707460dc20aec1c11d1a0e2c7a883891e96000465b8f4f07063d241f084d304521d340ae8f4d085a339c764872706de13d41054727804614bc1c783430f9e1d921b5c72f1dc908a61c48f4b07163d4426983831e921194235846d06d60e8c114436b996e00049268f4d1e9e0e0c7a491b31e8e10b4114803706e6082e276820a8453000465b904683833a341f083891e96000465b838b1ea20e0c7a4881f08b2))) (q (q (ReplayFast.packedGroup 6 0x1c16042860b0e091d9e25186068b630b8c87740598b620162247c8e10ce619f4483405986560cb402c83ae8563466c15887670f16123c7f248498a0613c430e482f8c5e2bca3dbc32b065a16941d747a186560cbc38c478b865e113c229844512ce4aec4a9448f8c0e123c242895c8ed716941d34767a3360ac440b848f102e113c7f24607818e2e92158c80f0c0e251c8cd82b1048a1cf619687d88c0f181c0638943018a239c47f894d05ae1cf21bfc21b11750ac630380c712860314473811509e2004427f832d0ece251c47f804b10d206a423f82d305620dfc7d7888b219216423b3c607018a239c27884ff2336012c4a488690b2223fc2c282d304423c223b2c0592029181e30388b08e7b12047ca46078202253430382e911fd181e28184f10c3a1cf44a3918b0c0e3e6a39ec50309e218744a68ba512860cb42408fb10e7a0dfc7d7473d8d9a1204339857f218a1a5471b87e904c21d6c3ae88fe803f13ac27b8555003d1b8e15190868da327a4314cd1313f114f617787128a771c4c4d98b628a2711542278a6c87eb419c5d0834887d70fac133878e87d70fac6c182511ae50fae12782691c3d0eae5d08f65041d0d6e7ed84b281870d6c8339091014e030c05d9085135614ec840921b065610f418a812522f200e4942435b81762e847b283a2866338e40bb8dda84530a744fe421f8bba177c29a90d883b70be487841079b8e25f2082c3cb0bb5030e29e863b069902ee1f5852b065602ec0ed81070a26030c47a888507562cb2061c5130c52030c1fa852b020a08a410f86d1151508a629581db020a144c31480c307ea1b4459f41058c521b4c2638513020e01540ed80bb07ea0cc41958b2504522cbc442901b08aa1b8c1ad8105133e1dac3b28b2a8a2718a4061810700aa076c05d83f507d614ac198832b043223d45928229121a1cf44248bd308aa406c289835b020a04a43b58bed137e1d963d0804b259645b4265839f0eca1e1239ec90d06560eaa368c4550d4b053c2ff46298186076c05d83eb0d490f0682380fc8187041c1e0839f079201841d8805503b602ec1fa83eb066218a45928a490f1608a44178bd308aa1b441ad8105186a1dac39e80c30f421e1426587659a020e0462746e382521b4236bc0cd18711b4636b854708aa3082314c10707820f2403083b103b602ec1f5833106562c943c58823045220bc5e9845518420d6c61a876b22da44d407e87a108fa132a082c625045230841ad810525550f060ed80bb0c522c941e08a488c53076c05d83f507d62c943c582291fad134e1de8a4e820f0d2c29e8f65069249dc0ed80bb07d614ac90d83310656134c314882f164a28043528bd30a2611542a6810706b61d9c3bb86d1165e305c5ef46d1843246e459346a597f20864598462989ea13ac37188f489a7076c05d83eb06622c945248a030f1628fc11486d10b3a0eec60b87770f6e16fc2c08a4c83b7076c1e5834b0a7a13d41a480a124ee0f34030805f12fe0fd490d832b09a6176435886290f09134e02f85d50002028436287852066424c503905283b725fc05d83f50a560cac2ed85df0d621b840ed80550742018c01991d1218a45bc4798909105a0efc79141db92fe0fd42ef86e101760fac295833103b6273c2ed920f1ca1076e5238a031496293451e8a3f08aa0ee460b87770f36142a05dc3f503b602ec4bf84d1879a1a9205dc1db24360cac3b28223042e225405d83a50792413c1a4834b09ea14f426940bb8eca088c1f58217112a14ac47a81db065602ec1a4834b09d613d426840bb8eca088c1f58217112a14ac47a81db065602ea3b2c52b07d623d40ed832b104626b41d5c3c9017730bc1d59123065640841e4805513e61ab43588765206602ea4d6c8230a560fac47a81db24360cac1a4834b1eca13ac27a853d0dc71344269c58d0002018402f909d09ea02848bc9033002e0dbc50384d30fb1134626d86b10b1a134403187652245134602d852703a1076e26881db0dc525d616b90ee8dc725fc1fa85df07960d2c1a480a124ee017c90d832b000240cc29e832b213a45e4503801689a320bc19883eb164a0efc371878b02561b6c22a84d10f3e1da41ac478ba19629f2371c6db0256088c10b8b510a2711542a68c2083b7076c1f586e283b70fd428981db24ee1d0e02a83cb00c5076e1fa85130d620cac0ed85db00be0f2c1a4834b01421e1427a8629a06645b41b785bd895e1f620edc52b07d60fd428985d500c601541a4832b231e16f41fa85130baa018c02a834924ca42dc35886ab2436076c05745bd8f9e0a92289d01d00b61ac4355921b0656144c1d09277069202842ac801722f24272289c05b0d621aac195803323a245bc27d834d0f0a11c484e43f587d60cac2af853523664a7c4bf834d0aba01541d083cb09e6407c35883f5254e418a1fac05500c50fae28983eb12f6147428c83f50a6a0d34030805f073607bc0508a248a270fac1fa806100be486c19585bd026e0e6c3c586b10c5202ac2898125241e07c48b68b6105fd18a62de813714120fac1fa806100be14ac90d832b0c521d0c1a4834d073e13ac27a858d22aa1eea3c5c5bd141243ec33045bd8b7a1e2c4ba83eb10460e6c50483f500be0e9490d832b015619844d68a258002144a4d6c06100be07bc0f580010d8a049481985ed0ada) (ReplayFast.packedGroup 6 0x108c2ce8fdd081a36f22cec83b12820ccc498805921d617fa23fc32b065e02ac21d80ad0a06005427884f90ab6157482b865d054605e412088b112822a5449843b780c216c21c7c38f076e16747f286070a0613c427f84f90096018443780ef08fe21ca305c0950845167645483b7071e03d4723859d04ca36f22cec3b7071e03d407c8e470a0600542788db304d6097c1298fad1ed63d0425c86168a7b140c27884050c3a05e21dbc38f09e213fc19685b10c2615fc29e8f9301ee16540ed80e108fa24b447186cf21de1f9c3d190e7124a129c2c183b68a7b038445482e912590e3e196832f071e14f4210859d0c26182c2cc8f928c170cbc21084f109fe0cb42c682ff0cfa171688a84ae8b3b0cac196859d00c2128488a83a9101a16644968921123243e4494453d871e005404b83b6871f140c196838f0a7a47e4309453d89e2140c305861a8a7714f429d438f8b8a140c278838f0c2d184e7f48fc90706356a1c7ce470dc60e3a305c061011e16722e2c32d083e16c42ce806109a916c67f28fc90702356a2cec32b065a01841d4898b1fa5160e28184f10a17185c8c6861c88bb1ffc46088b51172117430944d99ef602b46de44b985460902236c01524a1116e18b80e0887320fc1998836876f05e448e438f865e3f741968fc91152140c00a88c904823d3c12a8253045e3fac6de89ad1092116c20f8fe486b313c400242b18d661aa43324179865e43947f5410388da05e207fc47f0ef1038648b80e110160edc1c78103087203fc25288ff0c16229207fc0ff06560d6447d905705610d6648383b706b212e4443448f81ee10921c7c38f12160384405847d0902222a1dbc38f06560cb41d883a91309040e07f857f02060eda158c581121d040e15884d901fe15fc1c7890b0d9a040c1ac801109fe0cb419784a90b0e19f4430848f03561e740f887b5059e1a4a26cc0ff01c2202c1ac8887065a10e425289070b02243c1d088fb097349c4247443981fe15fc1dbc73d056303fc070880b0096161c43040ff876e243c1c780ff076212244c240ff871e242c24a83b7121e1b34070880b02060d6444384390c0e241c247879b0f3a1ddc3da915d0d2a23ec16787b711ee045407f82b089130cac196876a88730e3c21c845909520384405848f012a1222247c38f1216142c43488f689130e3c48584950d9a040c197879d0f6a3ae43474439920e0e3c48584950d9a040c47b886909961e743da8695065e0cb433e891311c10ede1db85b506b220921dbc5b5048a0e3c485848908fa10e41ac88870b3a1b34070880b020617143dc87b5076e1a3c04a8700891316d41c7890b01c2202c1ac88870c0e241c24082450e7a012c43082151e5d10e6195832d07620ef41d488fa871f03844058767120e0e3c2df88fb06be10e21c7c0e110160e3c253890f048a16041dbc8ff0a0613c4197861d1fed0e3e1c7919b121e09142c080e110161d9c4838489065a40241af83c911f50e3e070880b0ece241c244832b065a13648a086ad121e09141d38581200223ec80583912011040e196832f0cea123a070c103048a445408182450656415c070410386560e3c070810320ae243a070c90b02521b3424f8359110e0cb419788fb130a133c3cd879d0eee41ac3da915d22b6241c33e88e101c20e0c2d84103871e242c09486cd093e0354196832f0b02040c3ce87b50b62238433e84af1fdd0e3e195832d065e0edc17188e10cfa160c483849f06b2221c1c7835f09721e543be89b722b90ede1db9115121d17ae1958fb88b7f0cac19685a5078e0e9a1dbc32b065a0edc2c1c8fb07920ea21dbc359110e16042ce86cb093e0cb419790f9076e241c33e88e10bd61f9c3f2877f0f7a305c2df88f706aa3fa21acc8a500b223ec34f890b06b20ee447b435986b2202c197832d0b0619f448380b9122e19cc34f890b0d9a0bd4094870511fe12346cf905f01021c0630089b48d3f1a7c2d392a88d3f0d64197832d0b0619f4483880b122e0bd402c88fb21f2243a2c1c3591016245c17a84f1002213fc17f85830d3e218481281a9220a163c6f190188d3f245c34f8245121e16047cc458386b2238448b880b00b2242c4c2870088c3203c4b3881a887323ec195832d065e252447b4359922e0d641228439120e245c1ac890f00b223ec196858106be3f3a21cc91706b210e488c80590ece0f3a1acc43900a6442c47091190762016447d832d065e169c954890b11ee1254434850b0f3e1e6c3b487912256241c39a86b306b20ccc57989028873016447d84f1002213fc196832f10c2245c21c85a7220a4aa40d4859521da242c4c2867d0b0e26fc24a86cd120e0b3c230443990c2245c487858300b223ec27884ff0b1e0cb41978439133e19f4483835f1e39267e4308439122e243c365859b11c20b841db9211211a1ee448387b50c0e11f44cf49bf90c2004427f832d065e28044df8e3b1f4206bc4fe8ed2937f0cb419781c305c2396c4df88e09403218400884ff065a0cbc7628f1d13fb06a44dfc67d06be241a4d9c7970f1d09fe13f8fc4935b0cb419788e30cfa24824cfc58321dd259e4b5848312c5203e407848d09322572407c8170902204a248c491093a12644a34491901e124440b49499f6e0ccc38c890292270b74452488b8c0e241a434c32f08aa112448992bb1205)) (q (ReplayFast.packedGroup 6 0x4a405c8d9f099e02043ce89b50f6a180413a40a385de0b9c460406b88b20354257402b8f4201ac0158503002a13c4051846d128205444a5861d028e05e40bf826b06450c76224891c82a300ac0518bf51239028e28184f102a218fc05181b98c2e26d2051c15101ee028c408844d1019028e035815101020b3c23e80e1053a1b54093831d0eaa1d6439c8703014608c4136896282a306e405681508463049c05c80de82a306e4146850309e226d430b8231218e054416780e104da253c4b188d517361cec3a8875d086a2574253881282a301ac0dc89b50c02140c27886170462431c14682cf01c20c9c19a815112b10cd623e921504ea1f8c3f4873f0eb62e6c21a8953094e2042193c47d11ba485413a88d90fd2129c3ad8435100509d633986cf0d2509b6196832f0cfa129417f4231936a140c2788617002a12e20dcc06b0a060054196832f04da06e412082430cfa08c44ab86310dc6107c8c884ae846309d40058231064e0cac7b9825f1b7108c6197842d04623914197825f1b7509d61978275066a10b47f1433586563f0a13ac32b04ea0c9c1308f72864f0cac71f4275865e10b411882611c8908c61978f78837301ac195832f04ea08c40bf841f064609840dc432386560cbc7ae842d1ead09d60358957218e2344070828f1e6d09b6035850309e203dc25384a5136a185c300826d046225644a9894f0dc62344070828f242909b62818015028d08c6195832f02f205fc12f81b99e7210b479d417f86560cbc70c842d1c2905e6195832f1b4210b46ce406b80d605e43d088b282f3140c00a8151048222a42268449063e22e4151863123210546195832f1e9a10b47a3406b8a060054278800b0c2e01ac0a3c6e3048101ae28184f1065e185c41788b300d610b47a6406b86563d1a015c40500230054197801124a21f82008c4051091002670280091a6a07147604009835e06e46a040038012000c0d684f109fe3c440e385951fd100260048e468017107c2364009800606b48764007818a0b12001c359076e0e3c191832b065a0cbc7de8fc91fba391c0a3840502fe000c1ec83db000e356c00583630011002e28185150a2e3fa48fc8fea8013006c09783df029a0cf48c14007828e0cbc7ee800307b205e41db8e4702fe04bc1968fc9071e0c8c19580111fd202a405685150aca10ec7bd826d0e0e1c2c21c400382f20edc7238147080a0054193838f1c8e001c7f48179076e051c0bf832306563ef41968fc9065e3f740018565080a005400580290461000e2b285150012000c1ee814d0b621c2c19a86e706d1001e0bc83b71c8e051c0bf832f1fba0cb47e4832b1f7a09d40088d5b003600ac26f84e309ce053438581510f060fa40038361068500ae72383b7028e05e40088d5b003600ac0bf812f065e3f741968fc906563ef41c78323001601ac1ee8f4f24623fac28b814d0e161b9c383833506d1004600880f5009a02b40f48f7b1e22116c7c94275876e05e40158e47028e05fc202832f1fba0cb47e4832b1f7a0e3c00a832306760f5c13a800b064f006c118d1c51ab500ae1968fc9002200ac014823084eb0cb47e480110646137c2b583df04633b5c6ad80f503c20132005c12f04620cdc199800b0dca1e1c3858274846304bc1b482310ee61dc419d87150e6609d627083e88463002c3b9836882f30e3c1db832b1f7a0cb47e4832f1fba391c0a3817f17de08c40bc426d86563ef419a83390a5e24d4754805921d508c6202850309e20c8c197861b23f220bc13688b306720f542d8417f880a14f423680ad1f2609647bd41479c8e0c9c0a3824904a613620a3c1471fd60c9c72383b7071e05fc28a8fe90462107c4584231865e3f74035812f17de36f48ca832f1fba01ac2f4832d1f920cac7de801109fe0c8c398878304660f94153833b0dca00ac0148ed71ab607840d4417f865e3f74193806b0bd2391c097832d1f920cac7de838f064605fc5f7814d0e161e0c90383e506720cec1b3870682ff051c7f583b70a0613c420f861c828f0cbc7ee8327045a391c1968fc906563ef41c784f1064613e428b825507ce36f40568f7b0462051c0bf8d550ec23f9a118c32f1fba17a411684f109f21c2c38887310f5a08c48fb82751fce1d8475443df825e11fa193ce47065e3f741968fc906563ef41c783231e9e0f7c7f583e7064e098426c432786460e3c1958fbd065a3f241978fdd1c8e3d3c1ef8feb07ce178c28b812f0a06005412082430dd60a9c4598339064e117476b447f803600a48a6445d8a063d3c00a824305663e4c30384d8887316740a343e78bc6145c097801d0f7e01a438587150f060f941f3833906761bc41b3c3670dc90f7e1db847f1b7a391c5f7838f0a060054278832b065e090412186eb19520f7c12f82a31ef50f7e197832d0cfa0a9c3008fdd1f920cac7de832310aa22d445983df06720ccc45685b11fd210e47c982f903d230bc22e4439865e3f74034832d1f9210e42888fe70cba3dec303c45b1e2110e6097903d064e10e46ad45b1825e14542b29183029911fe00a832d083e48c48e286128873078476b43b79c8e0e3c27884f908fe3dec1db855b0aba20bc19590571f7a10e42cec17b1e210ede196859d1fce0d4c1db8fd28b3b0cac7de447f9fca0e3c195832f015a108c23f8fbd06560cbc055843b015a) (ReplayFast.packedGroup 6 0x2e00880d7124a1e8401b832b00b2415c49c83330016262c03085ea81af016400887a1006e112407080d901ae0ec4244898a81b322a414d883281af11f407086db0256133c3d3875b1152469c49640598f42004457e803700160164224892901c2036406b822310650366195832d07620ef41d4891881af11f445d83090b320cd406c4059802213c427c8965124a156c422832b20f6088c0704011a22a1e8401b8059048a0044226896d12e2160406b40118f4200dc02c81b9080a002c0a3804108fa24a449680110b0203d4070414780b21e8401b8147094206e60dc892b088e24720dcc44d2445051e4b0844d124103d609386d91be90166191800a806f0384005804108fa22cc18e895300b200dc4ab80f5102209b44ac40f58a0613c407a81b880b30c740058953116611f42818015065a0cbc4ac82e900b224d419388d1218e090c33e894f066a204425681470772247a19ac0f50dc50c9e02c8935051e247c1dc8d64863b22cc005831d06470184047431d92ae002c020847d12b209b440884a702fd09b61748605053a1b54196832f024e170c5e080b1017219b423d894e8497044c05740d991520a3c4644037928211444ab402b88860c72005c3590496002c01b80d9085600ac11684f109fe0cb4197892515fa1e2c4a390c711b2165445c822f11da19f4257809503b5092e005803701b210ac015844308922bf448e824b045a431c46484af08b226b411788a8849708b486388c909e213fc04a85951152076c11788e282a30d5c7df40d98016445412280378656035c06c8383006e10b46a940d986560cb419780d881af0cac1978fe1085a3f0201bc32f1ab1002e3d0800a80232474253880c80170cb419780371282035c4a9800b10221d9c4a780110b7e24d41af8fc7080e160c7e8401192b20cbc4aa824506d1002e06b8953006e054488a894109e213fc00580110b1a3cfa008c0111281002e197833d1a9a356400584091a21035e01b894100d7113c48f4037806e01ac57e82cf094e1284408894f12b20cb488a8955048a43e40e883c9126901ae01b8959059e01ac4a984a70dbe12844088367129d01ae015803701c204ac4ac82cf045a0cbc459826d129e01ac300824b04ae10948d380f70eb220443818e6880d7253c4ac9215218e0a3c468403792b201ac01b881112ae140c27888b30c2e0bd43028f9a80d700dc408802b08fa03844ac822d116601ac86388d080d71b3c177832d065e08bc14788e9086a19f43ac8753129e1c0c3da86730462095c3494037805611f425384a512b2254c4a788b301c20cb41748059126a0ed41af8d65049238c2015c50309e200ac3d0806b01ae204401b838f006e0cbc191809508490c8e4ac841f0c0222cc252894f0dc6038446882e9066900de01b895901c20ba4459417f8676255a01bc94112b2140c278803712ae18543018f9a806f03840bf80370ece1b7c4a7835f13e624d20bfc32d1f1900de4a0895908fa140c00a84f1065a0cbc4a984a90256016433e8735126a19b41da8d330c3a090c01b833c82f325ac221894c81af00ac3d0806b01ae0cb4197832702f2101422184a912d619f41bf88ec82f300ac193817906c625320bcc02b0f4201ac06b83370a0613c41c7802b00d61e8406b8327066e05e4460809501f6038406282d7114105e6281801502f2090404a86e282f305fc0bc8267083e0c8a1c7c09503710dfe16b80e086c31e2c221892486870c744a34337902e112440640d781ae0cdc4a6844512590cde06b8337088e113448e433781ae140c2788337129618541a18cc706c10cde19380d7065a0cbc19b84b10cfa038416b8806866f445419b436381c20ba445843378ece0dfc36f8245066e27cc1b1437f9286111449043698b02160c7fb4363865e0d7c498893b07a616047f04337865a0cbc19b85810aea3f1a19bc32b065a0cbc19b40d7894e035a19bd007085a3fe206bc81b064e038417487fe80d701ac06b844d066e24b417a88a8866f0cdc06bc06b0f42277c06b895886772fd448f40d78c7e44544aa82450b02247c91e85471fe501ae3d0802b00d60cec4ab86df01ae25042508959129e0d8c1b3c9f3126a43e488a895486c70bd445940d781aa035c0a8c15101c1035e202801501ae025c6d84361865e3f8a1a1c32b080e10b47e1433d865e35642038d6282f305e4132817e86770cdc051c0a301c10cde0158326866b0a3c19a406b8f4200ac0358339064e0354196832f0676038416a833711cd0cee06a832d065e110c07082d5066e23b219cc9410f16247a19bc67d0955035e19784091f2101ae3d0847d065a0cbc03580d712a6253c094867d11d2256433a914b0d9a0b8c5b7874501021f744da86010d25035e035802b066e035c1978339085a356219cc32b1aa5035e195832d065e0c9c06b80d99f8e10b47db40d781b20cac06b842d0672107c6dc4339885a10141958e3f1f86099c0e7801b0f85035e202832b065e0ce420f8fbb01ae04a425d842f08620cec36682f505ee00a41978e4519ca3f8c00d86850c9e46dc38584e70dce0e541b4433b865e39147f182670036145c307864e867303641978dba864f0cac1978326866f0cac196832f12ba19f4476896b05c60c9e7c8842d1f150546177895880b30164447832b065a0e841d4895507620dfa0a3c2ef0db6))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbbc42e8905091a0f1c0f58147120a028c09c83dd23a20f947588e83043224341d0835f11f10f9627985010b8a16321eec1391d5d0f1e177885d027604dc9004365918a0bbc4004291905a0bbc3fb401b81460a4400d815706ca2072148c13d02760b1406282c70cda0f6c0a380a3026e231442b88d31052200410b8127091a0f7200dc139026e376c09e8e8b027639d416280c5058e19b40a382a700360d941e3829104a63a440568d8686cb04f409d82c5018a051c41688410fee1b3c093836487bb19241ec913c878f04f409d82c5018a1ff40018139027604f416280c5022a0b1c35a866d028e028c28284f30a0213ec1ee8ea7093e3a8c1ef89050b1a12bc94a8e9f06be23e41e3876e87bf085c093913c87bb04e409b82a7028e04f409d82c70cda0b140628e751d16376c900801b8146497c42e881d10da1fe414a848d024e1924136913b0036095428b8e810e350f6e09e813902760b1c16286b31b010f662bf804103e50c66146831887af0a5486788d681471a7405143d5a19e20a21cac13d0272433a1c6c0a11a1d0dfe2e08e07242d0d9e16b88588443217448a82e111bd037e28284f30a15028e1ea80a3109e0d9c44a8585110a088428084f30b22037c09e8137209203cc6ca8e0b1dd6094c43f4367872a0d9c051884f026e04ec1bf8893079a0c2c55b437f87ae0d9c1c6888506fe22ea1ebc3950146213c09b813b061639321cac36701be0e340518885209203e48cd889307ae0e546b243d781be028c82480f923360dfc44943678006037c1c680a3109e2214282813709e6140427d813b07620f5482480f92282224c09583b511120e8494a889b0616051c2c384951dbe39b444181af06cd0f56051830b0146213c09b813b1825037e1c680a3109e04dc09d80df1d8a0f540d78ada87ab04dc09d83b7890e38ea1c7c13702760e3c1d481b39a3606cc6f743a9835e0714697438f826e04ec8b3438d8146213c44282e510fd037e18580a3910a04dc09d80a30ff6049c06f889b0d9e0bbc0f58365008222440a3874111050d9609b813b03da07ac2bf80410719037e051889b0ff621fc17f80df028e224206ed06b0ea60c62051c0dd071e224c0518364871f0d941bfc49511350d961b2888301ba22141b082cf113621fc367838f00961d0c59c88890afe25d43f487d70eb622443ae8a9d11250d9e33a913c86c70f0c6b240dd86c6221444d837f0ff6049c177887f06ce1d643a887030e8a037c448814711060bfc8a580dd067b020412b833c81bf221409383670ea61ed43ac876d0e061d5439f838f05de04e405c848d0ce609d485780df08be226412b83d10eae4aec4408b9b1119037644282ef024e02dc06e80411db10e5643f838f910a04e414e828f11321d5c440437f809609ba1b1c36311290da602581ea86c7226c30088850a0a13cc43f86170c3a0ba41b188930dbe46343fd812706ce1d4c3da82751122128426b4275891a09d21b1c885113621fc174860102560d8c3fd8365110619d41b387530f6a125484f4367910a0ba409e81390f9a0a3414790cf11010d9609e813b05f2001a1b1c885113621fc1748ffc86c3012c76c4359827239ea1a1c18503d90cf609e81370f1e38f219dc30b1825051e0688146867313cc282861c866f3dec7bc84091b5500be0178062866b000c00b912311790cbe25380fc865b1a6434d8696865708d4166432785920b142bd8bf2864717342ea85ec863b435465842e382e640ea158c62d0a8509b63679213063509161228951088a2512122c44f089224fa118cf0f1ad23c4a0dcc0030cf619fc951417f84aa46da0bcc2e316e1051e09e813b0d020b3207ac0f505d20b9c4ec40f5972a0bbc4d340e18a32163206cc59f1581025e36d809681af1b3426640a388fa466a005c3b501fd000e0058002812f335472b406b85d20a743ae40598b3e2a5a01bc217178500ae1508dc6802b1b841e685dc80230d94372400b8f42002c1978011005600dc8c5881700b210842118601010222e44b582f5002a11844ae806b0e061f9c13a80e080d708c407040158056002c01b918b00b225ac008881711720bd41978423010210843008503002a0cb433e88ed0486431c46c822f22961d2439c922b0522211202cc011002a00ac00580372316251c4b5849100b100de005850309e20cbc01b8617084100ae2638afd00d61124008880d014601ac224800b065e025c015842108461804040892d090604a4366926a805700ac03540978252035c04b86db01c1035e0358443098e002c196832f0842250c33e847311ce05e415882a301c222c48d188cc812f01ac224800b0a0613c4197861d0846035c04b84991259035e03584491241025e0408601065a0cbc33e8ba508e6489c058866d218e343437f87030e8a1f9c34988c111e2430c46e406b8022002c196832f102201ac4a084210846180404088b3012e254c09480d712b2126436682f524d6253c33e88e9244e2dbc863822f11a1035e035894115fa025e197800b0842140c278918b0c2d01ae00888110016140c278832d065e1014035895309ae03848c586c70d52049c4ab847312b218544a782ef093a180c562926a80b3025c005832f1b7e10247ef401180b20044005918b0672002c8c583610016462c008834280b3004401bc1b902fd0046005832f0c15) (ReplayFast.packedGroup 6 0xcea007c01b001e00dc43e8007059e125445d885c801f003c280804b0e860dcc4eb809b079a128c021409b8a02012c3a1800f16720dcc00382f90afe275c23e82cf013625a445b88eb12120a6c3678132813711f43a18007059e028c45d88df122a23e433a80ff0d9a1a5448287e7094a1e8c47e88f3089e132a00dc5010762006c01b804b215a4b2c59c85270762026c9249260813715fc00382cf008625a44848937031a256a021c0070a0a004c09b91411c36037c07b84012136363c2088bf71e3100de88a88708037006c28284f30a0213ec1df8820803704f409c801b02ba131c06a8007059e012c06280b51672423c36d857f0eaa1d4c38e87b5006e236c24a8974806f028c09e8137027204ec0ab82951ce639dc6ea8d2b03060624117804280370ec401b809b00364b2c062812b076a24f446588ab234624ca00dc0a3027a04e442b8157003639da04dc037098e001c16780a301c6423c3aa873f016a21ac42b815701360a5478f40b5876202ec0034037898e0ec400382cf006e038c095908f0eb21e8c05a80bb85f24b2c05d40b5898e21f442c80b501ae051c240886c806f00dc071c85d018b0ec496580c4806f131c1d88007059e423c36d87530f6a00dc26480b500964b2c59c857f12ea301201bc007059e028c09e8139006e11f4071804b24ca42dc07e80ad0509038e24a887c816b04f409c815d10d621c428284f30a0213ec22580b4818b0ed447c40bb91d60ed447240b79a5a06dc68b40b38146085c10c890c803708bc42940078146006c0598187000e06b409d830b016e3b4a059c0b3003606b405181370276237c109830b1d8902de09d81370036001c05181871bde071c2bf8ec4816702cc09e813b058a031400d81ad209102ce003838f0035001e059801b035a04f409d82ed05ee088400388088167006c09e813b122a02cc16982eb11de001c40c40b38036028c48a821302762134059815711b60f6c8af88ee8167006c051891504260d62041c2d10105026646d809910021fa43ad9146813320044618275028e234a041c28f0de9006e00d80830132245442e88df01660b7445140b39db220b41ae80a303ee04e477f8219121a0e8447c80b30176018474e83911d4102ce0518137027607e40b78dee8133006c05180b3042e026476c804b24c63bfa04cc0a30166085c00d8505027a04dc2798501027213ec09d887d10b202643678e7b193a37f475d815703fa05c442b831b02ba1d4443591a50c4a02d63ab887a8167006c426881d10563b6402086cf026e012c3fb81270e8102661b3885c8107006c041809901c602cc05b80b5026e003c280813b03da3c041b991130309038e04c80830036217443e87f910b20b5c09e8139014620741af815710ae0574435925f026e13cc27d80e30ab63b6a071c0030a0a004c279850109f61b841e6886322e6219c200929510da0f4c7cf40998036028c04c925f10ba21f440e885910e21b3c16b84b70256423c3ac875101460c3c09e8139027639ec75d8ee302ae07f40fd82ab10ae4694088862110b5026600d8099016f0d84931409981060264059c36110110266041809906c2206204cc083016a1b3c05987530f6a026476c804b092a205205ac0a3042e3b6402587f6816704f409c831b211e0a341eb884281331b3c041801b026e04ec04c92010d29026609b813b0cea0da440240838036028c09680d524c6026418c83430252042c05b80b50166237c41587f511d60d9410b84990eaa1d643a887530e721c0c39487b501c61a8c338866f040207fc0ab815b02b2063c46187250e460e5437684e9051a227c0a18609010609c2071c6cf014604f409b813b07be1a4c2bf860103e601040718081067904a600d80d524c6026418c834302720a443a587590fce0d9446f89090cea452c366812909321a4c1e388a31ade1814462875712210f1e12b88a286cb028c09b813b0d9e049c8a382171db207b44158843008215fc8c042918e06006c06a926301320c641a1813702760a444848fff23090a463818343027a04dc09d8365228e1d4c3da829111d612648c28d0d008202040f9857f22a2180419ec89f0f2e0cf470842918e060a441b2c0a3042e3b6437988428523127c14843438146497c42e885910e21b3c8a38675016e12643ac87510ea61c0c3a287b51a1a0d948a543198132006c06a926301460c6492f885d10b21b3c8a386750ea21d141a190a486cb1a4c12b885286872074051830f027a04e41a1887906be055c0fe885702ba21ac25d86250e110d7e051925f06b10d0e40e80a324be04e473d80a30272055c3ab88568633445409b813b06850a468a387530f6a1b3c05b8137027625d41ec87888133006c06a926310fa23bc04c80b7122a21340518217026e04ec18c829112d10c6604c884d0146245410b9115016e245409b84f30a0204ec4b786d90f1201042c681f285231b6c7ff8788813302dc23e829111b6026424b89688133245404c893d0792135204cc127109a028c10b92d90146013c2cf830f027a04e48ad84bd0f0202643ad831905090a4648a884d0146085c09c91f08037006c42683db11b604f409d82c5018a20640518157122a085c09c8e7b05ce22fa00dc13d02760b14062801b0522202417487fc8523028c09e813b058a031400d829107b60d940ab8147026e)) (q (ReplayFast.packedGroup 6 0x1aec2608c95191e41e4830842519ea19840bb847e84ab095c67e82470932317c116840f08b9093e65b91cd1911091e12780ad18be095412b84c50102118422d834123661094123842d19fe09ac63e424784ae095423084090986301c26184bf185a13146128251059e091c1bc83b91aca2f8a1a0c2570d5e1aec33083410702116e12b8d0904d632021c0c4bf09862e4a1a0c2570702094412786c3024612246288c8884af322c22d868d19ea05cc12b837919e247fc24a8c4b19d233b423384eb0a3e41fc67c8cdb16b231841a04467845a32dc12b8c4b08b633d424a868d02e614441a78ca90c7e154c3d987152486328222dc46d049d095e25c825184a2095c22d82651999116e1bc8cf1169a317a128c25118f5095e128845b190a335c132825718d1116e22d825118ee09ac256445b84a2099c1348c5504af02b4127425586f233c41e891ff24661242128c4bb20c21a241348ccc849f091c661422d848e08b4128824f049a095c12a8c7320c21a2212bcc69190a12c43434255a1f602b462a422d84aa30ec12a8253010208b41bc8cf1096e33d412b845b23fe1a342338c7f081248e41aa849c84af095412b84bba1f633f225bd061010208b425b44b986f233c425f84c101f212ba12ac4ad04aa317a25bc45b08db197428d86f90c2d0956123846d04aa02b48308c7289634184642425584aa0de46789237048e48b2236c37919e248dc1238687015a11b466444ad98b6091c0568cbe89471cbc53c4247848e4184146811f048e1a1c057424789460a3435d811f048e0a1c2f9837919e212b420f80ae848f0a3408f8247015d12b635786bb0c320fdc33444a398f6098467e4247851a0de467887b1246e1adc637824718ed1276216834123a646f20ccc19905fd12668308686892b1a2c6264341885a0d02240caa91556120455844918982130c22d907908c2318a1cbccdf072e324a246c3490a85122667a817702e631b2243c2a1177911fe25f84c3063a29b2231c01d223510be2268c2c853b04ac225862505390e4e2168391085e0e4c3d5846288e71124584446d84aa31ca233ccb904a63202230cd0504d631fa22dc38118d2315412a8c588703333c65d825319090de61c0837919bd0e06904845a86f30e041bc8c4b00c2338a22fc5e30bca1176674921d196d116e26084c520e633e41c58c4a88b31254184437f854215241bf4447990e33440b98c7485af0b5c82e4439892a359221ac52b216510ae28d865d19511086051813d026e04e4210842b03f2376474d82551d1110c61c58f1687ab04f409c83d4885704f409b813b1d8e37b412a8ece8037006c0594421827a04dc77e8dfb04aa3b82125c5c9012a092a05cc48d01710ed64a283b5125d10466cb8d8904aa35c21fdc11725250fde28d861c87e72ddc5bd844316e900f601e857d034d0fae71e82571c210fa60228200817302e484587af08690f9e295903121090f9627d84f30ab90f7e15e82fe87bb1abc3568155190e049404f8201248e05b21edd0690cf90f6635c86ad0cc50f5e29c928e87a70fcc2f9807e853b0a7476e91a68007000c2bc43c7800645ba00fc003003d0e760018baa828b000c0a242af80060aba1cac003257d0e3e001861086e7000c960436980064a521b3c0030cf10d9600192c886c3000c96b4021800600821afc00325090d76001862a86b3000c95143438006449219ec00318c90cee0018c22865b000c819432b8006491218cc00322d90c3e0018a2685bb000c8c742ab800644d2153c003229d0a46001901684eb000c85442718006448a060c003018108c600190d0845f000c3f7422b800641c2110c00320450806001902083ff000c2cb40178006005a0fec0030a11063e177843522720cb20c3c5f908ce100a09ac003207215ec3084043808602ce09b8139020604d405680b2826b04dc09c8103015a3612021c137027217fc00d80df014604f40218157026a04f409b8e091bf232947064135803a05cc77481351e65010e051813d026e04e409d8dd51d0a39dc7398e87003a179403391cb0c82010c3e3818724e9006e04080df027a04dc00d8d0b02e605363138df881bf04dc09c8099020502ce6b881731b2502662798505000e185c04d861d080a0a3430080a3054602b4059814d02ae026444e88db118a037c46b921511a6051c25282fd00964b6a059c0a3042e02cc462414d800e0b3c09e8137027204ec7398e771baa3a146c28067003a1444129808b114622fc37b86fb0d9e1cc4388831b0bce05343a981bb243d02ce0518217018602cc1c69057222a240447c890901b223ca0bfc01d008502664628007059e0bfc1538098808717940bf401b827a04dc09c801b1bd2094c747401b827a04dc09c826b1bad003e00781ad00860ec40038501031e1b7400d80f9061640dc834823083f71ad42ef418f89e613ec2ae800f035a010c1d8830b0bb5063609e81390dd10626059882282b70b3c1f540d9889203620acd25d000d050e064832a826717e41fd412d81962e9a094d25f014504461dc839c821730a460040ff851a438a071c5a925a9035e2bb83f681ab04f43c6405988920162062c2d11d6902ee093822a816b141400990b50fc2246a021c00f003601840d6830b0085026e28284f30cba185a021c137027600de75f8e028037003c0d681370276) (ReplayFast.packedGroup 6 0x458c7c28bf300c23e8489384f51f4a0d2c7ce839104c513e6084927a89e3013c274c1c51a99098e87f8a3e8347098c71e416d97e600c427a816d034508a611484e7809e38b2114c04f029b06bc768404f8362070c6f88007009e15cc93d814d23e6146418b414d809e15cc8b1814d0392070c86b822923e50c9e0d68592862f47d4333851f06b908a628c851f1a4a190c694404f835a00f40e5814d062e070c0af8c8304523e145f9857b009e49ec50183a10dba445451f80bf052244043178a2914860364836416d800e005c0b680c9046a0c9a114c1751e6244446f3404f809e05360a681c30362072c0e48ded1c52458c68c404fa4f60a5c027871704520f345c980611a461f4a114c7f10c721aac0d6833f24f64a842ae85de822301c400b404f835a49ec027816909d613d429b850c809f435c02782291405013e93d83cd220241b42959057052e435c1098a3f0b3e013c83786d308aa18940884181829a05ec0ba81811bb6444471c414d9c4206bc0e381c51d963dbc8b18d46827f04fc0a644e38b364142270c25f04c6383226fc201015d13668b5849c89a7380c69f81cf1e05133e0908062899b1aac35c85dc899307bc15c81f4827f09ac09f447788ee1322265cef306a23bda264cd391df5009e013831e803b0e3c00e44c59dee38940b78e968987286c50e83b9144513067118ef502de3a5225fcaf71e4112b60ba817b1bc100de3e2803688df093c12043bb877627521e2c4ad078a0eec23743c5895a2e241e28b86897b1d5c22d855d0a6604620c1c29502ae060a244cb0715da2bd454c8b0f01b22afa1b3c489154101a61b3806889770c440dc80be804f12ec013402b9562261c54f8aab0056278a25dc455089a2e5a15ec2bd017512e61968068896f0c4417f44b590a209ac1298f62853b2bac5768ae5159e0a7457344b189623bbc1328d8a896309641248ee2895b2df45b983bd16f5128e031926500fe0b7224ecb0515d62b942258ae68933033424ac0c9002d12464d48ac308aa265a244caab08922a9a23fcb7f06a235f2236d111198a434a233cfed1fa50abe06382ae86fb34f4787837d1e19118e7b2901088c33c3c8138f1688bf0f2c81b445d863202ec028805b055603f222dc313013e02ea220c00d019e410c23d442da4b20b1a1f5c05301750c864d983eb1aed060e0c1895f0641103e207842d14ae4b54269442d878a0eec96a8a60881f296453b83b925aa298a205c365168d10260ce80cd228a40b2203c51912f50fce05080ae81cf095c07380ba87c7050470443d79b7e36ec2058dc28503017c04f82a3218e02ec196808705020c64069c03901a5029e31d80a723fa1f3c00b82dd019a02ea1e0d12706950a5e5198a15063e0a5c50c401180220f5a191c011064504d60088134872f004440f439380220f021c0c0110ad90a06008828086f30044292434f80224b8a08cc011023109de0088276810f0044043434180221102199c0110ab10ca600885f485ab00442f6429180224ab212bc011249d0956008904684a30044926424f802217da119c01122e908b6008829082ef00448bc412f802242e2093c0110fd90496008907c8247004481c411f8022411206ec01120b501b6008806c817f004436240bb80220492045c4a314d9022609382e701ba02ea034c0110bea4a3200ec35d0cc9002e5278a0514ae28dc0058a54802333b4008812306f21abc26186bb098a007424a834919ea336c1a8817720c2112422a8c7b063e1994151828d144242f45b48c8902de0c22014c4f709de156a00ec123097e130c00e802796f6112c5bb402388962c4c0ab8bb0803b004409186af0d760074332831e803b004401384c509860d2466d801d04a233f422f8c4102461abc35d84c1051a02b42128c5f07a211745bc831f16ee2dcc330906116ca31ec01186db00ce048c1bc84b50f8e1f2c39886fd0466022405f82d50cee0e4c6b24027824612fc5bd40238a2e183200ec0110d5e12fc26186bb003a33d43308495169d007600882510246130c26291b319b608b45c684bf098a11241998c2680331124618401186f233c408f84bf098200646258011015e107c61f401186f233c48ff8ce9024643ec0568c7b19da317c0348c67003a310c37d8711049e33b40568c5f18ce43ec63d812306f233c48ff8ce900d2310c37b8783003a04bc00c8c4b244a337c19484c3098a46cc28d865d19b610b465983e3196e15845c28023002100661bc8cf123fe33a4014841f18be01a400c8405004e0ca4091811f015e022c87d86f70df631ec3c18711025e1b94011824f99ea1a340b987a4804733b4202837919e247fc67484c52366336c6598023049d00a601486ef19da0de467891ff19d213148d98cdb085a048c25f84c3172e2e3422783f28053048c6768c6709860de467891ff19d2131401491b319b610b45c6402999da12fc2618cf5092a2d3c67a8495069e1a34091863f08c6322a013c029004e0e5a128ccfd18ce0de4678840718be48cc674424788960c7a116c12316e905de09184bf098613145c38333172d048e0bb824704a21afc0918721000a322481692b082ef328412a815502461afc107824704ae094435784bf09861aec8308721241a33d4330822d0bb205dc0fc8a0f1422283450585b90896341a116c2470932095c11686af0986))) (q (q (ReplayFast.packedGroup 6 0x13c0af8dfd1a76074c784443b8ade16521eed19323e908764d2849716f508460278c8d22d23112004c04f0011083e1ab8f1483870a1c0d786ab0d72407a0d7c50b050d0426285911680ef093c286404f80ee06b402781090aea49ea084c1af00a60c5410e8077035a41dc7268109009e08440e1820f0a6e3f141408062835f013c93d4109809e157c03b404f843a01dc0d78053021201dc0d790e10a6e441434e8315009e33141408fc4809f01dc0d790e10a6e44140298315009e06b4113929f07d61424109c039035106be10e8077009e06b410985190ba642dc81283dd035d0cfe1f7843a8427087403b81ad067e155c88a910120da4094061838d042611246b6433f843a01dc02781ad067e4a7c37c85650bae41dc02f8e4d046e069415c8311017e09443c2845b0c79159610e8077035a018c83b85648adb06b42b645758fe63aaa1fdd0d3230d08760d6804f00ee41dc09483fb0609084e109821d163d0fee02280f901e60fec100845c8427282c1098a428adb146494f85948acb49f4726432985aa0ca4212453d85721e1431e406980d202fa29ac6b90d5a19921cac395011a05da278c535087d037618880bf01ba14f203bc4f100ee159480e927a810f0804043456b80b60c64022814c8acb01dc93d84f100c244540d690f709e201dc8b18dc489e301dc8369241018613c21eed16107ba44fc02880ba8aa70d74330403f8b2a429c2b8803e84570114185822a846f15ec11b41ff80660dcc0ff8177087910b603a846e863b1a0496642bb8a46199a13ac51f0fa2163a10ac3330099084605182150422211a0e2c2d5212906be2a981af038a34c211bc2bb034908168f2834a83f71aa40fd408b863a022a0c5c201024f017405d4077831607dc051804f035a442494386ad0d6a01dc093827505fa08dc216418b831608148704559860a0c6422d4205840a013c0d6850905f9041e5c98a3d14ba041c52b4209947a4ae452b418b83ee028c02781ad00a6062c28492d10412156422d831905f508260d68053062a013c104820f11ea0fac2b0c0ab2585156606181ad21be13c20c5c1ad03ee028c02780310ab2062c00b455983ee028c07682828aa737446f8453d8cf607f225ac851096a2d0c73544f189e214bc0e28d5306aa357a297ce3f06aa392a292cb67172a10e45c7451582ee42d2286c32900fd0046008834a8a1718e431a81fc8a1307dc0518315033a0ae40a6450383ee028c2d785ab071e4a0a27fc9a517022df45658b7289f3195432d80be89e3356c0e28e4689cf05dc213447185720bea1eec2b907b700e491a43ab857202ea1c8c7e116e9013e920804e85070c5410083ea8407080c1418fb50c8a3ea2141c6430c8e3eb213fc6b10d821762114cf9706aa3e2a103cc0b16be271a101cf711eda19047b541cb8bc207420e4c53f04fd06ce0aa8c87049e0a0c1c081fc8363403c7c7414d840202ea043c0c90175013e0e48061009e021c5d08203029a06b402990e1041e01dc2d78f650ab64b440d884f91c7106c60a681b1035a021c0278053041e01dc87085af039206cc018855b255e2e8435a82291eca080c0e583ab1caa0e4472d4087836206cc0278207039200c40d680870bb6331429b8181253e06a2043c1c9009e06c40d98031040e0d7c10292d107b642f42af82a3010d0f6e0d881b3009e08140e482030062053418a8007035a0f740e58e3906a60f6c71743dd862a39bc1a98e5507b70fd4842822b208240c2101c1b1029a38cc0e58e608363013c0d681b121c2080a0d8c1b103910bde1ed82f713710f6e17682eb13a50ede525844b148508a62be8377045211c42be90b104522a8c16441b3829a06cc1db420380a6080a1cbc5a7248e0d7c18a8007064a0e5c064822100ea42f416486a90bbd0eae5c482f3185508a6018857d21620f6c1bb41c9829a34740a681c91c59080e350820e838f42141d541c380ee2a120a6c1c703863e640d6814d0ae6482c114806104050c9e28f85948407013c19390e1064e013c2d385df029a08a419281ad040a13c410142639ee209ac6d442038062001c00b80c907b906d62e885190ae614dc0fe824f217a431c2ae41b1829a013c1038031062a001c0d6835f04020e5a0c0c0531f8a0d7c064845a829b013c882804f035a1fcc1019108809f06d40e58181029a13fc0279273035a06c46fb8bf309ea13b47c28c8304c506d60a6818124e613fc02781ad18ea38ec0da84e71bdd13fe0a6818124e613fc0d881cb1bee06b45f984f51f0a00f47378061203a449c73092cf06960d4c72a44ff829a060493981ad1c7606d46f78bf309ea3e1401e8e3900c240748938e33259e0d2c27cc3531c5d06ce0d881cb1bed06060d99163029a0602278c4eb09ea1432274ce31072238ba17bc2f717b506ce0d6814d0366458401c8035227e0ea402741b3836606c40e48d14875302ac05d41819c5a06c46f8414d809e06b40e181af038e07140c084e9038606041d4916302990ea60e181ad0752458401a84f889d33b4c6698d5109cf3e145f984f509da098e2bd81250ab906060c080610453070c27441818302071c0e181ad045200f48b18f8517e63e947d985db224e13d4967835306963e72114c1af03863b420c0c1c5038e070c0d683a91aa2458401a8062809f139c0e381ad045200f4027818109e2) (ReplayFast.packedGroup 6 0xece227845115d50a8614d82a1063d0dde4c882ef160d0dd657682ef13190d9617482e713310a7614e8aa086371b5418d402b80560c7a053c313014d0d5e0bb84008343068492d435388b600ec00b430d95662b7414a8abc85db2b3c4f58a8b15ce060c55a42e185c20e82123caab048e2a9a170c375007602ac91741b795c62bfc22a8afa836b2bb45678ae715ca1e4c57141a78cae12ea019ca9315e2167c019416d886a0572019cb0f15b22a4c4fa8b0115722b1c36781570619000e019923f0005021e04380168007000c00381a7036a0ecc0b681b705da0b8482b9105222200cc2e585190ba6013c0d691e50b2a43642b78125222a0dda176c05b06a50b860198519034e000c0038365236506d60b683b3036e069c019806103f6000c0d691e524f20b8411584d282db069c0308003006606b48b1816d21c1069e0198003016e15cc1088007035a069c2e985190369069e1d98033000602dc108804f05da069c83d926685db000c24b83b306ae499a0d3c05f079600cc2b981ad254a069c1a441b58ba2172c0da90e107c20c0417643b38006013c77f438582d2059427b812f08b6033c1b0801701921a0a080c007063204021bdc2df13450d4e17b82e107d208ca175c3ff0fc10b4e16982eb13410d162b8833f258e02ec0558666819f033c066868286830c4c1108017017601e4145433f86c24b4a19ec4571a390c0e021883885af42dc25142ad8be6128a0c5cbdb17c22eb45f880d9166500261a29056800700cc0d6830b0012000c0c58041060500fe51c8a6914820b5c5374009801206b401982ad00060844185805f01f202ec05582010cce147c01f4003855a00240d6803317f60c2c36e8002865710a421280f108d212ba001c46b2242000a181cba30119062e0c5830482c328bc5068a7114c20ecc0b0415188ce05447de83531fcd05461a88150840b0d0421f81fc839b18dc2a140a5814a0cfa0dec4af091e12a20d2c5a72259041e19e801702ee0caa004c2ad0066013c0d6800900c2016c95b845b061647947e281a50d82169423183a90f0a15ac08191150ec6041a0d2c00900b606b403092b708b600cc8f28fc5055a0b3c02785df0d621b8405d83a9045606f4081907b112e14ca004c033009e00242d085cd00c6149c1be40098066002402780630e860144677837c801300cc10882ad009e06b41e583cd0baa017c102837b09d613bc279851f20f60c0c2ac8fc521c206940048b4f1726040c05680ab085202ec19681cc86071c643c281770606005a1bdc1ad0066084402f83cd009e165418590a70ae20cec05d832d063212bc4eb430186ba12ea156c301055a00cc02085550b96174428c85d3009e06b421d8595052215c404790bd07422e8c1a5808d024a0ddc78788971bfe39f40b88ef086ef0ddc78783bf076629821bbc34701b6355426543479c0639fc0b88ef4860300cc2e98519009e06b42ca857106f90ab62b6803284fb0c4405d4225a17a43820e7ca3304f9036e1a88f0a8067036c01985da837b02841a341bb80da05dc21241a7834e00e43c24181a03208940de81cf1bed03e618c80d789320c0201bc03b06c20dda019c03312fe06ea019c0f9035a41dc0278e0b20ae035c01b80330c9606ea01bc0f901b6060466281ad01ae41dc02781bb1f0a38041bd80368377060406d82ac81f303e40278f1681f306ec0c086dd035a035c83b80db0bba33147c2804f035a00dc762838506f63b0c75e80f92081143605582148303060406b81ad20ee143402780db07ca15ac2bac04d006611820c0d29f035a035c0188bf32176169c8708537030115960a283590ac30b54332453d8402005c03680ae8887391c1a88e3e81af036c0d690b720ee304c0af84430dba331406b85dc888706b406d90771826133c85b926507d60bb694f927d00c5036e03080da846f28f404b8a5681b7110c11b82ed01b618c436e81ad182640942918660888708dc17686dd035a4904221803121e62be42ec444382be08dc17680db0dba06b487985d90b42385c863423785da155c11b8061035a4094609423781b60bb436e85cf0522155c2aa8313027615ec0fe824f218d036e03080db046e110a14bc2971a99110e17686dd035a054c15cd2830bb108de0d6907701b7036c609414d943628f41478a2a81b704ec17686dd035a007c0af8fc521c2036c2ec856101ad036e17686dd0276007c0d6815f046e074c02f85cf0aae02fc1ae80db057206840a6437994a629442218a56846f44cc934823683a7013c6228cad03a631aa14bc3831f1909f614b831f054209f20d2c237017e14f40d2837909fa028431e418b808a03b40c545338ec628f452e843914ad14360278c8d195a06ec6354477830e10921cbc5330c790bb60d6814f05d906a601c81a9034e03242d3835e85db017c03083cd02be304c1768311057202ec055845b0f0a35b423b8a33004d0bb603080db02bd0b861768bdb05c22efa176c2ed05a62f22115c05b20ae0e841a6822b208105b61cb816c836f013c64681b718d50d9602d905707420d940ff91be85e70b9417882f31385134e02781ad23ca0d2c8084497809e134a05bc04f092e02dc0e781bd1bd502de02780b686af013c28681cf1c120d5c702450d9a860d5c6a04365a0ae0e848df857106c908460d6913f0421125e027916682bf)) (q (ReplayFast.packedGroup 6 0x16c02581e9011a0e541d48b8b049e0ca495d87e1067e1f2417089db025a26747828ea302de38da03bc4cf24ca01da09ac9a516ca0bbc5c0412d8e2614ec0ad870f031504ae29d89bc80171b74005920f00d743ec15c400b8016017c03080ad01561b74004806b025607bc2ec827f21e644c41d586a68257017c03083cb0dba00242c485cd0b160d742a9812d098e04ac1c78423026a0e3415891a9097104d61a480c322920dbc4eb412da3f20004191412b895e12cc1ad832d071e0d248d4854280d7017c0558059863200ae00080ba8017002419a81fb005a176c0068cef0b161b742ef8231025a1b0400880050b46162404e8159041a11ac26380ad02a219841c785f10be612a403f845d0192276c724800a802b16242c5835d0dba02fc33082d523f20d0c34191490919002600480032512002400189e900561b6c03586290626000c00489e90256207436e8757218e27ac05e83cb13da42141c689f100b200544f040bd825e169c0b1866b203e06ca035c009000627a401589e5051e278a015c00900064a24001800913d627ec05e89f913d200ac2a2806b13c500ae09a80090006176c2bf80bd005500b62ed8055074216943a185710bbe00b483186b1078d0566106872b0bbd054e0fc84e4827f017c05d412f82aa321c0b4911103f604ba09ac3cd0012000c4f189fb13d227d4174813480d7181422a864d00d500ae4f189fb13d227e44f5802b027e27d2015c12b08aa00aa09fc6e1215610d205ec00900061b7488a89f513c627ec4f482e9026a02f42ab8003001227d44fd813507fe39c421c4135876210e205ec00300121b742ef810f0b4a118c4f540a5810204fa034c3651af62b7a015c2e90179003e11383eb02d10026004802b001e444494f90bd220a014c0d4845a80670a7c1508adc801f01a404f800f001246a409c8033220a014c1f580390a7900ce01580030012069426891a9006601a4859849d013e003c057813902d213ac27a810900e20b7400b845b070a0d4c19992650baa184a034c009034a13448d480330056003c0018fc5061a14fc26c8f7a805700240d291a90dba00ac2aa9111217a089c88283eb052215ec0d4402b8dba00248d481390bbe17648f28fc502d200561409104801f00240558015054602ac00491a90056444494f800e805700240558015029e09ec88a81c9015a46a409c800300661364034806100be02ec1968559063200ac25784b51eb63e9c3e883271f560e2c6a740698006002488a81c9235200cc8b58151053900ce842854100d100568d48fc502ca13d4007d10503520faa004c00321c2003c00480150d72168c08785a512fe173c05287f101b600ca052c00310ee445424e8f10802b003c004929f014a482c00a40f9993205bc63840a58012003c07c8123236641dc001843b09b21af4004800f01f2048c8d983e5000606dc24e80a5014213c438c82dd002e02bc86c841b01760ccc01d87d882530adc11f40f98006003c0048123000246cc055929f07ca41dc870813502a60a74094806100be174c07c415382460004055929f07ca13c443b90d9099a018402f80f88253036c25f81290772404a09ac003001e002409191b3093a42cc152412387ca01541d0905707961d0c8df90ab0d561ac40ff4009801e000c00486b90b46043c2d2897f024621dc35291150939048e87080030fe241ec0194009801e000c268800907c2040c1e590f7204a464c82787f109b20c347bd4009800202ac268800f0006002409b90f7204a176c0829193203a13b4827805f09b203e605d832d1426184a004c4d1001e000c2ff81b7093a002407c88770c760a9207cc5ff015613ec31b81cd087a030c1f782dd002e02ec06680f90632124476d4009801201a63a1822b0209003e8708003222a1d5c00785a10b46043c4bf80690a8a173c17680db9e1e036c788406980d20f640a9810280d30e3408786b5051a053c0ac92830bfe0e3c1b3907b0369003e000800e80672ad4545810d159d003e3ab8003222a438418583cb037215541a5838d0912174c02f8061076241dc01980690342003c05d832d063217141d9400f8aaa155c36e842d0402003c70782d502460fdc3cc81350675068654f8aab15360a543ea8458801f003c17e81a106890ece3ec837180760dc2034c0a310ae043442e40338eae000c88a90e106160f2c0dc855506960e34244855700be018436e86570cba02ac05682330176001c010836101ba01a42e28427051a00cc3f08993151e263c751430b8dba17741858041037241dc2ab91150006482c1ff8e710ade0d1c056808d02490d1e26084ad068d0c2e36e85dd061606e21a2c5570dba003c17e815906010c2e2aa874300c60d2c1c690b7099e41dc3ab91150dba000c185920b1ce20b741c086530cae02bc25f809101aa0d9c1828e0e83731d5c88a86dd0006177c2ec83cb00be43dc8f2834b02060e341d980ab06ce08cc0dc8311159a111a0dcc6dd0bbe01842ec90f7020602b4185805f015608cc01091e507960d2c1c68003222a1d5c1d98367051a2fec1a2832d0972171421191f9036a1f8483d89ef0a5904a656882171519003e17e8305037204a4007443b9aaa1312119c30504660bf221ac0030bbe043c23143ff8742481481b43e18bb643dc08143b39f8a43dc2ff41b7836e0ecc57384531619) (ReplayFast.packedGroup 6 0x46001800b002203048c991f5039d030690781cf0016002486d8165020604140608008820b209c414828f1059004600480030622002c0088137241e176c0a9810503e1054e0088003241e176c02f9219026e002418881d7000a13bc043812b801a03343d440118012000c188800b0022176c59c81ef020b065c02f853c8023002400183110022001c0f58197020a017c005853c820b000c004801102b2002c86d8165020611ac0fd90b724ca041416440118012162c2c481590016000c86d816502060c4409583cb0b9a17540e2815300be3dec5c980a1002208120a9c421104d04ae004858b214e000c0ac800b21b60594081846b03f642dc93282cd020b416421e8b931ef5033e50d897d14ae347c51e40c18b120c5a001c0090182012c0ac800b000616d480e806103d2079c0f0910502ca040c09580cf0ec640341d683bf01863c0a067cecb1d223bbc0a980c31ed100960e7810725720092060c00b02b2073c0c585db00be002459c919304fe0414067800509d613b48278f7b0a463f14870916b01820bfc3e081f08183002418c83930176095407d81d706760dbc23284a50fc2037406040cf801605640e7818b0bb6017c1d88009167209fc0fa81ef02c2040c067816482c30bfc16781cf020e00940b092b8831f417495c847d07622192012ca4b145228d452680251431062e9078159001600240c582ff000e07ac0c781652352014c067418f80120bfc0f590e10206479c095805100723dac65e87851725062e907800902b2002c0c5813902ca0c6488281930505062e08181071ef605865c981a501424592067c1930a79030658180c11de100460618349069632643c284f70022033c29e415980160f7400485890dba002c96191f5062e177c3178139026e028c1e58103108620c4414883501b3036441e4107945e29ec5118a79004a28ea04dc16114ad026660f8b7b183a18140c740499eb600566d98e3504a63d02005c01520c2002c00a8099009200b403091b500b6002402380ad015606d4948865d0aae041c092402d801241840fa400b802a026402490bd21c202b40559115001600242c585d3066a003401680410096016c86281b5011a0e541e3865d257a1f8421284af041a1dec03bca691692085c06d402d802a026400485d3066a17442e58589015a02ac03b802c813344541f2809b0dba0562024c01520c202b4004809900920104023805b011a021c17f40c194d2085c5a440498132005402485cf0bae0a940d382fe80931d0c0248015001241840e581ee8133012400a9061217a4384055800900960be418c82a503de1a9c36e85dd0057017c0154049802a44542e8804903160f92035c47f004d012600a85d1001207a42e980ad0156172c19a80770b1200b61ac82a4802b005480e80150092002c8628009008e001c100804b00824454030805b015a005c016808d1716477c04384af135206c2024c00903d2407200ad115001600243a1806b002a012404c85db04fe07c42f080ab00be0cb42de4099801601ac00a8049015602642e6800b00d6005400080c10549026688a800900021624035926500c607ec19a83eb0a4e11e404c81510186275a060c0ab0012162c2c486dd06ba177c05f8553241e017c2f781eb01760cb416186828093002406080ad009101ae3a19115044d005600a806b0bb609fc11585a1222a02ac02f80bb065a0cfc2de422b8bb21b74152406b802a01ac152409997aa2cf452b821713ad01ae004858b214e162436e855305fe01ac2e6823b066901ae18886dd0bbe13e402f80ab0579005615286dd002a4834035401580120a9417c91150016005436085a10b46169c9418099071e02ac05683190d4e02ec22e81ef00be462415691f8802b1d0c88a800b002a089e0518923108649dc484821720f5005600482a50dba17642c590a7220a0be43a180ab02ca000400a420d983e27345bd8b991815063e60f89cd17aa127c0c740998132210a0ffc61907a642520bcc17916b5041e360810683ab149407a8b66818b03143a641cd839a115442f89c0839b272422589d083930d8400b84af09cd06e626383bf112d06d600483e504e2011c02d8041024646cc85e90e10df24a7c0468395010e0cb438c91db0d060e5c08f81ec8047115401141b39682055c5da41ab807206aa0d4cff121ba0f5a0d2c51314a2114452d41a1884605dc65740dd898e2d3c00cc44f08aa0062005c2a5098e1b7400580dd031719740acc657001205642e980611671056605680ab000e13ec004818b0bba117c59c86c112fe21dc02d80bb065605620c5c0ad000e004c27d80090b9607a43a184cf236621dc05f815908ee10a20acc505002604dc09c90b5016a1f8406d8245076a2bdc41c40dd800e0b3c27d86dd098e0a3405580ad01ba0f2c02f834b071a04b40ac8661013220c441a882d08e620f20acc6bd0caa0cac05d412d8a0a04f40098137067242d43f08065115d037636e846b0bbe19844bf809900b30544418400b8016195c2aa85570dba00240559061025a173c2e9805f01ba44c402c82fe825b002c85e90e120c202b405585570cba1b740048335001a04b42ee845f0d8208c4083805b03de07d45b582b309460fe40ea81d0825b002419a800d001642f48709061015a02ac2aa85570cba1b7426385890b960d0c18080770082)))) (q (q (q (ReplayFast.packedGroup 6 0xa2c88880470a56415c677828d0afe012c0a8833503f6026423c806b036100fe00f803f203901ae0e682e705ea26545fe403f803e0184001801d013e00fc28d851d09d60f9400f8009005a011c0258313099a0584084805b015a048c43b83eb236607240358b4e805b007c0308003013e002400f80470096007408f8007066a00b42c4858b03c2142c0e19105051614ac0b4812f2222415c27b86a919de425423c8047218a001c19a804100b602b41ca8423096a05441c8402d8012047c00383350006027c00f804b003a0c4c2ed84cd0516418488890db07d600b4065807b00de0cfc091846d095e108c28d8fd309ba12d43f08b832341047e001809f003e007400481e903ba176c266910522220a2a084c01d000613343ba405d835e04e4142401f8012047c2c580050012047c2c585890e86000c04f801d0626007c1d8805f027e17542e6805d0272141400390cf02ba4254056832b0259017604f83130a160424196831905160a3405684af038a42148b5842909721f8403281d4803f002408f85890e86000c04f801f003a4994235806302a6445c1458051210202b409c801722d607fc19e805d1726009c685817d06f9017602e84b509863f4a08fc7430006027c00f831300122ce42ed805f027e0cb418c83710b79046626482fe817b3c0c719817d1f45017619e837d02fa3f9a01fc3fb0ab9007e0018009003e174c2e785d700be4a7c22d803f222212f428e81ef099206aa01fc01f07ca000c02f845b06320f2c04f8313065a0dc42e785d300124414870819306be434c03d806d0a36109425587d8803f007400183130012499485b801f0b160fac888929c803f000c85b801d099a0a2c189853724ca003a00ec119003e000c189800900ba011c09e82210039007e08c80bd0dba00fc09e801f000618c4189811f21e605a43ab411f8dba04f400f80090b9e155c05f824f03fa15ec2b44119801204f400180bd0dba00fc2ee85db0aae08c411c8334817b04f40018313013e02f408c811f046a04fc0668016823f027c189813f00f23fec0024119817a000c04f803f0626002408f80bd00c200fc05e8003013e0c4c08c8008823f01dc09382b5057e07b208cc1ef027a017c09f832d00720c6478340bd800600fc09e8009066a003403c82350506116c02d80bc81bb10347f140bd8bb60024830929f2239026e69e8f0f07123c5a03bc1ef056607d201fc003001200fc023813d04420c4c09e805b003b007405d403f8e8600242c58003027a16242858313013e026c2e585d10ba6047c0c191b3049e499419a815302ce02f415b8683051a0a8c906842b07d601c403e82cf05fe11d437587e1084a11f401f8119169e2c0c06e8076823312fc4e7818f00ee302a01fcb93007d026e0018009027a162404d82a3062d026e001809f0012162c09e85890a160c4c0c581670baa173412780bf0686026c08c87f102c605c4160813e82330024001858b0316059c2ea813d0b12142c18985cd013e09ec08c813e82cf027c09e831324ca0cd41f5800d046a059a0c5c003013e0c4c0c585d50b9a093c072813e831700245cf8003013e162409e831324ca0cd40fd815300fa08d423d82ff037a11720c1c0090b1604f42c4850b0626172c2e885d3049e42dc1a18537051105d65f582f5137505c67ea86830882059e00291e681b317f43a78fd4813733bc901800d2085007603c8270801729b45168a408007000c1128009003a011c04d80030d820364005409b8136007403085dd0d62002400e800301b2011c005c00b02c30f940b0409b81b2073c04d415980f202ea04dc00b0006007406c815902ce00240f480070ba2174c2c58589008e087c2058b93013606e47c341678ba2174c855415981b2073c005801d0012079c0f48007008e016c07c853c81b3000c11286dd02b2007400480470016018402d85dd0d8205d40ac86dd003a01842ee86c1099a016c0b8845f00060024023800b03c646cc0b381830a7a028c4218831105220d48b580d8830735541a389cf052a45ac29e88cf24c2112446341718012007402386dd02b201842ee86c100b6002c0b88175800e14f20b8c009003a011c36e815908be01842ee864b0006059c00581dd02e2028c766846103f23a4a0b8c01d00121b74005815900c2011c2ee86c102c3016c29e4159800600242c4801d03d2001c00585cb0dba00042b2402d80120654882401d80060074016801d000e000c00485890b96174c2e88159099e002c2b281ce828b05140b08e5d04923d620b0c44304923d3a0a2c1451c8609247a5414588860d441248f46803b058400e81ce820b321c0b8817518d5007600e90610005007600181050dba117c00481ef0bc21f642ab85551672002c0a284b3033200720a2c6dd08be00240f785e103a2017c2e787d91672002c07b81450cca060c2bd8001017d060e36e8359235a0b520a2c00b00121af40a2819b0a790586001906102c105ee2178c3282c3002c082816081f303e46434161801207bc89b86c90f7504160ac81cf0012000c0ac85d303ca05ec0b084cf0aaa00242e885cb0b12002c0828343028a15820bdc5d3001216240a94161867a05ec1be41598006174c004858900160c1c0a9c52700c5004610b81828007000c0088009203a01840f481e103f6001c16382cb00f20cd2060c00705b9) (ReplayFast.packedGroup 6 0x6a409482b7062208d464d4129822e02b4055920f035203945928315056d039690780ab015a045c0bc81df02864a1c8d880e502a241ec09f8189037a0c6403282b505fd03968d8817903be050c943920f015602b45928157241e086c167857f02c20394886813f245e0cd478780710216023c0944157964a064405282a31cfa2c6450d815716a9050e0bc81df241e02ac05681170272058c151827b0286064483d806503790646592823e8287077c0f480530fe6032c4d5831907be00dc17f8143037d05e690780ab015a045c0d48179032106a6003815100c207ac01081a904523e4a0d4c299018a04fc0cb84948323001c0c880410096016c13882c1011a04d40dd82b28323008409a875f1dfe2c940cc816f03523e4c15d8a5a82f3266c003920f015a045c8d4800f20ea05a47e2831902b60a8c0ff831f02f2054403081eb0322031415d8fa882f304d40bc412d830a0ae40968121099e0ab41e7421b827a086c453428f851e393c2878e4a8583010402d8271011a01d2127c2a30c310566188823c822f045c35c86c1074a3d941608055213a018c0bb81e902b108fe1688f10822f045c056899b030a0b4c1a584ed0a4201548938063067e010404683a8822f02ac030805f05c208fc87d851f02c206146a591c9058e15cc0f591f905aa04b495d811705fe46242e4423f818602b488682e100be0184055899b02c206141a583c9073e0b1c907823f014a0b2c8d582e50f0a0c6412742e5943e2e445ba854b1e2908fe87e823f0746029a170c99b06990b5684a821f0c320fb41a642d3933647241e042d1814a3c5418f86411e3102fe17f8311017d0b2e0ff8f14858f0c4436b84950f090b0e6068549181d0b0629c834c843702940518927043623ca15fd20f03d502fe05d83df017d04164d5904f020908768d0821c857b0af4604848b138d0af6242849b13950aee7cd86411f2d0ae60b0812d03924254188918d05fd0ade0c2812c85671d7c0ad8b74856326ac67387648217042c1e190a2855b05844cd851f258e398c1d7412d82c2266c09681c8843b2df45b28b7b043a0d8a067d0cd019d0a8689683a6820b26ac8428f2b02090a7e78991591a790a7636b82fe825b04b484a4299862203120bcc1ff1f2d03160bc87130a7603120bcc53b02f21c4a149c2d113610a464c182a481d703ac05d428f8a2e14447fa417ba57640fc1524079884a41640ad403380f2090200cc01902f500b601986d0801700b40054253861a094a0dcc2f7037108e620290b50a0d04d611c813485173e047be838b1a910a263938f7a84c7098c1bc4283863a12ba140c54b162109fe250909284fb297487c8a5484d701d4120408393d227944f1808313cd099e05090b3087e3f12079c0f3000e0fa2131c26314e2111453442638892113c532425393f2279414989e280670a840198a9e849f1094214843706b509361318e2082eb01d412140f581ea05d45b3423984722f6c17a89b8848b3d7c6e582531cc9060e27e818284772f642a48bd682532ffc6078a51181a2f442cd812884730ba417389d2845f302c6068bd1045e2ffa11acb5d24fe2e02118c7df070e3fbc1c48d5c845f0ef4184422b86c20dc20dfc6d7002d06060df818082b7056c190412f825e38e2078c0f101750866027821880d7000c1cd806b074505fe0bf8f20844f0234112c0ed017503fe07f831e84430c4c03a9102843f13ac87a42198146207410c887482b3001c138407580ea05620d4c503074503760d483d7082a037210bc52f1c8d07465b38a1f04462e42063c0c7042d06f60e889fe82e305c40de4217894a03f2107c9eb15d61524574420d9b5a389c1298f3c840b2f742f9807980f201d413e823e83ab07546fd8d8b04d63bf20ffc31f03fe286c2a48b7c83ff153494041fd895e32ba0fcc26503f107ee69e84311e2507e61298ee2836b06d478641d183a2088c10c8b1682bb057478841e7a0c20aec00241e18aa210a20cac1ad032904ce0359109073501fe099807e83ab13846b882611b2d07465b68217163907361a4834d0b5a449a0e4c7371a9505761078f0e80e301c480140a7814e04f40ae412d8cb604b2052c0a5082107167bd8f7f06aa3dca0e1c1af01c105c62a6817117f105be198817d02de3a920dec171149106e61ba8ace836b3c5c1c18d3c836326ac8588764835f13d4276855a834f02fc1d1871e834b188c897419b8762103a0cccc0d14a2088c5e8417f9b22380c7938ee7082605fa0cac03d1825063e4e289cd077627720c4c69d0311062e28c855b09ea3aaa0c1c4ef0b1d059e0b38f1482e7013c545906513d503fe07f8f2d1df2190477e41718a96151c52541679cfa05cc6ff4163a3520594029816a82c313f43484153880a0baa097c12f04ca09346d2412f9e86094c6da412d8caa0e041c7412984460dfa093c0f30e59008600380208247013c20b411f823e2622034c2f300d1047e17282d2821f467c1ce41058d3a08ba07cc10501f104262fd812880af015c20440cb862a0faa04cc07b07f901ae027810e80bb09941338dae807f0ddc56a40359b1e37fc1298ee4805b121c5d4829917d1007e01a803904a900762128429094a100a004c4cb1de9000e88a8003003a431c00f80610006002401f858b013e00742c4805d005a007c0f0910502da009c0f480070a16)) (q (ReplayFast.packedGroup 6 0x47e0af839b02ca020c55389e315422aac224843a810712c40e18dfc80f30054013800700f219440508191015e0a9c0af811f13c603e405d4079802a009c003800302be01e40548093054e047c05d86b10d820c4407c81590105047e0138015000e126401d805d02a6050a03cc0af00f210a42128113013a278c54d8a9f155a41640c38261052a088c77741198006164a069c55f025903361e7899b069a0ab204bc55f03fe3dfa03dc55f039e01ec1068e5f023e00fa03dc55f03fe054c7b6406984ca054a013c0150006009c034807b0b2605840c28c2f012e02fe08d826c812f116c17f831102561b5c29e407b802a025c03d8304812f00540138305017e025c59c82ff03ce0c440f781970a7902fe25b8784812f01a46178027002a0d24001855f08b60bfc0e78077038a2c94778407788b614242b34069802a000c182806903ca01dc08d805100be015405782a709f604e427992770ab60166081805880fb0a14143853f02d101de1828069004e0054001806303be01dc05d82550f0a02740c283cf03fa14f41b6833a80d30054182806900f7046c02880af16720a9a034c06900ef1af435886c1023a02fa034c00300c60c1459c8027002a04fc12a87850a7a0274141829c8047000c02f839b00021e14011820b0369008e2af8165073641ec3b18ef71df239e45c98211004606ca01fc03f04b9012610c8202807f083c4fb8280804f000c18282ff04de126200ac0ad002a43ec2128027007e02ac06590fb026e4184024403f8156009c065801521f6001483084eb000646c409f922f0696042c0a88b251e1d009e00a8137015a43ec212807b002e00e4013814f241e07c2013c0ad002a43ec212813701564184013803f0196012695980ab236202ec09f82dd09b6023c03e86ab052100fe09b802b89320bfa013c2ff002a02b487d8425085202ac0a384ae802b000c00a80e503ea009c001801501ca02ac0568b3900560bfc1888077049a04fc20c82308057005400180e50231009e001801501ca07bc01381cb00c5009e0568425002a000c0728429004e02ac015402783de1324234807b01a5005600180150b26009c2af81af0546023c8c590bd07921284035836f0369009e00a8305000e000c2c980270546012410f87d1185e057c1a590b3007e08ac293845a807f164c0a18069037200fc18f844d0c25012601382a306260c1400380030b2602ac0568425019a08fc0ad81ff02be3c5454f89e304462ab2013c015060a001c05582a5011e0a5c1888246802b02b40018305002a157c151865d217a01e4035802703462c8464d4027800600542af82a3015a197485e806b060a01e40558027027e48bc1e28f0e804f001c24c81531dfd005618280ab015a0a34001823706260a8c0138015019604fc917839b02ba0a7c23e827502be37ca00ac305000e08dc05680ab0546009c1468003022a12641b0926500ce0ec420c827502f6057c24e809700d609ec00a804902a5025e04b8f2880cf0c4c21180cd0341009e1898007080a000c212828f019a08fc0ad81ff004e37347d48d6b1ec2399c033903c846f02b42028003046e0a6418a8c8723aa0e6c1204299860a02ac0018299019604fc1cd815d24de3bfa14cc305000e02ac24c8297818a08d40358efe846f0c1415280ab015a000c214842500f246c48f7847d20b208dc065813f245e09841cd83c51e0508de003849924ca031411a83b102de01ac0fc41478622051a0e5c055039508268148d5f07063f320b8c0431061050e14b8f98812f050c10482371302025c0b84283879e0db40fe411f823e054a134c20104d109f609c821902060754413426d80a209a615380ae8487090c09ec6d7022204f41a9803b217e0c4412a423b860a001a101c0431039050e0a1809704050826104823b14f2291c53b831b0a8e171a11dcc352572290c52581711ca5080e0b8823a828709a4101814284d315342a48c1a84c3056c164815284bb27e44fb89ea84b7001c0fa81ed0452476a12cca4f14b209f44be424d84520b5c123c499027d09066358c9718ae0b8c65540b98312010c3fb882d108202e4426423582ca3f140b180cb09ea084a066c3ef21660b7400b8785019a00e4082929a828f051c11a423f827a41e411ac3f10fb6005a114c05b0666021a10dc113060a0bfc166813b032e08020e1c0c50ac601a200ac1c3093a0052108cb93042215241014211983630dc2268c3c8407152c60e41f9943222ec51141e989de00720c1c18323f1076e6c681f91bf905660ac846e83a72ac4240826d153d070e54f824725722aaa095c5710bc20dbc67786810255041e17882d912f1022e14182fe804b073c01281070116070c23e824a838735941db41bf83d6007e00f82a682df05bc76d405da20e0172085cc29021506a602581da834708440e94111827a0442043c311010d004e00983948323017430f8e0e82f30b6c4f3411f85e2047c16c89ae82af25dc4f182df142d054e08f8b5b06f62a7a0a1cc3d012e2fe202ec05d0286054c0d18d7682a7097412d8d8280bb093402e8e2b04d235d20a1c25f04b209846db412d9c1e158c0628203063d04a603a823c82430484360876e822f40c429582a081cb070c0724071837a01940a9824100e20692072c11701ca04a40f4812c81bf037c418412981ca483c05580ad022e) (ReplayFast.packedGroup 6 0x40c40e404b95a60b0a021c013065a0d5a018c003026500b6009832d01a2212a013c04f181e30345ba854907c5009650d8a3d12fa29440448a548047055c083817912e5007618282c4802f16cc542401583ee028c06b40138006004c04a801507e6008c02581a9018e008416780af0496046c08e809d013e11f425390b704de0ec41e7801d002e43ec0f48004803b00742af4017804e05941378103004a4b0c00b866701860ab41d78ce703dd007601481af003a1a0c1c7865904a1008e0098095002a0fcc0018023008a018405784df013a13ec09c84f3026e086405c4023802a004c04a82a900260254063801507e6000c057809d0b2600b401184fb0a0213cc282821906d206d2016d0fb03d24092013c3f50561008e00980150496129c00183cf012a00842c9847d015e027c04e811d0226017c1d882cf018e0fcc17e807700460e6c0b28017005206bc8df826b003a0e3c30086590a6209441d7866d032a00d454f89e315360a540e940178cce040c5ee803503f100560098095000602ac00a804b01ca031c59c8319065e005c85692cb0295005e00180e500be04fc1e7923b0d8207bc0468ce7075e030c6568383194500560558013012a005402d8017000e00042b540178082049c11340158156004c04a8003018e005493284cf00c648bc02885930291005600980ab00be025411980208027000c00a80130626027c199805b005a157c0138137002e43ec0dd402d813e0c4c151818d0a79009e00a806100b6004c04f83130666000c02e8027015a00b426d84d5026a013435586ad09420394018813904f60704043876f07ce0bfc12c84ff1dfe04bc05e85b702fa13a4601403188660d02013c3130a7a04e4013402d802a018402e801300b6027c1898405015a00b409c832d095e019a016c28d00b6116c030809f0626000c0678f2302162e8459280a70086022c19680e2804f09cc110810307aa005a009c0150082000c013800700b600b42af8031008e09c41538201015e19748308013084900c600a8061000600b42af808f004e42f4003806b0062024c15380a906e60ccc090810b194d00c603d802d20ee005402080ad011a1432016c015004e001c0168031008e09a2018c01500b6009c00380cd0062021c10080c4819b009c00a802d00c2001c0b1806b00ba033415380a9029e0ccc081831122e2326a066c02d00f7046403d402d802a018402d8027000e0104001828d015a02ac02e802d0062021c00b8325018a07640468013065a108c673847d019a05543f5811708c216ec5d98c151832300c5e382790e1a44aa066c05d08c2153c2dd8a58818b08d4929402d802a016c0138007000600b413880e503da43ec00081ba805b02ac05680150082031487b802c818b0054030805d000600542b3817300c215d2041cd671371009e00a8003004e020c0498061212e03140ee827102c613ec279855b012f017404b40c581060054054840500c2016c00182fb062208b40b5822900d613ec279855b00ba05c205fc0031e1e040c0cd4083817e046404140bf804e00540208003008e078c0ee808d00b601840b180af0a7a027405084fb09e6062405cc0390ab6404404bc1031061022e1a681cd09ea13ec19f4083804e01ee00a80af013a08ec03cc061002e0dcc018816300d6118201cc061069a073427d8372804f02b4013803880bb05740618150804f005402d804103c6023405580bb00c20a9404780270cba0caa013c01500c20a94047805b0082078c04680ab01760e640ee8047051a101400182ff0116021c06880270845015e1de8a568073005402080ad0156053c016c08d0429009e1e880b8803f2dec5b28b79154226942418122802b00540138007017e009c0038015005a007c189845b0a7a00e415f81f0803f00b400a8027000e015c32880a1015e024c1538243003e017420e836b212901760018015004e00b402b80a1015e024c00382a70ca2090c00f920f01a6343c2038666803f001c153856300f201740f391bb003e07ca02ec1cf00b901e600390fb083a07cc84e86bd003d01760628f6680af009c003800300ae01e402e807b083e462c066806280f701740138007002a01e402b920f005a46ec0df405d804e001c00a8079054e024c0548057241e00b40e7805d17ba107c2b181eb010615cc0d5801f14d61ac407c84d7172501760e78003000e0a9c049809700ba04f4707407980ae009c0038015000601e4070857300f503860578003067615c403dcd4b01c2199a03cc027000e00540578201013a015c907802d000607ac2b98197047a352c0694057805a005401380070006015c83081e721f600140e784eb09de0d340e2807903e2020c00f8b25193101e60578425013a100c0f087ba80af00b401381f48077157c07f402d8232009c0038057002a027c057845b062614f401d802d083e1f62016c027000e015c00a845b09320c4c29e8039029e060400180790abe00fc0168f7e80f30c4c8638667005205d202bc14f002a01e402b80a1015e107c20e836b039e0a2a02bc027000e015c03d8083862a007c2b3407b80f2015c20f8003073607ea02bc02702be018c03c8007002a000c057809d04022f7408f808300ae067c03d838f23161b7c316827f069d020e1cd81650106278c54d8a9f021a2a0a08fc003023e0fd402b81b1079d))) (q (q (ReplayFast.packedGroup 6 0x19741cd910d001a0154917804300c60cb401980b1237e010405280db003d00362a291b301b6004400c4009800a418400a91110006157c3ab800f011e019c0148013066a003404e853d015e015406a807323660fdc01180db00320d1c00483c5179e0a6c1444023964a06940de81450511005600180e5002900466058b37175e00445e84015800a000c830855f0cbe195c0559111001e019c0d7833504b6003400a822905fd0056001806303de015403b4005801e0014029801503ee028c29e800d0046004c12b80af013e009e029856700c6067c0ce90ba804707dc05182712111006e0178254800b006c0138003000a05cc0a78015001e004c054825718a6015403e81650206008c0478018804f000c0028173029e005400780af02360274050809f02ca009c04792c300c600e405f4027800605cc0a780370075001600d8005004e003c00a801304ae02bc04e866701be0cd2002c0150026009c12b80af013e028404e8003164a1d8c01b8005007500de0098618800b0014277823900963dfa013c015001e004c001811b00a20154057811100fa0594013808f03ce2c940818018804f005408d80af00a2044403e800300472c943b18ef0802b005400dc00f00b9005600d80ab004e07dc02980cb0146126400a82a300ca08d46e440158156009c06581f701461264029801b029e004c001806f1b92008c11a80151586093c01b406f804e01960298057801e018a01bc0ad0ebd009e013801b0a19009e001801b02e6053c05580ad001e004c013808f05460594932922f00323c8c69083c51e4a063c0a080851ae1009e001801b029e02b40098619004605cc886402395c6009c528401b801e006c02e805b0752004c01b800706c2126415e8023011e12ac0418f948047006c02d8037000e09c40bb83a90932003c02e800300260a940418022806f006c007805d051a000c0f181dd006e023c15180cf0ace05945928166806f006c0ee81e3001e017402d83a900060394056828d00260a9401b869d020a4a1c8848361093242cc13d86ad057a136c10e84ab169e091201bc00f00ba004c0018b2500f6022c02b836101c600da02bc0df016900de1158460804702b41278c110fc2012c7da401b801e422400180e500ba2c9404d401994b2293c02b801a801f00040098003001e00c4007805f0006157c0148067008646fc0119077003214d4001802900ce010c00982570dc642f41d1803680870284021836a8047003c0098023000600c2011c003001e157c1c6802300be0064033853d001a00a40098535061e44443ab80378a2a095c016c7e100e20754012cb1b16ce287c0868b5680474184007c05f0032004c00780a10045003e00780c300c2000c1a4834d073e00946ab81b4804b0064007801306920f2483380c3006e040c1318f10801f017c00c8013005a003c0508d0f0f0a42cc032916b0e3202bc31980810e9e010c01280b31095003e02f80190026003c04f802384ae02ba007c05f0026095c00c805f005a053c057809d0226004c001803f040a01bc96190a1011a0b24011810f0a52003a011c1650736040c83d802303b6286a037c0030c3200fe333803b009e00fc59d82531f1100ee0ea803a805b017c00c80130006021c04480a11a1e1e14032826722d61c64057806f020618cc2008043031200b2034c69d00d1022600c805f0026095c0438003012644c40e480888127004c12b80890026095c057809f040a1864046d0a10435022633380af013e004c00181cf038a3bc405a8b2500d301a429e408780be04dc01b80a122d61c64319804280d3064c2b3403780be006409b853d00260184001825703ce001487d920f015e13bc04f85150fc200dc0f88193001500de87d805f0026095c3f08019015e027c0f3800303ae159c005403595c2263457484e3159d00c601483f68037053401b40198026000c00c806100be02b4055813f0036157c83b80290dc619740198025014a44344578aa509320bec043401b8032018402f80ab027e006c056814f0062001c24c808700d21b8c0128129046a00d40a9816f13c501a60a780ad00be004c00182a5007e01a40db8ad707924a6c0e390b280d3399c7d480691b9900c6009847105f600c424c80d1019241ec27d8505080205ec1a6401b829e006a012c003043201ac24c8234803702ac056828d0026000c00d8007065a12645618025046a09ec3718087007e04bc550408782be0f6c05b402580d605bc012401b802611c417d803109320344012801b114d01968cc80990e3100de24991428033004c00180e500c2017c05680ab167202ec24c80190abe418401481af0cba1b8c0f7804302ea06ac3f090bd174200dc0da802b80ca074200cc05f000603940308b39015602ec00c802b2261006600180e500c22ce402f80ab01760cb400284ef008643ec05687e10006039403083b1002605ec00c83c906e206d4043872101ea050a043c0050026000c0d285670dc6012c1044019800a13ac1a690fb000602b41468013010e06940cc80190dc64a0c7e283a28033000c02580191fcd021e83d8c0b040e021a041d1a101060b9c149408786122f4203dd03f01b205b2004cbcf1e4a0694004829517722eec1de8bb680ef005c0d3400b8abe012c00581a51df1019e27d84f30ab5013609c804c8097012c3a3404d826e) (ReplayFast.packedGroup 4 0x2e002805f0022004c00181a9015e0274050809f047a01a40b2800b21f614a48f58103069a005483d814d066e294200acb25037a071410b825f0492366a005c667039e002c88680c3038a2c92008c0050156004402d856b044a001a008c005015a004493280fd08fa018c02a805300a203bc009800300ba00540b980190306026a00cc173051a44341174015800a02b41468013000606a40728b25045e443487d87372239004605580ad000a004c001806100be04fc01080f106320abc19c80dd0606004402780488023039459c400d81220032007c0f7018203aa006c0f301ce2f340604009821201fa002c0010012014c00781f701460014056801b0a7900160078009000a014c0fb80a30006157c00686e30022009c29e4011800a000c2af86e3001207dc05181af001a02ac06584990426159a006c00903ee028c0298005001e004c00181ad21120cd4023809d00ea01b40bb8b8b026214f42af90310cba18fc047810b20c21f84015817e80130024001839b001a003c002855f011e06bc83b80130a8a095c629811500aa016c93e801d060a46cc05b80db1a422b0c01a400d801a001488880030abe1d5c0338009015e0274008818b00f1004600680af0236015a006c0052222000c2af8757001e023c0338029001241dc00980ad0156)) (q (ReplayFast.packedGroup 3 0x3f405d80cb245e0b7400b91b3024a0e34004400f80160014009800300ce00a402f8319027e09543c2845b0156145485e9061001e01ac001855f006214d43f081d507460092007c0050016418400180670632116c85e801300521e1428a825500d20fdc016400b800a004400580610ad604e409b809680170044002800b002a02a4048800f0202117407484fb027204dc917834b00b1005600580110551002e002801300be002c12a827701d20402005c0050042017c00880130006002c0a78015063204fc22d87850b26027401f8bdd0c3214a496190a11f8a0e8c92d806b007a06d200ac13b0a0a013413e91f91825) (ReplayFast.packedGroup 2 0x200140098009001a001c0028009008a002c001806709bd001e0028009001e001c2b5400f80120014076805b075100260058003001e019c0048063000a046c02882ab015d002600280030016019c18c855f002602b405582a301f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28335 : (runProg 6 (evenMask 217) (s28335,get4 s28335 0) p28335).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h34 h38 h68 h72 h76 h88 h90 h96 h98 h102 h108 h126
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u67 := (R u76 (R u72 (R u68 Z172 68) 72) 76)
  have u66 := (R u76 (R u72 (R u68 Z178 68) 72) 76)
  have u84 := (R u76 (R u72 (R u68 Z184 68) 72) 76)
  have u100 := (R u76 (R u72 (R u68 Z185 68) 72) 76)
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28335 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4138,Z7792,(R u1 Z3 1)⟩,⟨Z1154,(R Z5210 u84 84),Z1154,Z1154⟩,⟨Z2134,(R Z5764 u100 100),Z2134,Z2134⟩,⟨Z2965,(R Z7207 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z459,Z4318,Z459,Z459⟩,⟨Z1381,(R (R Z5312 u84 84) u126 126),Z1381,Z1381⟩,⟨Z2351,(R Z6216 u108 108),Z2351,Z2351⟩,⟨(R u127 Z3166 127),(R (R Z7315 u88 88) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4530 u96 96),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1550 u96 96) u126 126),Z5404,(R (R Z1550 u96 96) u126 126),(R (R Z1550 u96 96) u126 126)⟩,⟨(R u113 Z2536 113),Z6618,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3452,(R Z7514 u88 88),Z3452,Z3452⟩⟩,⟨⟨Z988,(R Z5069 u84 84),Z988,Z988⟩,⟨(R u38 Z1933 38),(R (R (R Z5550 u90 90) u100 100) u126 126),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u38 Z2767 38),Z7050,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3688,(R (R Z7650 u34 34) u98 98),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4192 u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1197,(R (R Z5229 u84 84) u90 90),Z1197,Z1197⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z5786 u100 100),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z3018,Z7227,Z3018,Z3018⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4376 u90 90),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1412,(R (R Z5330 u90 90) u100 100),Z1412,Z1412⟩,⟨Z2375,(R (R (R Z6364 u34 34) u88 88) u98 98),Z2375,Z2375⟩,⟨(R u63 Z3237 63),Z7346,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4572 u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1631,(R (R Z5430 u90 90) u126 126),Z1631,Z1631⟩,⟨(R u113 Z2574 113),Z6910,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3519,(R (R Z7547 u88 88) u108 108),Z3519,Z3519⟩⟩,⟨⟨Z1069,(R Z5103 u90 90),Z1069,Z1069⟩,⟨Z2006,(R Z5584 u90 90),Z2006,Z2006⟩,⟨(R u127 Z2834 127),Z7101,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3761,Z7710,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z247,(R Z4234 u84 84),Z247,Z247⟩,⟨(R Z1285 u90 90),(R (R Z5261 u84 84) u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2241,(R (R Z5914 u34 34) u98 98),Z2241,Z2241⟩,⟨Z3085,(R (R Z7249 u34 34) u98 98),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4420 u90 90) u126 126),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1492,(R Z5352 u96 96),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6454 u34 34) u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3261 127),(R (R Z7406 u88 88) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z875,Z4652,Z875,Z875⟩,⟨Z1789,(R Z5471 u100 100),Z1789,Z1789⟩,⟨(R u113 Z2636 113),(R (R Z6954 u88 88) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3577,(R Z7583 u108 108),Z3577,Z3577⟩⟩,⟨⟨Z1086,(R Z5146 u96 96),Z1086,Z1086⟩,⟨(R u38 Z2042 38),(R Z5659 u96 96),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2881,(R (R Z7135 u34 34) u98 98),Z2881,Z2881⟩,⟨Z3831,(R (R Z7739 u34 34) u98 98),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z392 68) 72),(R Z4272 u96 96),(R u72 (R u68 Z392 68) 72),(R u72 (R u68 Z392 68) 72)⟩,⟨Z1303,(R Z5288 u84 84),Z1303,Z1303⟩,⟨Z2319,Z6140,Z2319,Z2319⟩,⟨(R Z3118 u108 108),Z7276,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z695,(R Z4472 u96 96),Z695,Z695⟩,⟨Z1509,(R Z5374 u100 100),Z1509,Z1509⟩,⟨(R u49 Z2511 49),(R (R Z6542 u34 34) u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3298 127),(R Z7489 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z940,Z4704,Z940,Z940⟩,⟨(R u38 Z1874 38),(R Z5530 u90 90),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R (R Z2699 u84 84) u100 100),(R (R Z6999 u34 34) u98 98),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3647,(R Z7624 u108 108),Z3647,Z3647⟩⟩,⟨⟨Z1112,(R Z5193 u84 84),Z1112,Z1112⟩,⟨Z2104,(R (R Z5731 u96 96) u126 126),Z2104,Z2104⟩,⟨(R Z2911 u88 88),Z7181,(R Z2911 u88 88),(R Z2911 u88 88)⟩,⟨Z3875,(R (R Z7757 u34 34) u98 98),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4146 u96 96),Z7813,(R u1 Z12 1)⟩,⟨(R Z1176 u88 88),(R Z5215 u84 84),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2140,(R Z5769 u100 100),Z2140,Z2140⟩,⟨Z2983,(R Z7212 u88 88),Z2983,Z2983⟩⟩,⟨⟨(R Z482 u12 12),Z4338,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1392,(R Z5316 u96 96),Z1392,Z1392⟩,⟨(R u38 Z2356 38),(R (R Z6256 u34 34) u98 98),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3195,Z7320,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z731 15),(R Z4538 u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5409,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2540 113),(R Z6688 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3467,(R Z7520 u88 88),Z3467,Z3467⟩⟩,⟨⟨Z1037,Z5076,Z1037,Z1037⟩,⟨(R u38 Z1940 38),(R Z5563 u90 90),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2783,(R Z7082 u88 88),Z2783,Z2783⟩,⟨Z3710,(R Z7679 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4202 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1205 u8 8),(R (R Z5236 u84 84) u96 96),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨(R (R Z2188 u98 98) u108 108),Z5832,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R u63 Z3037 63),Z7236,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R (R Z4384 u90 90) u100 100),(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1452,(R Z5335 u90 90),Z1452,Z1452⟩,⟨(R (R Z2395 u102 102) u126 126),(R Z6388 u88 88),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R u127 Z3248 127),(R (R (R Z7357 u34 34) u98 98) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4580 u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5457 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2595 49),Z6916,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3536,(R (R Z7558 u88 88) u108 108),Z3536,Z3536⟩⟩,⟨⟨Z1074,(R Z5111 u90 90),Z1074,Z1074⟩,⟨Z2025,(R Z5601 u96 96),Z2025,Z2025⟩,⟨(R u127 Z2846 127),Z7107,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3765,(R Z7724 u108 108),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z281,(R Z4244 u84 84),Z281,Z281⟩,⟨Z1290,(R (R Z5265 u84 84) u96 96),Z1290,Z1290⟩,⟨Z2247,(R (R Z6062 u34 34) u98 98),Z2247,Z2247⟩,⟨Z3093,(R (R Z7253 u34 34) u98 98),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z656 79),(R Z4432 u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1496,Z5360,Z1496,Z1496⟩,⟨Z2465,Z6492,Z2465,Z2465⟩,⟨(R u63 Z3265 63),(R (R Z7413 u34 34) u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z887,Z4664,Z887,Z887⟩,⟨(R (R Z1813 u67 67) u100 100),Z5490,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2665,(R (R Z6972 u34 34) u98 98),Z2665,Z2665⟩,⟨Z3593,(R (R Z7589 u34 34) u98 98),Z3593,Z3593⟩⟩,⟨⟨Z1090,(R Z5151 u100 100),Z1090,Z1090⟩,⟨(R u72 Z2065 72),(R (R Z5671 u100 100) u126 126),(R u72 Z2065 72),(R u72 Z2065 72)⟩,⟨Z2885,Z7157,Z2885,Z2885⟩,⟨Z3847,(R (R (R Z7743 u34 34) u98 98) u108 108),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4288,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1307,(R Z5294 u84 84),Z1307,Z1307⟩,⟨Z2328,Z6168,Z2328,Z2328⟩,⟨(R Z3122 u108 108),(R Z7285 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z703,Z4492,Z703,Z703⟩,⟨Z1513,(R Z5379 u100 100),Z1513,Z1513⟩,⟨(R u49 Z2524 49),(R (R Z6548 u34 34) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,(R Z7498 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z4718 u126 126),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1897,(R (R Z5536 u90 90) u96 96),Z1897,Z1897⟩,⟨(R u49 Z2713 49),Z7020,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3654,Z7634,Z3654,Z3654⟩⟩,⟨⟨Z1122,(R (R Z5197 u84 84) u96 96),Z1122,Z1122⟩,⟨Z2109,(R Z5736 u96 96),Z2109,Z2109⟩,⟨(R u49 Z2932 49),Z7187,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3879,(R (R (R Z7761 u34 34) u98 98) u108 108),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4168,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1183,(R Z5220 u84 84),Z1183,Z1183⟩,⟨Z2149,(R (R Z5773 u100 100) u126 126),Z2149,Z2149⟩,⟨Z2994,Z7216,Z2994,Z2994⟩⟩,⟨⟨(R u76 Z486 76),Z4350,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1396,Z5321,Z1396,Z1396⟩,⟨Z2360,(R (R Z6310 u34 34) u98 98),Z2360,Z2360⟩,⟨Z3199,Z7332,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z741 15),(R Z4546 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5415,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2545 49),(R (R Z6891 u34 34) u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3493,(R (R (R (R Z7526 u34 34) u88 88) u98 98) u108 108),Z3493,Z3493⟩⟩,⟨⟨Z1051,Z5082,Z1051,Z1051⟩,⟨Z1978,(R Z5569 u90 90),Z1978,Z1978⟩,⟨(R Z2802 u102 102),(R Z7088 u88 88),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3733,(R (R Z7691 u34 34) u98 98),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4214 u84 84) u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1259,(R Z5244 u84 84),Z1259,Z1259⟩,⟨Z2198,Z5841,Z2198,Z2198⟩,⟨(R u127 Z3051 127),Z7240,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z618,(R Z4396 u90 90),Z618,Z618⟩,⟨Z1471,(R (R Z5339 u90 90) u126 126),Z1471,Z1471⟩,⟨(R (R Z2399 u102 102) u126 126),Z6404,(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨(R u127 Z3252 127),Z7373,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4624,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1765,(R Z5462 u96 96),Z1765,Z1765⟩,⟨(R u113 Z2621 113),(R (R Z6936 u34 34) u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3553,(R Z7564 u88 88),Z3553,Z3553⟩⟩,⟨⟨Z1078,(R Z5128 u100 100),Z1078,Z1078⟩,⟨Z2030,(R Z5611 u100 100),Z2030,Z2030⟩,⟨(R u127 Z2852 127),(R (R Z7118 u34 34) u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3794,Z7729,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u79 (R u72 Z328 72) 79),Z4256,(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1295,(R (R Z5270 u84 84) u100 100),Z1295,Z1295⟩,⟨Z2254,Z6096,Z2254,Z2254⟩,⟨Z3097,(R Z7260 u108 108),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z660 79),Z4448,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1501,(R Z5365 u96 96),Z1501,Z1501⟩,⟨Z2479,Z6522,Z2479,Z2479⟩,⟨(R u63 Z3269 63),(R (R Z7434 u34 34) u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),Z4678,(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨Z1823,Z5506,Z1823,Z1823⟩,⟨Z2670,Z6990,Z2670,Z2670⟩,⟨Z3614,(R (R Z7593 u34 34) u98 98),Z3614,Z3614⟩⟩,⟨⟨Z1094,(R Z5155 u100 100),Z1094,Z1094⟩,⟨Z2083,(R (R Z5710 u96 96) u100 100),Z2083,Z2083⟩,⟨Z2896,Z7169,Z2896,Z2896⟩,⟨Z3860,(R (R Z7747 u34 34) u98 98),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z440 65),Z4298,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1314,(R Z5299 u84 84),Z1314,Z1314⟩,⟨Z2339,Z6186,Z2339,Z2339⟩,⟨(R u63 Z3126 63),Z7291,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z707,(R Z4512 u126 126),Z707,Z707⟩,⟨Z1517,Z5393,Z1517,Z1517⟩,⟨(R u113 Z2528 113),(R (R Z6556 u34 34) u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3345,(R (R (R Z7502 u34 34) u88 88) u98 98),Z3345,Z3345⟩⟩,⟨⟨Z972,(R Z4732 u126 126),Z972,Z972⟩,⟨(R Z1919 u102 102),(R (R (R Z5541 u90 90) u96 96) u126 126),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2732 113),(R Z7039 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3666,Z7642,Z3666,Z3666⟩⟩,⟨⟨(R Z1126 u88 88),(R Z5202 u84 84),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2116,(R (R Z5742 u96 96) u126 126),Z2116,Z2116⟩,⟨(R u113 Z2946 113),(R (R Z7192 u34 34) u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3885,(R (R Z7765 u34 34) u98 98),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4186 u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1189,(R (R (R Z5224 u84 84) u90 90) u96 96),Z1189,Z1189⟩,⟨Z2168,(R Z5780 u100 100),Z2168,Z2168⟩,⟨(R (R Z3014 u90 90) u126 126),Z7221,(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩⟩,⟨⟨Z512,Z4362,Z512,Z512⟩,⟨Z1403,(R Z5326 u126 126),Z1403,Z1403⟩,⟨Z2364,(R Z6354 u88 88),Z2364,Z2364⟩,⟨Z3203,Z7340,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z750 79),(R Z4560 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1627,(R (R Z5421 u90 90) u100 100),Z1627,Z1627⟩,⟨(R u113 Z2568 113),Z6905,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3500,(R (R (R Z7530 u34 34) u88 88) u98 98),Z3500,Z3500⟩⟩,⟨⟨Z1058,(R Z5087 u126 126),Z1058,Z1058⟩,⟨Z1998,(R Z5575 u90 90),Z1998,Z1998⟩,⟨Z2806,Z7096,Z2806,Z2806⟩,⟨Z3756,(R (R Z7695 u34 34) u98 98),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4226 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1277,(R Z5251 u84 84),Z1277,Z1277⟩,⟨(R Z2236 u108 108),Z5860,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3062 127),Z7245,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4408 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1481,Z5348,Z1481,Z1481⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6432 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),(R Z7389 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4636,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1773,(R Z5467 u100 100),Z1773,Z1773⟩,⟨(R u113 Z2632 113),(R Z6947 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3566,Z7569,Z3566,Z3566⟩⟩,⟨⟨Z1082,(R (R Z5138 u96 96) u100 100),Z1082,Z1082⟩,⟨Z2035,Z5634,Z2035,Z2035⟩,⟨Z2872,(R (R Z7128 u34 34) u98 98),Z2872,Z2872⟩,⟨Z3827,(R (R Z7734 u34 34) u98 98),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4266,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1299,(R (R Z5274 u84 84) u100 100),Z1299,Z1299⟩,⟨Z2295,Z6120,Z2295,Z2295⟩,⟨Z3108,Z7269,Z3108,Z3108⟩⟩,⟨⟨Z688,Z4456,Z688,Z688⟩,⟨Z1505,(R Z5369 u96 96),Z1505,Z1505⟩,⟨(R Z2504 u80 80),(R (R Z6534 u34 34) u98 98),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨(R u63 Z3273 63),(R Z7469 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z923,(R Z4692 u126 126),Z923,Z923⟩,⟨(R (R Z1840 u4 4) u34 34),(R Z5519 u90 90),(R (R Z1840 u4 4) u34 34),(R (R Z1840 u4 4) u34 34)⟩,⟨(R Z2694 u100 100),(R (R Z6995 u34 34) u98 98),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3618,(R Z7613 u108 108),Z3618,Z3618⟩⟩,⟨⟨Z1108,(R Z5177 u126 126),Z1108,Z1108⟩,⟨Z2089,(R (R Z5715 u96 96) u100 100),Z2089,Z2089⟩,⟨(R Z2907 u88 88),Z7176,(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3866,(R (R Z7752 u34 34) u98 98),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z449 65),Z4306,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1366,(R Z5308 u84 84),Z1366,Z1366⟩,⟨Z2345,(R (R Z6194 u34 34) u98 98),Z2345,Z2345⟩,⟨(R u127 Z3162 127),(R Z7308 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z717,(R Z4522 u96 96),Z717,Z717⟩,⟨Z1534,Z5398,Z1534,Z1534⟩,⟨(R u113 Z2532 113),(R (R Z6564 u34 34) u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3413,(R Z7509 u88 88),Z3413,Z3413⟩⟩,⟨⟨Z979,(R Z5061 u84 84),Z979,Z979⟩,⟨(R u38 Z1926 38),(R (R Z5546 u90 90) u100 100),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2743 113),(R (R Z7043 u34 34) u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3682,(R (R Z7646 u34 34) u98 98),Z3682,Z3682⟩⟩,⟨⟨Z1130,(R Z5206 u84 84),Z1130,Z1130⟩,⟨Z2128,(R Z5750 u96 96),Z2128,Z2128⟩,⟨(R u113 Z2955 113),(R Z7202 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z4126,Z7774,Z4126,Z4126⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4140,Z7794,(R u1 Z5 1)⟩,⟨Z1155,(R (R Z5211 u84 84) u96 96),Z1155,Z1155⟩,⟨Z2135,(R Z5765 u100 100),Z2135,Z2135⟩,⟨Z2977,(R Z7208 u88 88),Z2977,Z2977⟩⟩,⟨⟨Z476,Z4322,Z476,Z476⟩,⟨Z1382,(R Z5313 u90 90),Z1382,Z1382⟩,⟨Z2352,Z6226,Z2352,Z2352⟩,⟨(R Z3175 u126 126),(R Z7316 u88 88),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4532 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1551 u90 90) u126 126),Z5405,(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨(R u113 Z2537 113),Z6638,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3456,(R Z7515 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R Z995 u4 4),(R Z5070 u84 84),(R Z995 u4 4),(R Z995 u4 4)⟩,⟨(R u38 Z1934 38),(R Z5559 u90 90),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2768,Z7052,Z2768,Z2768⟩,⟨Z3697,(R (R Z7651 u34 34) u98 98),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4194 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1200,(R (R Z5231 u84 84) u90 90),Z1200,Z1200⟩,⟨(R (R Z2184 u98 98) u108 108),(R (R Z5788 u100 100) u126 126),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R u63 Z3019 63),Z7231,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4378 u90 90) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u76 Z1430 76),(R Z5332 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2378,(R Z6370 u88 88),Z2378,Z2378⟩,⟨(R u63 Z3238 63),Z7349,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4574 u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1659,Z5431,Z1659,Z1659⟩,⟨(R u113 Z2576 113),(R Z6912 u108 108),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3521,(R Z7549 u88 88),Z3521,Z3521⟩⟩,⟨⟨Z1070,(R (R Z5104 u90 90) u96 96),Z1070,Z1070⟩,⟨Z2007,(R (R Z5585 u90 90) u126 126),Z2007,Z2007⟩,⟨(R u127 Z2837 127),(R Z7102 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3762,Z7715,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z4238 u84 84),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1286 u90 90),(R (R Z5262 u84 84) u96 96),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2243,Z6032,Z2243,Z2243⟩,⟨Z3086,(R (R Z7250 u34 34) u98 98),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z646 79),Z4422,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1493,(R Z5353 u100 100),Z1493,Z1493⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6456 u34 34) u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3262 127),(R Z7407 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z878,Z4656,Z878,Z878⟩,⟨Z1791,(R (R Z5472 u100 100) u126 126),Z1791,Z1791⟩,⟨Z2645,(R Z6956 u88 88),Z2645,Z2645⟩,⟨Z3579,Z7585,Z3579,Z3579⟩⟩,⟨⟨Z1087,(R (R Z5147 u96 96) u126 126),Z1087,Z1087⟩,⟨(R u38 Z2044 38),(R Z5661 u96 96),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2882,(R (R Z7136 u34 34) u98 98),Z2882,Z2882⟩,⟨Z3832,(R (R Z7740 u34 34) u98 98),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R Z4274 u100 100),(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1304,(R Z5289 u84 84),Z1304,Z1304⟩,⟨Z2321,Z6148,Z2321,Z2321⟩,⟨Z3119,Z7277,Z3119,Z3119⟩⟩,⟨⟨Z696,(R Z4476 u100 100),Z696,Z696⟩,⟨Z1510,(R Z5375 u100 100),Z1510,Z1510⟩,⟨(R u49 Z2514 49),(R (R Z6544 u34 34) u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R (R Z3316 u96 96) u126 126),(R Z7490 u88 88),(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩,⟨⟨Z961,(R Z4708 u126 126),Z961,Z961⟩,⟨(R u38 Z1879 38),(R (R Z5531 u90 90) u126 126),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2700,(R (R Z7000 u34 34) u98 98),Z2700,Z2700⟩,⟨Z3649,(R Z7626 u108 108),Z3649,Z3649⟩⟩,⟨⟨Z1119,(R (R Z5194 u84 84) u90 90),Z1119,Z1119⟩,⟨Z2105,(R Z5732 u96 96),Z2105,Z2105⟩,⟨(R u49 Z2920 49),(R Z7183 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3876,(R (R Z7758 u34 34) u98 98),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4148 u96 96),Z7828,(R u1 Z18 1)⟩,⟨(R Z1177 u88 88),(R Z5216 u84 84),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2142,(R Z5770 u100 100),Z2142,Z2142⟩,⟨Z2984,(R Z7213 u88 88),Z2984,Z2984⟩⟩,⟨⟨(R Z483 u12 12),Z4344,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1393,(R Z5317 u100 100),Z1393,Z1393⟩,⟨(R u38 Z2357 38),Z6292,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3196,Z7321,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z732 15),(R Z4540 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5412,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2541,Z6696,Z2541,Z2541⟩,⟨Z3488,(R (R (R Z7522 u34 34) u88 88) u98 98),Z3488,Z3488⟩⟩,⟨⟨Z1045,(R Z5077 u96 96),Z1045,Z1045⟩,⟨(R u38 Z1944 38),(R Z5564 u90 90),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2792,(R Z7083 u88 88),Z2792,Z2792⟩,⟨Z3716,(R (R Z7688 u34 34) u98 98),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4206 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1208 u8 8),(R (R Z5237 u84 84) u100 100),(R Z1208 u8 8),(R Z1208 u8 8)⟩,⟨Z2189,(R Z5836 u126 126),Z2189,Z2189⟩,⟨(R u127 Z3045 127),Z7237,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R Z4390 u90 90),(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1464,(R Z5336 u90 90),Z1464,Z1464⟩,⟨(R Z2396 u102 102),(R Z6390 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3249 127),(R (R Z7358 u34 34) u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4584 u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5458 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2597 49),(R Z6918 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3545,(R (R Z7559 u88 88) u108 108),Z3545,Z3545⟩⟩,⟨⟨Z1075,(R Z5113 u90 90),Z1075,Z1075⟩,⟨Z2027,(R Z5606 u96 96),Z2027,Z2027⟩,⟨(R u127 Z2847 127),(R (R Z7108 u34 34) u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3769,(R Z7725 u108 108),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u72 Z287 72),(R Z4246 u84 84),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1292,(R (R Z5266 u84 84) u96 96),Z1292,Z1292⟩,⟨Z2248,(R (R Z6064 u34 34) u98 98),Z2248,Z2248⟩,⟨Z3094,(R (R Z7254 u34 34) u98 98),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z657 79),Z4438,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1497,Z5361,Z1497,Z1497⟩,⟨Z2475,(R (R Z6494 u34 34) u98 98),Z2475,Z2475⟩,⟨(R u63 Z3266 63),Z7423,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z888,Z4668,Z888,Z888⟩,⟨(R (R Z1814 u67 67) u100 100),Z5491,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2666,Z6980,Z2666,Z2666⟩,⟨Z3595,(R (R Z7590 u34 34) u98 98),Z3595,Z3595⟩⟩,⟨⟨Z1091,(R Z5152 u100 100),Z1091,Z1091⟩,⟨(R u72 Z2066 72),(R Z5704 u126 126),(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨Z2886,(R Z7163 u108 108),Z2886,Z2886⟩,⟨Z3848,(R (R Z7744 u34 34) u98 98),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4290,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1308,(R Z5295 u84 84),Z1308,Z1308⟩,⟨Z2329,(R Z6178 u88 88),Z2329,Z2329⟩,⟨(R Z3123 u108 108),(R Z7286 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z704,Z4498,Z704,Z704⟩,⟨Z1514,(R Z5380 u100 100),Z1514,Z1514⟩,⟨(R u113 Z2525 113),(R (R (R Z6550 u34 34) u98 98) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3324,(R Z7499 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z4720 u126 126),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1911,(R (R Z5538 u90 90) u96 96),Z1911,Z1911⟩,⟨(R u49 Z2719 49),(R Z7028 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3656,(R Z7638 u108 108),Z3656,Z3656⟩⟩,⟨⟨(R Z1123 u88 88),(R (R Z5198 u84 84) u100 100),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2110,(R (R Z5737 u96 96) u126 126),Z2110,Z2110⟩,⟨Z2935,(R Z7188 u88 88),Z2935,Z2935⟩,⟨Z3880,(R (R (R Z7762 u34 34) u98 98) u108 108),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4172,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1184,(R (R Z5221 u84 84) u126 126),Z1184,Z1184⟩,⟨Z2152,(R Z5775 u100 100),Z2152,Z2152⟩,⟨Z3005,(R (R Z7217 u34 34) u98 98),Z3005,Z3005⟩⟩,⟨⟨(R u76 Z489 76),Z4354,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1398,Z5323,Z1398,Z1398⟩,⟨Z2361,(R (R Z6312 u34 34) u98 98),Z2361,Z2361⟩,⟨Z3200,(R (R Z7333 u34 34) u98 98),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z747 79),(R Z4548 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5416 u126 126),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2546 49),Z6901,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3495,(R (R (R Z7527 u34 34) u88 88) u98 98),Z3495,Z3495⟩⟩,⟨⟨Z1052,Z5083,Z1052,Z1052⟩,⟨Z1983,(R Z5570 u90 90),Z1983,Z1983⟩,⟨(R (R Z2803 u102 102) u126 126),(R Z7092 u88 88),(R (R Z2803 u102 102) u126 126),(R (R Z2803 u102 102) u126 126)⟩,⟨Z3735,(R (R (R Z7692 u34 34) u98 98) u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4216 u84 84) u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1260,(R Z5245 u84 84),Z1260,Z1260⟩,⟨Z2212,Z5848,Z2212,Z2212⟩,⟨(R u127 Z3056 127),Z7241,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4400 u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1478,(R Z5341 u96 96),Z1478,Z1478⟩,⟨(R (R Z2400 u102 102) u126 126),Z6408,(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,⟨(R u127 Z3253 127),Z7374,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4626,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1770,(R (R Z5463 u96 96) u126 126),Z1770,Z1770⟩,⟨(R u113 Z2622 113),Z6939,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3555,(R Z7565 u88 88),Z3555,Z3555⟩⟩,⟨⟨Z1079,Z5134,Z1079,Z1079⟩,⟨(R u38 Z2031 38),(R Z5614 u100 100),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2855,(R Z7123 u108 108),Z2855,Z2855⟩,⟨Z3800,Z7730,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u79 (R u72 Z334 72) 79),(R Z4258 u90 90),(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1296,(R (R Z5271 u84 84) u100 100),Z1296,Z1296⟩,⟨Z2256,Z6100,Z2256,Z2256⟩,⟨Z3099,Z7262,Z3099,Z3099⟩⟩,⟨⟨Z669,Z4450,Z669,Z669⟩,⟨Z1502,(R Z5366 u96 96),Z1502,Z1502⟩,⟨Z2494,Z6526,Z2494,Z2494⟩,⟨(R u63 Z3270 63),Z7442,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z915 u66 66) u90 90),Z4680,(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨Z1824,(R (R Z5510 u90 90) u96 96),Z1824,Z1824⟩,⟨Z2671,(R (R Z6992 u34 34) u98 98),Z2671,Z2671⟩,⟨Z3615,(R (R Z7594 u34 34) u98 98),Z3615,Z3615⟩⟩,⟨⟨Z1095,(R (R Z5156 u100 100) u126 126),Z1095,Z1095⟩,⟨Z2084,(R (R Z5711 u96 96) u100 100),Z2084,Z2084⟩,⟨Z2897,Z7171,Z2897,Z2897⟩,⟨Z3861,(R (R (R Z7749 u34 34) u98 98) u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4300,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1341,(R Z5300 u84 84),Z1341,Z1341⟩,⟨Z2342,Z6188,Z2342,Z2342⟩,⟨(R u63 Z3127 63),(R Z7293 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z714,(R (R Z4514 u96 96) u100 100),Z714,Z714⟩,⟨Z1518,Z5394,Z1518,Z1518⟩,⟨(R u113 Z2529 113),(R (R Z6558 u34 34) u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3375,(R Z7503 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z974,(R Z5057 u84 84),Z974,Z974⟩,⟨(R Z1920 u102 102),(R (R Z5543 u90 90) u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2733 113),Z7040,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3670,(R (R Z7643 u34 34) u98 98),Z3670,Z3670⟩⟩,⟨⟨Z1127,(R Z5203 u84 84),Z1127,Z1127⟩,⟨Z2119,(R (R Z5746 u96 96) u126 126),Z2119,Z2119⟩,⟨(R u113 Z2947 113),Z7195,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3886,(R (R Z7766 u34 34) u98 98),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4188 u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1191,(R (R (R Z5225 u84 84) u90 90) u100 100),Z1191,Z1191⟩,⟨Z2169,(R Z5783 u100 100),Z2169,Z2169⟩,⟨(R Z3015 u90 90),(R Z7222 u108 108),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4366 u126 126),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1405,(R Z5327 u90 90),Z1405,Z1405⟩,⟨(R u38 Z2366 38),(R Z6358 u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3232 63),Z7342,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4562 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1628,(R Z5424 u90 90),Z1628,Z1628⟩,⟨(R u113 Z2569 113),Z6906,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3501,(R Z7538 u88 88),Z3501,Z3501⟩⟩,⟨⟨Z1059,(R Z5088 u90 90),Z1059,Z1059⟩,⟨Z2001,(R Z5579 u90 90),Z2001,Z2001⟩,⟨(R u63 Z2814 63),(R (R Z7097 u34 34) u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3758,(R (R Z7696 u34 34) u98 98),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4228 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1280,(R Z5254 u84 84),Z1280,Z1280⟩,⟨(R Z2237 u108 108),(R Z5867 u126 126),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3063 127),Z7246,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4414 u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1482,Z5349,Z1482,Z1482⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6448,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3258 127),(R Z7400 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4640,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1774,(R Z5468 u100 100),Z1774,Z1774⟩,⟨(R u113 Z2633 113),(R Z6948 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3572,Z7572,Z3572,Z3572⟩⟩,⟨⟨Z1083,(R Z5141 u96 96),Z1083,Z1083⟩,⟨Z2036,Z5635,Z2036,Z2036⟩,⟨Z2875,(R (R Z7131 u34 34) u98 98),Z2875,Z2875⟩,⟨Z3828,(R (R Z7735 u34 34) u98 98),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z380 68) 72),(R Z4269 u96 96),(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨Z1300,(R (R Z5275 u84 84) u100 100),Z1300,Z1300⟩,⟨Z2300,Z6128,Z2300,Z2300⟩,⟨Z3110,Z7270,Z3110,Z3110⟩⟩,⟨⟨Z690,(R Z4466 u126 126),Z690,Z690⟩,⟨Z1506,(R Z5370 u96 96),Z1506,Z1506⟩,⟨(R (R Z2505 u80 80) u108 108),(R (R Z6536 u34 34) u98 98),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨(R u63 Z3274 63),Z7472,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z924,Z4694,Z924,Z924⟩,⟨(R Z1843 u4 4),(R (R Z5521 u90 90) u96 96),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R (R Z6996 u34 34) u98 98) u108 108),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3619,Z7617,Z3619,Z3619⟩⟩,⟨⟨Z1109,(R Z5186 u126 126),Z1109,Z1109⟩,⟨Z2090,(R (R (R Z5716 u96 96) u100 100) u126 126),Z2090,Z2090⟩,⟨(R Z2908 u88 88),Z7177,(R Z2908 u88 88),(R Z2908 u88 88)⟩,⟨Z3868,(R (R Z7753 u34 34) u98 98),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z450 65),Z4308,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1369,(R (R Z5309 u84 84) u126 126),Z1369,Z1369⟩,⟨Z2347,(R (R Z6196 u34 34) u98 98),Z2347,Z2347⟩,⟨(R u127 Z3163 127),(R Z7309 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4524 u96 96),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5399,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2533 113),(R (R Z6566 u34 34) u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3417,(R Z7510 u88 88),Z3417,Z3417⟩⟩,⟨⟨Z981,(R (R Z5062 u84 84) u96 96),Z981,Z981⟩,⟨(R u38 Z1927 38),(R (R Z5547 u90 90) u100 100),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2744 113),Z7044,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3683,(R (R (R Z7647 u34 34) u98 98) u108 108),Z3683,Z3683⟩⟩,⟨⟨Z1141,(R (R Z5207 u84 84) u126 126),Z1141,Z1141⟩,⟨Z2130,(R (R Z5751 u96 96) u126 126),Z2130,Z2130⟩,⟨(R u113 Z2956 113),(R Z7203 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z4130,(R Z7777 u108 108),Z4130,Z4130⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4142,Z7799,(R u1 Z6 1)⟩,⟨Z1167,(R (R Z5212 u84 84) u100 100),Z1167,Z1167⟩,⟨Z2136,(R (R Z5767 u100 100) u126 126),Z2136,Z2136⟩,⟨Z2978,(R (R Z7210 u88 88) u108 108),Z2978,Z2978⟩⟩,⟨⟨Z478,(R Z4326 u96 96),Z478,Z478⟩,⟨Z1388,Z5314,Z1388,Z1388⟩,⟨(R u38 Z2353 38),Z6232,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3184,(R Z7317 u88 88),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z727 15),(R Z4534 u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R (R Z1552 u90 90) u96 96) u126 126),Z5406,(R (R (R Z1552 u90 90) u96 96) u126 126),(R (R (R Z1552 u90 90) u96 96) u126 126)⟩,⟨(R u113 Z2538 113),Z6672,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3458,(R Z7518 u88 88),Z3458,Z3458⟩⟩,⟨⟨Z1023,Z5073,Z1023,Z1023⟩,⟨(R u38 Z1938 38),(R Z5560 u90 90),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u38 Z2769 38),(R Z7054 u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3703,Z7658,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),(R Z4196 u84 84),(R Z113 u4 4),(R Z113 u4 4)⟩,⟨(R Z1203 u8 8),(R (R Z5232 u84 84) u90 90),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨(R (R Z2186 u98 98) u108 108),Z5817,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u63 Z3024 63),(R Z7233 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4380 u90 90) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5333 u90 90),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2381,(R Z6372 u88 88),Z2381,Z2381⟩,⟨(R u63 Z3241 63),Z7350,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u80 80),(R Z4576 u100 100),(R (R u79 Z757 79) u80 80),(R (R u79 Z757 79) u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5454 u96 96) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2593 u98 98),Z6914,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3524,(R Z7550 u88 88),Z3524,Z3524⟩⟩,⟨⟨Z1071,(R (R Z5105 u90 90) u100 100),Z1071,Z1071⟩,⟨Z2009,(R (R Z5586 u90 90) u126 126),Z2009,Z2009⟩,⟨(R u127 Z2840 127),Z7104,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3763,Z7716,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u72 Z275 72),(R Z4240 u84 84),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1287,(R (R Z5263 u84 84) u96 96),Z1287,Z1287⟩,⟨Z2244,(R Z6046 u88 88),Z2244,Z2244⟩,⟨Z3087,(R (R Z7251 u34 34) u98 98),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z647 79),(R Z4426 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1494,Z5356,Z1494,Z1494⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6474 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3263 127),(R Z7409 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z885,Z4658,Z885,Z885⟩,⟨Z1808,Z5485,Z1808,Z1808⟩,⟨Z2647,(R Z6957 u88 88),Z2647,Z2647⟩,⟨Z3589,Z7587,Z3589,Z3589⟩⟩,⟨⟨Z1088,(R Z5149 u100 100),Z1088,Z1088⟩,⟨Z2047,(R (R Z5662 u96 96) u126 126),Z2047,Z2047⟩,⟨Z2883,Z7143,Z2883,Z2883⟩,⟨Z3841,(R (R Z7741 u34 34) u98 98),Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z406,(R Z4276 u100 100),Z406,Z406⟩,⟨Z1305,(R Z5292 u84 84),Z1305,Z1305⟩,⟨Z2326,Z6156,Z2326,Z2326⟩,⟨(R Z3120 u108 108),(R Z7283 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z697,Z4482,Z697,Z697⟩,⟨Z1511,(R Z5376 u100 100),Z1511,Z1511⟩,⟨(R u49 Z2515 49),(R (R Z6545 u34 34) u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3317,(R (R (R Z7491 u34 34) u88 88) u98 98),Z3317,Z3317⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z4712,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1886,(R (R (R Z5532 u90 90) u96 96) u100 100),Z1886,Z1886⟩,⟨(R u49 Z2706 49),Z7007,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3651,Z7631,Z3651,Z3651⟩⟩,⟨⟨Z1120,(R Z5195 u84 84),Z1120,Z1120⟩,⟨Z2107,(R Z5734 u96 96),Z2107,Z2107⟩,⟨(R u49 Z2921 49),Z7185,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3877,(R (R (R Z7759 u34 34) u98 98) u108 108),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4152 u100 100),Z7839,(R u65 Z28 65)⟩,⟨(R Z1179 u88 88),(R Z5218 u84 84),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2143,(R Z5771 u100 100),Z2143,Z2143⟩,⟨Z2989,(R Z7214 u88 88),Z2989,Z2989⟩⟩,⟨⟨Z484,Z4346,Z484,Z484⟩,⟨Z1394,Z5319,Z1394,Z1394⟩,⟨Z2358,(R Z6294 u88 88),Z2358,Z2358⟩,⟨Z3197,(R (R Z7322 u34 34) u98 98),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z734 15),(R Z4542 u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5413,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2542 49),Z6700,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3489,(R (R (R Z7523 u34 34) u88 88) u98 98),Z3489,Z3489⟩⟩,⟨⟨Z1046,(R Z5078 u100 100),Z1046,Z1046⟩,⟨(R u38 Z1948 38),(R Z5566 u90 90),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R (R Z2800 u102 102) u126 126),(R Z7084 u88 88),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,⟨Z3719,(R (R Z7689 u34 34) u98 98),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4210 u84 84) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1235,(R Z5240 u84 84),Z1235,Z1235⟩,⟨Z2191,Z5839,Z2191,Z2191⟩,⟨(R u127 Z3049 127),(R (R Z7238 u34 34) u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),(R Z4392 u90 90),(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1469,(R Z5337 u90 90),Z1469,Z1469⟩,⟨(R Z2397 u126 126),(R Z6394 u88 88),(R Z2397 u126 126),(R Z2397 u126 126)⟩,⟨(R u127 Z3250 127),(R (R Z7359 u34 34) u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z811,(R (R Z4588 u100 100) u126 126),Z811,Z811⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5460 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2598 49),(R Z6932 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3546,(R (R Z7560 u88 88) u108 108),Z3546,Z3546⟩⟩,⟨⟨Z1076,(R (R Z5114 u90 90) u126 126),Z1076,Z1076⟩,⟨Z2028,(R (R Z5607 u96 96) u126 126),Z2028,Z2028⟩,⟨(R u127 Z2849 127),Z7115,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3774,(R Z7726 u108 108),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),(R (R Z4250 u84 84) u126 126),(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,⟨Z1293,(R (R (R Z5267 u84 84) u96 96) u126 126),Z1293,Z1293⟩,⟨Z2250,Z6088,Z2250,Z2250⟩,⟨Z3095,(R (R Z7255 u34 34) u98 98),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z658 79),Z4444,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1499,(R Z5362 u126 126),Z1499,Z1499⟩,⟨Z2477,(R (R Z6496 u34 34) u98 98),Z2477,Z2477⟩,⟨(R u63 Z3267 63),(R (R Z7424 u34 34) u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z889,(R Z4672 u126 126),Z889,Z889⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5502 u126 126),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2667,(R (R Z6982 u34 34) u98 98),Z2667,Z2667⟩,⟨Z3596,(R (R Z7591 u34 34) u98 98),Z3596,Z3596⟩⟩,⟨⟨Z1092,(R Z5153 u100 100),Z1092,Z1092⟩,⟨(R u72 Z2076 72),(R Z5706 u126 126),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2888,(R Z7164 u108 108),Z2888,Z2888⟩,⟨Z3854,(R (R Z7745 u34 34) u98 98),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4294,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1310,(R Z5296 u84 84),Z1310,Z1310⟩,⟨Z2330,(R Z6180 u88 88),Z2330,Z2330⟩,⟨Z3124,Z7288,Z3124,Z3124⟩⟩,⟨⟨Z705,Z4500,Z705,Z705⟩,⟨Z1515,(R (R Z5381 u100 100) u126 126),Z1515,Z1515⟩,⟨(R u113 Z2526 113),(R (R (R Z6552 u34 34) u98 98) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3325,(R Z7500 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R Z969 u67 67),Z4724,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1912,(R (R Z5539 u90 90) u96 96),Z1912,Z1912⟩,⟨(R u113 Z2727 113),(R Z7029 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3658,Z7640,Z3658,Z3658⟩⟩,⟨⟨(R Z1124 u88 88),(R Z5200 u84 84),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2112,(R Z5740 u96 96),Z2112,Z2112⟩,⟨(R u113 Z2940 113),Z7190,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3881,(R (R Z7763 u34 34) u98 98),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4174,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1186,(R (R Z5222 u84 84) u90 90),Z1186,Z1186⟩,⟨Z2155,(R Z5776 u100 100),Z2155,Z2155⟩,⟨(R Z3012 u126 126),Z7218,(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R u76 Z498 76),Z4358,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1399,Z5324,Z1399,Z1399⟩,⟨(R u38 Z2362 38),(R Z6332 u108 108),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3201,Z7336,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4550 u96 96) u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5419 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2548 49),Z6902,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3496,(R (R (R Z7528 u34 34) u88 88) u98 98),Z3496,Z3496⟩⟩,⟨⟨Z1053,Z5085,Z1053,Z1053⟩,⟨Z1989,(R (R Z5571 u90 90) u126 126),Z1989,Z1989⟩,⟨(R (R Z2804 u102 102) u126 126),(R Z7093 u88 88),(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩,⟨Z3738,(R (R Z7693 u34 34) u98 98),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4222 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1273,(R (R Z5247 u84 84) u96 96),Z1273,Z1273⟩,⟨Z2214,Z5850,Z2214,Z2214⟩,⟨(R u127 Z3057 127),(R Z7243 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4404 u90 90),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1479,(R Z5342 u100 100),Z1479,Z1479⟩,⟨Z2401,(R (R Z6410 u34 34) u98 98),Z2401,Z2401⟩,⟨(R u127 Z3254 127),(R Z7378 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4628,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1771,(R Z5465 u100 100),Z1771,Z1771⟩,⟨(R u113 Z2623 113),(R Z6941 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3557,Z7567,Z3557,Z3557⟩⟩,⟨⟨Z1080,Z5136,Z1080,Z1080⟩,⟨(R u38 Z2032 38),(R Z5615 u100 100),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2859,Z7125,Z2859,Z2859⟩,⟨Z3823,Z7731,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u79 (R u72 Z335 72) 79),(R Z4260 u90 90),(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1297,(R (R Z5272 u84 84) u100 100),Z1297,Z1297⟩,⟨Z2259,Z6104,Z2259,Z2259⟩,⟨Z3101,Z7263,Z3101,Z3101⟩⟩,⟨⟨Z671,Z4452,Z671,Z671⟩,⟨Z1503,(R Z5367 u96 96),Z1503,Z1503⟩,⟨(R (R Z2502 u80 80) u108 108),Z6528,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨(R u63 Z3271 63),(R (R Z7446 u34 34) u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z917,Z4684,Z917,Z917⟩,⟨Z1826,(R (R Z5511 u90 90) u100 100),Z1826,Z1826⟩,⟨Z2678,(R (R Z6993 u34 34) u98 98),Z2678,Z2678⟩,⟨Z3616,(R (R Z7596 u34 34) u98 98),Z3616,Z3616⟩⟩,⟨⟨Z1096,Z5168,Z1096,Z1096⟩,⟨Z2086,(R (R Z5713 u96 96) u100 100),Z2086,Z2086⟩,⟨Z2899,(R Z7174 u88 88),Z2899,Z2899⟩,⟨Z3863,(R (R Z7750 u34 34) u98 98),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z446 65),Z4302,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1343,(R Z5301 u84 84),Z1343,Z1343⟩,⟨Z2343,Z6190,Z2343,Z2343⟩,⟨(R u63 Z3128 63),Z7296,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z715,(R (R Z4515 u96 96) u100 100),Z715,Z715⟩,⟨Z1519,(R Z5396 u126 126),Z1519,Z1519⟩,⟨(R u113 Z2530 113),(R (R Z6560 u34 34) u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3378,(R Z7505 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z975,(R Z5058 u84 84),Z975,Z975⟩,⟨(R Z1922 u102 102),(R (R Z5544 u90 90) u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2738 113),Z7041,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3672,(R (R Z7644 u34 34) u98 98),Z3672,Z3672⟩⟩,⟨⟨(R Z1128 u88 88),(R Z5204 u84 84),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2122,(R Z5747 u96 96),Z2122,Z2122⟩,⟨(R u113 Z2952 113),(R Z7197 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3927,(R (R Z7767 u34 34) u98 98),Z3927,Z3927⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4190 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1193,(R (R Z5227 u84 84) u90 90),Z1193,Z1193⟩,⟨Z2172,(R Z5784 u100 100),Z2172,Z2172⟩,⟨(R (R Z3016 u90 90) u126 126),Z7224,(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4370 u90 90),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1407,(R Z5328 u90 90),Z1407,Z1407⟩,⟨Z2367,(R Z6359 u88 88),Z2367,Z2367⟩,⟨(R u63 Z3233 63),Z7344,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4564 u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1629,(R Z5428 u90 90),Z1629,Z1629⟩,⟨(R u113 Z2571 113),(R (R Z6907 u34 34) u98 98),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3510,(R Z7544 u88 88),Z3510,Z3510⟩⟩,⟨⟨Z1063,Z5090,Z1063,Z1063⟩,⟨Z2002,(R Z5581 u90 90),Z2002,Z2002⟩,⟨(R u63 Z2815 63),Z7098,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3759,Z7703,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4230 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1282 u90 90),(R (R (R Z5258 u84 84) u96 96) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2238 u108 108),Z5869,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3068,Z7247,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z632 15),(R Z4416 u90 90),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1483,Z5350,Z1483,Z1483⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6450,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),(R Z7403 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4646 u126 126),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1775,(R Z5469 u100 100),Z1775,Z1775⟩,⟨(R u113 Z2634 113),(R (R (R Z6949 u34 34) u88 88) u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3574,Z7575,Z3574,Z3574⟩⟩,⟨⟨Z1084,(R Z5144 u96 96),Z1084,Z1084⟩,⟨Z2038,Z5636,Z2038,Z2038⟩,⟨Z2878,(R (R (R Z7132 u34 34) u98 98) u108 108),Z2878,Z2878⟩,⟨Z3829,(R (R (R Z7736 u34 34) u98 98) u108 108),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u72 Z383 72),(R Z4270 u96 96),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1301,(R (R (R Z5276 u84 84) u100 100) u126 126),Z1301,Z1301⟩,⟨Z2312,(R (R Z6130 u34 34) u98 98),Z2312,Z2312⟩,⟨Z3112,(R Z7273 u108 108),Z3112,Z3112⟩⟩,⟨⟨Z692,(R Z4468 u126 126),Z692,Z692⟩,⟨Z1507,(R Z5371 u96 96),Z1507,Z1507⟩,⟨(R u49 Z2509 49),(R (R Z6538 u34 34) u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3295 127),(R Z7481 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z935,Z4696,Z935,Z935⟩,⟨Z1871,(R (R Z5522 u90 90) u100 100),Z1871,Z1871⟩,⟨(R (R Z2697 u84 84) u100 100),(R (R Z6997 u34 34) u98 98),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3620,Z7622,Z3620,Z3620⟩⟩,⟨⟨Z1110,Z5187,Z1110,Z1110⟩,⟨Z2093,(R Z5728 u96 96),Z2093,Z2093⟩,⟨(R Z2909 u88 88),(R (R Z7178 u34 34) u98 98),(R Z2909 u88 88),(R Z2909 u88 88)⟩,⟨Z3873,(R (R (R Z7754 u34 34) u98 98) u108 108),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z452 65),(R Z4310 u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1375,(R Z5310 u84 84),Z1375,Z1375⟩,⟨Z2348,Z6200,Z2348,Z2348⟩,⟨(R u127 Z3164 127),(R (R (R Z7310 u34 34) u88 88) u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4526 u96 96),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R (R Z1548 u90 90) u96 96) u126 126),Z5400,(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R (R Z1548 u90 90) u96 96) u126 126)⟩,⟨(R u113 Z2534 113),(R (R Z6568 u34 34) u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3418,(R Z7511 u88 88),Z3418,Z3418⟩⟩,⟨⟨Z983,(R (R Z5063 u84 84) u100 100),Z983,Z983⟩,⟨(R u38 Z1928 38),(R (R Z5548 u90 90) u100 100),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2745 113),Z7046,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3684,(R (R Z7648 u34 34) u98 98),Z3684,Z3684⟩⟩,⟨⟨Z1142,(R (R Z5208 u84 84) u90 90),Z1142,Z1142⟩,⟨Z2131,(R (R Z5752 u96 96) u126 126),Z2131,Z2131⟩,⟨(R u113 Z2958 113),(R Z7204 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨(R Z4134 u90 90),(R Z7788 u108 108),(R Z4134 u90 90),(R Z4134 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4144,Z7806,(R u1 Z9 1)⟩,⟨Z1168,(R Z5214 u84 84),Z1168,Z1168⟩,⟨Z2139,(R Z5768 u100 100),Z2139,Z2139⟩,⟨Z2981,(R Z7211 u88 88),Z2981,Z2981⟩⟩,⟨⟨(R Z481 u12 12),(R Z4328 u96 96),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1390,Z5315,Z1390,Z1390⟩,⟨Z2355,(R (R Z6254 u34 34) u98 98),Z2355,Z2355⟩,⟨Z3194,(R Z7319 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z728 15),(R Z4536 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1553,(R Z5407 u126 126),Z1553,Z1553⟩,⟨(R u113 Z2539 113),(R Z6684 u108 108),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3465,(R Z7519 u88 88),Z3465,Z3465⟩⟩,⟨⟨Z1025,(R Z5074 u90 90),Z1025,Z1025⟩,⟨(R u38 Z1939 38),(R Z5562 u90 90),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u38 Z2773 38),Z7057,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3706,(R Z7668 u108 108),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4198 u84 84) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1204,(R (R Z5233 u84 84) u90 90),Z1204,Z1204⟩,⟨(R Z2187 u98 98),Z5819,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u63 Z3025 63),Z7235,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4382 u90 90) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1447,(R Z5334 u90 90),Z1447,Z1447⟩,⟨Z2387,(R Z6374 u88 88),Z2387,Z2387⟩,⟨(R u63 Z3247 63),Z7351,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4578 u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5456 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2594,Z6915,Z2594,Z2594⟩,⟨Z3525,(R Z7551 u88 88),Z3525,Z3525⟩⟩,⟨⟨Z1072,(R Z5108 u90 90),Z1072,Z1072⟩,⟨Z2024,(R (R Z5598 u96 96) u100 100),Z2024,Z2024⟩,⟨(R u127 Z2841 127),Z7106,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3764,(R Z7723 u108 108),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u72 Z276 72),(R Z4242 u84 84),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1289,(R (R Z5264 u84 84) u96 96),Z1289,Z1289⟩,⟨Z2245,(R Z6048 u88 88),Z2245,Z2245⟩,⟨Z3091,(R (R (R Z7252 u34 34) u98 98) u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z648 79),(R Z4430 u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1495,Z5359,Z1495,Z1495⟩,⟨Z2454,(R Z6476 u108 108),Z2454,Z2454⟩,⟨Z3264,Z7411,Z3264,Z3264⟩⟩,⟨⟨Z886,Z4660,Z886,Z886⟩,⟨(R Z1812 u100 100),Z5488,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2664,Z6971,Z2664,Z2664⟩,⟨Z3591,(R (R Z7588 u34 34) u98 98),Z3591,Z3591⟩⟩,⟨⟨Z1089,(R Z5150 u100 100),Z1089,Z1089⟩,⟨Z2064,(R Z5669 u100 100),Z2064,Z2064⟩,⟨Z2884,Z7144,Z2884,Z2884⟩,⟨Z3842,(R (R Z7742 u34 34) u98 98),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4286,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1306,(R Z5293 u84 84),Z1306,Z1306⟩,⟨Z2327,Z6164,Z2327,Z2327⟩,⟨(R Z3121 u108 108),(R Z7284 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z702,Z4488,Z702,Z702⟩,⟨Z1512,(R Z5378 u100 100),Z1512,Z1512⟩,⟨(R u49 Z2518 49),(R (R Z6546 u34 34) u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3318,(R Z7494 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R Z965 u84 84),Z4716,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1891,(R (R Z5535 u90 90) u96 96),Z1891,Z1891⟩,⟨(R u49 Z2707 49),(R Z7017 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3652,(R (R Z7633 u34 34) u98 98),Z3652,Z3652⟩⟩,⟨⟨Z1121,(R Z5196 u84 84),Z1121,Z1121⟩,⟨Z2108,(R Z5735 u96 96),Z2108,Z2108⟩,⟨(R u49 Z2930 49),Z7186,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3878,(R (R (R Z7760 u34 34) u98 98) u108 108),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4164,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1180 u88 88),(R Z5219 u84 84),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2146,(R Z5772 u100 100),Z2146,Z2146⟩,⟨Z2991,Z7215,Z2991,Z2991⟩⟩,⟨⟨(R Z485 u12 12),Z4348,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1395,Z5320,Z1395,Z1395⟩,⟨(R u38 Z2359 38),Z6300,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3198,Z7331,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z735 15),(R Z4544 u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5414 u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2543 49),Z6712,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3491,(R (R (R Z7524 u34 34) u88 88) u98 98),Z3491,Z3491⟩⟩,⟨⟨Z1048,Z5081,Z1048,Z1048⟩,⟨Z1977,(R Z5568 u90 90),Z1977,Z1977⟩,⟨(R Z2801 u126 126),(R (R (R Z7085 u34 34) u88 88) u98 98),(R Z2801 u126 126),(R Z2801 u126 126)⟩,⟨Z3726,(R (R Z7690 u34 34) u98 98),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4212 u84 84) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1236,(R Z5243 u84 84),Z1236,Z1236⟩,⟨Z2197,Z5840,Z2197,Z2197⟩,⟨(R u127 Z3050 127),Z7239,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),(R Z4394 u90 90),(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨Z1470,(R Z5338 u90 90),Z1470,Z1470⟩,⟨(R (R Z2398 u102 102) u126 126),(R Z6396 u88 88),(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨(R u127 Z3251 127),(R (R Z7360 u34 34) u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4622,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5461 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2610 49),Z6935,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3547,(R Z7562 u88 88),Z3547,Z3547⟩⟩,⟨⟨Z1077,(R Z5127 u96 96),Z1077,Z1077⟩,⟨Z2029,(R Z5610 u100 100),Z2029,Z2029⟩,⟨(R u127 Z2850 127),Z7117,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3793,Z7728,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u15 Z320 15),Z4254,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1294,(R (R Z5269 u84 84) u100 100),Z1294,Z1294⟩,⟨Z2253,Z6090,Z2253,Z2253⟩,⟨Z3096,(R (R Z7256 u34 34) u98 98),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z659 79),Z4446,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1500,(R (R Z5363 u96 96) u100 100),Z1500,Z1500⟩,⟨Z2478,Z6520,Z2478,Z2478⟩,⟨(R u63 Z3268 63),Z7433,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R (R Z911 u66 66) u84 84) u90 90),Z4676,(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨(R Z1817 u67 67),Z5503,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2669,(R Z6987 u108 108),Z2669,Z2669⟩,⟨Z3613,(R (R (R Z7592 u34 34) u98 98) u108 108),Z3613,Z3613⟩⟩,⟨⟨Z1093,(R Z5154 u100 100),Z1093,Z1093⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R Z5709 u96 96) u100 100),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2891,(R Z7166 u108 108),Z2891,Z2891⟩,⟨Z3858,(R (R Z7746 u34 34) u98 98),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4296,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1311,(R (R Z5297 u84 84) u126 126),Z1311,Z1311⟩,⟨Z2338,Z6184,Z2338,Z2338⟩,⟨(R u63 Z3125 63),Z7290,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z706,(R Z4510 u126 126),Z706,Z706⟩,⟨Z1516,Z5390,Z1516,Z1516⟩,⟨(R u113 Z2527 113),(R (R Z6554 u34 34) u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3327,(R Z7501 u88 88),Z3327,Z3327⟩⟩,⟨⟨Z971,(R Z4726 u126 126),Z971,Z971⟩,⟨(R Z1918 u102 102),(R (R Z5540 u90 90) u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2731 113),Z7034,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3661,Z7641,Z3661,Z3661⟩⟩,⟨⟨(R Z1125 u88 88),(R Z5201 u84 84),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2113,(R Z5741 u96 96),Z2113,Z2113⟩,⟨(R u113 Z2943 113),Z7191,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3882,(R (R Z7764 u34 34) u98 98),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4176,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1187,(R (R Z5223 u84 84) u90 90),Z1187,Z1187⟩,⟨(R Z2158 u34 34),(R Z5777 u100 100),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R (R Z3013 u90 90) u126 126),Z7220,(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z4360,(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,⟨Z1401,Z5325,Z1401,Z1401⟩,⟨(R u38 Z2363 38),(R Z6350 u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3202,(R Z7338 u108 108),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4552 u96 96) u126 126),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1617,(R (R Z5420 u90 90) u96 96),Z1617,Z1617⟩,⟨(R u49 Z2550 49),(R Z6903 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3498,(R (R (R Z7529 u34 34) u88 88) u98 98),Z3498,Z3498⟩⟩,⟨⟨Z1057,Z5086,Z1057,Z1057⟩,⟨Z1990,(R Z5573 u90 90),Z1990,Z1990⟩,⟨(R (R Z2805 u102 102) u126 126),(R Z7094 u88 88),(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩,⟨Z3739,(R (R Z7694 u34 34) u98 98),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4224 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1274,(R (R Z5248 u84 84) u100 100),Z1274,Z1274⟩,⟨Z2229,Z5857,Z2229,Z2229⟩,⟨(R u127 Z3061 127),Z7244,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4406 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1480,Z5345,Z1480,Z1480⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6412 u34 34) u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3255 127),Z7380,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4634,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1772,(R Z5466 u100 100),Z1772,Z1772⟩,⟨(R u113 Z2624 113),Z6944,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3563,(R (R Z7568 u34 34) u98 98),Z3563,Z3563⟩⟩,⟨⟨Z1081,(R Z5137 u126 126),Z1081,Z1081⟩,⟨(R u38 Z2033 38),Z5625,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2871,Z7127,Z2871,Z2871⟩,⟨Z3826,(R (R Z7733 u34 34) u98 98),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4262,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1298,(R (R Z5273 u84 84) u100 100),Z1298,Z1298⟩,⟨(R Z2264 u12 12),(R Z6114 u88 88),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3106,Z7264,Z3106,Z3106⟩⟩,⟨⟨Z679,Z4454,Z679,Z679⟩,⟨Z1504,(R Z5368 u96 96),Z1504,Z1504⟩,⟨(R (R Z2503 u80 80) u108 108),Z6532,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨(R u63 Z3272 63),(R (R (R Z7448 u34 34) u98 98) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z922,Z4688,Z922,Z922⟩,⟨Z1835,(R Z5514 u90 90),Z1835,Z1835⟩,⟨Z2684,(R (R Z6994 u34 34) u98 98),Z2684,Z2684⟩,⟨Z3617,Z7604,Z3617,Z3617⟩⟩,⟨⟨Z1107,Z5169,Z1107,Z1107⟩,⟨Z2087,(R (R Z5714 u96 96) u100 100),Z2087,Z2087⟩,⟨Z2902,Z7175,Z2902,Z2902⟩,⟨Z3864,(R (R Z7751 u34 34) u98 98),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z447 65),Z4304,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1364,(R Z5307 u84 84),Z1364,Z1364⟩,⟨Z2344,Z6192,Z2344,Z2344⟩,⟨(R u63 Z3140 63),(R Z7307 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z716,(R (R Z4516 u96 96) u100 100),Z716,Z716⟩,⟨Z1520,Z5397,Z1520,Z1520⟩,⟨(R u113 Z2531 113),(R (R Z6562 u34 34) u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3412,(R (R Z7507 u88 88) u108 108),Z3412,Z3412⟩⟩,⟨⟨Z977,(R (R Z5059 u84 84) u90 90),Z977,Z977⟩,⟨Z1923,(R (R Z5545 u90 90) u100 100),Z1923,Z1923⟩,⟨(R u113 Z2739 113),Z7042,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3680,(R (R Z7645 u34 34) u98 98),Z3680,Z3680⟩⟩,⟨⟨Z1129,(R Z5205 u84 84),Z1129,Z1129⟩,⟨Z2125,(R (R Z5749 u96 96) u126 126),Z2125,Z2125⟩,⟨(R u113 Z2953 113),Z7200,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨(R Z4122 u84 84),(R (R Z7768 u34 34) u98 98),(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4191 u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1195,(R (R Z5228 u84 84) u90 90),Z1195,Z1195⟩,⟨Z2181,(R (R Z5785 u100 100) u126 126),Z2181,Z2181⟩,⟨(R (R Z3017 u90 90) u126 126),Z7226,(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4374 u90 90),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1409,(R (R Z5329 u90 90) u96 96),Z1409,Z1409⟩,⟨(R u38 Z2368 38),(R (R (R Z6362 u34 34) u88 88) u98 98),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3234 63),Z7345,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4568 u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1630,(R Z5429 u90 90),Z1630,Z1630⟩,⟨(R u113 Z2572 113),Z6908,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3517,(R Z7545 u88 88),Z3517,Z3517⟩⟩,⟨⟨Z1065,(R Z5091 u96 96),Z1065,Z1065⟩,⟨Z2004,(R Z5582 u90 90),Z2004,Z2004⟩,⟨(R u63 Z2826 63),Z7100,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3760,Z7706,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z244,(R Z4232 u84 84),Z244,Z244⟩,⟨(R Z1283 u90 90),(R (R Z5260 u84 84) u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2240 u108 108),(R Z5870 u126 126),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3071,(R (R Z7248 u34 34) u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4418 u90 90) u126 126),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1490,(R Z5351 u126 126),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6452,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3260 127),(R Z7404 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z864,Z4650,Z864,Z864⟩,⟨Z1783,(R Z5470 u100 100),Z1783,Z1783⟩,⟨(R u113 Z2635 113),(R Z6952 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3575,Z7577,Z3575,Z3575⟩⟩,⟨⟨Z1085,(R Z5145 u96 96),Z1085,Z1085⟩,⟨(R u38 Z2041 38),(R (R Z5653 u96 96) u100 100),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2880,(R (R Z7133 u34 34) u98 98),Z2880,Z2880⟩,⟨Z3830,(R (R Z7738 u34 34) u98 98),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z386 68) 72),(R Z4271 u96 96),(R u72 (R u68 Z386 68) 72),(R u72 (R u68 Z386 68) 72)⟩,⟨Z1302,(R Z5285 u84 84),Z1302,Z1302⟩,⟨Z2318,(R (R Z6132 u34 34) u98 98),Z2318,Z2318⟩,⟨Z3115,Z7275,Z3115,Z3115⟩⟩,⟨⟨Z694,(R Z4470 u96 96),Z694,Z694⟩,⟨Z1508,(R (R Z5372 u96 96) u126 126),Z1508,Z1508⟩,⟨(R u49 Z2510 49),(R (R Z6540 u34 34) u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3296 127),Z7484,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z939,Z4700,Z939,Z939⟩,⟨(R u38 Z1873 38),(R Z5528 u90 90),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R Z2698 u84 84) u100 100),(R (R Z6998 u34 34) u98 98),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3642,(R Z7623 u108 108),Z3642,Z3642⟩⟩,⟨⟨Z1111,(R Z5192 u126 126),Z1111,Z1111⟩,⟨Z2095,(R Z5729 u96 96),Z2095,Z2095⟩,⟨(R Z2910 u88 88),Z7180,(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨Z3874,(R (R Z7755 u34 34) u98 98),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z455,(R Z4314 u90 90),Z455,Z455⟩,⟨Z1376,(R (R Z5311 u84 84) u126 126),Z1376,Z1376⟩,⟨(R u38 Z2350 38),Z6212,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3165 127),(R Z7313 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4528 u96 96),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R (R Z1549 u90 90) u96 96) u126 126),Z5401,(R (R (R Z1549 u90 90) u96 96) u126 126),(R (R (R Z1549 u90 90) u96 96) u126 126)⟩,⟨(R u113 Z2535 113),Z6600,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3451,(R (R (R Z7512 u34 34) u88 88) u98 98),Z3451,Z3451⟩⟩,⟨⟨Z985,(R Z5066 u84 84),Z985,Z985⟩,⟨(R u38 Z1932 38),(R (R Z5549 u90 90) u100 100),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2753,(R Z7048 u108 108),Z2753,Z2753⟩,⟨Z3686,(R (R Z7649 u34 34) u98 98),Z3686,Z3686⟩⟩,⟨⟨Z1153,(R Z5209 u84 84),Z1153,Z1153⟩,⟨Z2133,(R Z5761 u100 100),Z2133,Z2133⟩,⟨Z2961,(R (R (R Z7205 u34 34) u88 88) u98 98),Z2961,Z2961⟩,⟨(R Z4136 u90 90),(R Z7789 u108 108),(R Z4136 u90 90),(R Z4136 u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28335 ok28335)
