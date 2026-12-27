import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s19875 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864774695634173976) (lf 57349) (lf 57349)) (node (lf 131954281660560) (lf 9150593984532266614870) (lf 131954281660560) (lf 131954281660560)) (node (lf 1826911) (lf 1098955282677268492) (lf 1826911) (lf 1826911)) (lf 3473695)) (node (node (lf 9887652997285959254020) (lf 7084387479601361141788) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8389140525) (lf 860280997248581652) (lf 8389140525) (lf 8389140525)) (node (lf 16846266603) (lf 990899676335603748) (lf 16846266603) (lf 16846266603)) (lf 3473761)) (node (node (lf 10268893319) (lf 963880277192015916) (lf 10268893319) (lf 10268893319)) (node (lf 58829979639883) (lf 882798991828877354) (lf 58829979639883) (lf 58829979639883)) (lf 13724936103172250681444) (lf 1134996726765027356)) (node (node (lf 2214830097) (lf 8265069186607118663734) (lf 2214830097) (lf 2214830097)) (node (lf 1089990970752647314) (lf 129749620686943) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 115457138689183988937637950) (lf 14362894422))) (node (node (node (lf 7158066364012550996100) (lf 927825091356950552) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 29140480991253) (lf 122607492284424) (lf 29140480991253) (lf 29140480991253)) (node (lf 942187) (lf 8707754992490189996044) (lf 942187) (lf 942187)) (lf 3440943)) (node (node (lf 11745222795) (lf 113260167282716) (lf 11745222795) (lf 11745222795)) (node (lf 2105537) (lf 81370840555540) (lf 2105537) (lf 2105537)) (node (lf 139104396091627) (lf 129749620686886) (lf 139104396091627) (lf 139104396091627)) (lf 3260781)) (node (node (lf 1269787) (lf 1008926169741606956) (lf 1269787) (lf 1269787)) (node (lf 14832722061) (lf 909834889686761540) (lf 14832722061) (lf 14832722061)) (lf 16577880279) (lf 131952334995500)) (node (node (lf 8265006124671490523280) (lf 119859653066816) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 6510272585) (lf 801722100888010760) (lf 6510272585) (lf 6510272585)) (lf 2105473) (lf 1135043456478969976))) (node (node (node (lf 1105927) (lf 9150485864056349065240) (lf 1105927) (lf 1105927)) (node (lf 1499289) (lf 134155384815624) (lf 1499289) (lf 1499289)) (node (lf 7852597349) (lf 8707628896098669903892) (lf 7852597349) (lf 7852597349)) (lf 3260741)) (node (node (lf 3422724115) (lf 95661001654316) (lf 3422724115) (lf 3422724115)) (node (lf 15369576645) (lf 122609103093796) (lf 15369576645) (lf 15369576645)) (node (lf 16040911055) (lf 9003074055346641010738) (lf 16040911055) (lf 16040911055)) (lf 3359103)) (node (node (lf 6241361941) (lf 123156980039726) (lf 6241361941) (lf 6241361941)) (node (lf 12322920488879339945998) (lf 1099000917779185732) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 8389615723) (lf 13087719478)) (node (node (lf 1400875) (lf 131954818023496) (lf 1400875) (lf 1400875)) (node (lf 50033349713947) (lf 1062942977795899400) (lf 50033349713947) (lf 50033349713947)) (lf 17249018081) (lf 900799095143497744))) (node (node (node (lf 2885787659) (lf 864776894657429532) (lf 2885787659) (lf 2885787659)) (node (lf 1126004372998013082) (lf 945832893937762316) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6912794663) (lf 107756703236132) (lf 6912794663) (lf 6912794663)) (lf 3457359)) (node (node (lf 10182728842672787832836) (lf 864793387331960876) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8486430125394151096454) (lf 122607492284454) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2105585) (lf 1099008059235991656) (lf 2105585) (lf 2105585)) (lf 900827138058944536)) (node (node (lf 1319067) (lf 981894675969933364) (lf 1319067) (lf 1319067)) (node (lf 1974497) (lf 1098989367538212938) (lf 1974497) (lf 1974497)) (lf 8389566557) (lf 1008913531800387648)) (node (node (lf 3020201997) (lf 123159664394326) (lf 3020201997) (lf 3020201997)) (node (lf 1567320846489067610) (lf 129749620686856) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3293449) (lf 119856431841296)))) (node (node (node (node (lf 155659) (lf 963853888912719896) (lf 155659) (lf 155659)) (node (lf 32439150206995) (lf 122608834625599) (lf 32439150206995) (lf 32439150206995)) (node (lf 778319) (lf 7305676342096147333132) (lf 778319) (lf 778319)) (lf 3195173)) (node (node (lf 10537279629) (lf 7379562406379015110684) (lf 10537279629) (lf 10537279629)) (node (lf 8389042205) (lf 1004400583371014164) (lf 8389042205) (lf 8389042205)) (node (lf 16040943787) (lf 1062958370958917668) (lf 16040943787) (lf 16040943787)) (lf 3162467)) (node (node (lf 14429642899) (lf 13825065004) (lf 14429642899) (lf 14429642899)) (node (lf 12175328519691862294538) (lf 1004423674591936554) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 139104933028069) (lf 100060054863916)) (node (node (lf 4362346521) (lf 9298023806540972556346) (lf 4362346521) (lf 4362346521)) (node (lf 7986667603) (lf 134155384815720) (lf 7986667603) (lf 7986667603)) (lf 2105567) (lf 16107724912))) (node (node (node (lf 2483101701) (lf 1008889885857579032) (lf 2483101701) (lf 2483101701)) (node (lf 7852171301) (lf 111057050353672) (lf 7852171301) (lf 7852171301)) (node (lf 1990885) (lf 9003074034455920082956) (lf 1990885) (lf 1990885)) (lf 3162419)) (node (node (lf 13892968591) (lf 119857237147676) (lf 13892968591) (lf 13892968591)) (node (lf 614467) (lf 1099000914557960212) (lf 614467) (lf 614467)) (node (lf 1135039063399416036) (lf 891806191687614506) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3375473)) (node (node (lf 10537361547) (lf 864786790262145070) (lf 10537361547) (lf 10537361547)) (node (lf 1613965) (lf 945863680263340100) (lf 1613965) (lf 1613965)) (lf 16577650871) (lf 11678277678)) (node (node (lf 417827) (lf 138551351017536) (lf 417827) (lf 417827)) (node (lf 5839069209) (lf 2550431752) (lf 5839069209) (lf 5839069209)) (lf 8658067521) (lf 684626311687372816))) (node (node (node (lf 13355835527) (lf 117657945423896) (lf 13355835527) (lf 13355835527)) (node (lf 2040001) (lf 76972189581324) (lf 2040001) (lf 2040001)) (node (lf 7315693637) (lf 8707664924895688933396) (lf 7315693637) (lf 7315693637)) (lf 3211591)) (node (node (lf 5570453523) (lf 927837185984806956) (lf 5570453523) (lf 5570453523)) (node (lf 47834058006599) (lf 120959097602084) (lf 47834058006599) (lf 47834058006599)) (node (lf 1974385) (lf 9002956971651933814852) (lf 1974385) (lf 1974385)) (lf 3539327)) (node (node (lf 88521223348365) (lf 864793387331960884) (lf 88521223348365) (lf 88521223348365)) (node (lf 16040714439) (lf 990900776048754758) (lf 16040714439) (lf 16040714439)) (lf 16980599027) (lf 927843788759089210)) (node (node (lf 129205167055019) (lf 9150548940839411433544) (lf 129205167055019) (lf 129205167055019)) (node (lf 121510733439131) (lf 1062947375842476040) (lf 121510733439131) (lf 121510733439131)) (lf 3162371) (lf 1116971880478507024))) (node (node (node (lf 10403029131) (lf 1008892084880769052) (lf 10403029131) (lf 10403029131)) (node (lf 4362559517) (lf 122604942589964) (lf 4362559517) (lf 4362559517)) (node (lf 66528037642343) (lf 882798990016725028) (lf 66528037642343) (lf 66528037642343)) (lf 3227987)) (node (node (lf 86321931657363) (lf 1116994970222805036) (lf 86321931657363) (lf 86321931657363)) (node (lf 4899528773) (lf 108864469516326) (lf 4899528773) (lf 4899528773)) (lf 8255332435) (lf 1008913529116033048)) (node (node (lf 1826977) (lf 13825065012) (lf 1826977) (lf 1826977)) (node (lf 50033618214931) (lf 115461539561554) (lf 50033618214931) (lf 50033618214931)) (lf 141304224719085) (lf 1135012670153392192)) (node (node (lf 1433647) (lf 123159932829786) (lf 1433647) (lf 1433647)) (node (lf 1567320846489067548) (lf 7231790286609372577804) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 3293453) (lf 8265123208911926280208)))) (node (node (node (node (lf 1204357) (lf 1134990677302935576) (lf 1204357) (lf 1204357)) (node (lf 837769598262853778) (lf 122604941836296) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1827023) (lf 801717706465624076) (lf 1827023) (lf 1827023)) (lf 3326245)) (node (node (lf 1140973579) (lf 8855301932278463594524) (lf 1140973579) (lf 1140973579)) (node (lf 516143) (lf 891794096455729172) (lf 516143) (lf 516143)) (node (lf 1941613) (lf 1062970465587003428) (lf 1941613) (lf 1941613)) (lf 3178857)) (node (node (lf 1253401) (lf 14630469676) (lf 1253401) (lf 1253401)) (node (lf 14698504331) (lf 882810542271004722) (lf 14698504331) (lf 14698504331)) (lf 138554908754148) (lf 107215269134380)) (node (node (lf 6510092321) (lf 138550948364346) (lf 6510092321) (lf 6510092321)) (node (lf 135804116164807) (lf 666609712007053320) (lf 135804116164807) (lf 135804116164807)) (lf 2056415) (lf 1008926176385433690))) (node (node (node (lf 4630618117) (lf 7600923333064909127704) (lf 4630618117) (lf 4630618117)) (node (lf 65424633258023) (lf 120952655151112) (lf 65424633258023) (lf 65424633258023)) (node (lf 1892515) (lf 882786895388770324) (lf 1892515) (lf 1892515)) (lf 3375425)) (node (node (lf 1224996691971784712) (lf 138548935098396) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1663171) (lf 122606955348004) (lf 1663171) (lf 1663171)) (node (lf 7449960495) (lf 8117450195821876772914) (lf 7449960495) (lf 7449960495)) (lf 3539313)) (node (node (lf 14698111123) (lf 105564793733166) (lf 14698111123) (lf 14698111123)) (node (lf 15906611397) (lf 107764958167108) (lf 15906611397) (lf 15906611397)) (lf 70926621122665) (lf 102265520603188)) (node (node (lf 55528894341157) (lf 9298276011418640646208) (lf 55528894341157) (lf 55528894341157)) (node (lf 8120967193) (lf 108856349065224) (lf 8120967193) (lf 8120967193)) (lf 8657969249) (lf 8264825971336519286800))) (node (node (node (lf 40133852274697) (lf 136349643374616) (lf 40133852274697) (lf 40133852274697)) (node (lf 1531963) (lf 860280996711710732) (lf 1531963) (lf 1531963)) (node (lf 6778560549) (lf 9002893894868871446548) (lf 6778560549) (lf 6778560549)) (lf 3342663)) (node (node (lf 14161191059) (lf 102258474123308) (lf 14161191059) (lf 14161191059)) (node (lf 98531217821732469624815622) (lf 6980100132) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1657386792662171752) (lf 1098986069003403332) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 13087408144)) (node (node (lf 8117288054694580748428) (lf 900825483422728244) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1695945) (lf 1099000917913403462) (lf 1695945) (lf 1695945)) (lf 16846315739) (lf 1008908582051905594)) (node (node (lf 1053944578863022218) (lf 119860592590926) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 9224371956933029675162) (lf 1062957271447273480) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3285391) (lf 864770297587728400))) (node (node (node (lf 11476885643) (lf 95667980976156) (lf 11476885643) (lf 11476885643)) (node (lf 8389091381) (lf 1098955282677751820) (lf 8389091381) (lf 8389091381)) (node (lf 13282196222757368004680) (lf 990885382684229668) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3277145)) (node (node (lf 85772108734610) (lf 12885426220) (lf 85772108734610) (lf 85772108734610)) (node (lf 4899528713) (lf 120959097602086) (lf 4899528713) (lf 4899528713)) (lf 16443662547) (lf 1135014318682636312)) (node (node (lf 1826971) (lf 14630469684) (lf 1826971) (lf 1826971)) (node (lf 12470512451469747699730) (lf 1062972121699680338) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 1153060609606975724) (lf 1008916280780783688)) (node (node (lf 16040452239) (lf 131956428636256) (lf 16040452239) (lf 16040452239)) (node (lf 16980353243) (lf 76968364376076) (lf 16980353243) (lf 16980353243)) (lf 3490065) (lf 7084252369413516525592)))) (node (node (node (node (lf 1335431) (lf 95667712540696) (lf 1335431) (lf 1335431)) (node (lf 8929061901273685835922) (lf 6375637000) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 843877) (lf 882782499758440460) (lf 843877) (lf 843877)) (lf 3326247)) (node (node (lf 5301723143) (lf 109961632350236) (lf 5301723143) (lf 5301723143)) (node (lf 1564847) (lf 1004418175557320724) (lf 1564847) (lf 1564847)) (node (lf 13429734148749317144620) (lf 1099008059235991588) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3309929)) (node (node (lf 2214797321) (lf 16912449580) (lf 2214797321) (lf 2214797321)) (node (lf 1810635) (lf 122607492726834) (lf 1810635) (lf 1810635)) (lf 8121147447) (lf 1335340)) (node (node (lf 15100813469) (lf 8265042170506912530496) (lf 15100813469) (lf 15100813469)) (node (lf 999917328870719638) (lf 891789696731021320) (lf 999917328870719638) (lf 999917328870719638)) (lf 2023615) (lf 1117015865977405536))) (node (node (node (lf 10000375941) (lf 9298023787849274884120) (lf 10000375941) (lf 10000375941)) (node (lf 1107989974220161174) (lf 14966128648) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1990819) (lf 1098959680723779604) (lf 1990819) (lf 1990819)) (lf 3547567)) (node (node (lf 10805715085) (lf 9150593952646429409308) (lf 10805715085) (lf 10805715085)) (node (lf 1459205866317692932) (lf 107758515421220) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16175194319) (lf 990889781536456754) (lf 16175194319) (lf 16175194319)) (lf 3449251)) (node (node (lf 1286173) (lf 109962840309806) (lf 1286173) (lf 1286173)) (node (lf 1062970471896088716) (lf 1062957271447494724) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 17249018101) (lf 119857706909748)) (node (node (lf 88255274414894044026257412) (lf 8265069196502723313736) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1549304248285069336) (lf 134148203511816) (lf 1549304248285069336) (lf 1549304248285069336)) (lf 17249050865) (lf 8264843985735028801552))) (node (node (node (lf 9740205143287027277830) (lf 9150548914451132366872) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 138001260044443) (lf 882782499154460684) (lf 138001260044443) (lf 138001260044443)) (node (lf 134156258156740) (lf 1062930883168501780) (lf 134156258156740) (lf 134156258156740)) (lf 3260747)) (node (node (lf 14161436819) (lf 123151745187884) (lf 14161436819) (lf 14161436819)) (node (lf 127007083520135) (lf 134153237332004) (lf 127007083520135) (lf 127007083520135)) (node (lf 16175194349) (lf 1062960569982451786) (lf 16175194349) (lf 16175194349)) (lf 107212584615960)) (node (node (lf 990879889489035404) (lf 1135012667535654964) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15101190345) (lf 111057654505546) (lf 15101190345) (lf 15101190345)) (lf 2072701) (lf 900827140743299136)) (node (node (lf 59926403964965) (lf 8043744299713359953998) (lf 59926403964965) (lf 59926403964965)) (node (lf 68725987057755) (lf 111057654333448) (lf 68725987057755) (lf 68725987057755)) (lf 3350935) (lf 105562780467216))) (node (node (node (lf 15944059559947) (lf 927827290380206108) (lf 15944059559947) (lf 15944059559947)) (node (lf 4362510381) (lf 122605478903828) (lf 4362510381) (lf 4362510381)) (node (lf 7449960523) (lf 990889780730806308) (lf 7449960523) (lf 7449960523)) (lf 3277149)) (node (node (lf 3691192343) (lf 1116998268757737516) (lf 3691192343) (lf 3691192343)) (node (lf 57729259970569) (lf 129757338239014) (lf 57729259970569) (lf 57729259970569)) (lf 16846315731) (lf 864780749122306076)) (node (node (lf 1564815) (lf 16912449588) (lf 1564815) (lf 1564815)) (node (lf 133605092909203) (lf 1062970465587028060) (lf 133605092909203) (lf 133605092909203)) (lf 1153060609204256988) (lf 1008919579315667022)) (node (node (lf 1974447) (lf 138554572243056) (lf 1974447) (lf 1974447)) (node (lf 15101304989) (lf 891789696731217932) (lf 15101304989) (lf 15101304989)) (lf 3293461) (lf 9150287705672744402968))))) (node (node (node (node (node (lf 90117) (lf 900803493190008856) (lf 90117) (lf 90117)) (node (lf 1466419) (lf 9298167937122211463254) (lf 1466419) (lf 1466419)) (node (lf 794719) (lf 765688905285812236) (lf 794719) (lf 794719)) (lf 3490079)) (node (node (lf 86321394720907) (lf 7379535384781250838556) (lf 86321394720907) (lf 86321394720907)) (node (lf 8389140509) (lf 1004396185324437524) (lf 8389140509) (lf 8389140509)) (node (lf 15906726091) (lf 107759119400996) (lf 15906726091) (lf 15906726091)) (lf 3490145)) (node (node (lf 12282175639) (lf 1008916274136809516) (lf 12282175639) (lf 12282175639)) (node (lf 12175328519692063694914) (lf 1004410480452206634) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 13724918087124272316468) (lf 10939170860)) (node (node (lf 4362346525) (lf 7379562422871689527354) (lf 4362346525) (lf 4362346525)) (node (lf 8929206034056095482002) (lf 129757338239080) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2105595) (lf 14631329882))) (node (node (node (lf 1089541) (lf 10200973336) (lf 1089541) (lf 1089541)) (node (lf 64324987412517) (lf 107764957872136) (lf 64324987412517) (lf 64324987412517)) (node (lf 106994141370981130044981282) (lf 909804097522712588) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457327)) (node (node (lf 13892706443) (lf 7896134290838605381660) (lf 13892706443) (lf 13892706443)) (node (lf 17248559265) (lf 122605479460884) (lf 17248559265) (lf 17248559265)) (node (lf 16980484331) (lf 7305793452179133595690) (lf 16980484331) (lf 16980484331)) (lf 3309933)) (node (node (lf 6107144219) (lf 1117015860944044076) (lf 6107144219) (lf 6107144219)) (node (lf 15906463885) (lf 909834883244310596) (lf 15906463885) (lf 15906463885)) (lf 16577880247) (lf 136350381572140)) (node (node (lf 303139) (lf 123158187999296) (lf 303139) (lf 303139)) (node (lf 8120967255) (lf 882786895388639240) (lf 8120967255) (lf 8120967255)) (lf 8658067577) (lf 1135043458626453624))) (node (node (node (lf 2617319431) (lf 113259898847256) (lf 2617319431) (lf 2617319431)) (node (lf 2039991) (lf 666609717040283660) (lf 2039991) (lf 2039991)) (node (lf 7047258181) (lf 7231925398996240449556) (lf 7047258181) (lf 7047258181)) (lf 3293509)) (node (node (lf 5570207763) (lf 819750793317302316) (lf 5570207763) (lf 5570207763)) (node (lf 13490495621) (lf 115461539381284) (lf 13490495621) (lf 13490495621)) (node (lf 16040911023) (lf 891820485338775620) (lf 16040911023) (lf 16040911023)) (lf 3383707)) (node (node (lf 6241361933) (lf 131953073193006) (lf 6241361933) (lf 6241361933)) (node (lf 12322920488879339913230) (lf 909835982755938374) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 8389615707) (lf 1135007172595253302)) (node (node (lf 32438747504683) (lf 136352864600136) (lf 32438747504683) (lf 32438747504683)) (node (lf 104576584825608357357961242) (lf 882803388063301640) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17249018049) (lf 927820693310373904))) (node (node (node (lf 5033271307) (lf 900805692213264412) (lf 5033271307) (lf 5033271307)) (node (lf 9224227823600260169882) (lf 990868890211549196) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040911047) (lf 6979633188) (lf 16040911047) (lf 16040911047)) (lf 3490127)) (node (node (lf 10182836929063844724740) (lf 900822184887795756) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8486466154191170060422) (lf 107764957872166) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1990771) (lf 927848735823216664)) (node (node (lf 1319063) (lf 1008916274136809524) (lf 1319063) (lf 1319063)) (node (lf 1843345) (lf 1099000918181838922) (lf 1843345) (lf 1843345)) (lf 8389501021) (lf 1080969474624847936)) (node (node (lf 7315234853) (lf 131955757547606) (lf 7315234853) (lf 7315234853)) (node (lf 1567305453124927516) (lf 134148204068872) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 3326217) (lf 123154966773776)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981868287690637336) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 32439284424723) (lf 14966128703) (lf 32439284424723) (lf 32439284424723)) (node (lf 1843423) (lf 765688909446594572) (lf 1843423) (lf 1843423)) (lf 3227941)) (node (node (lf 10537246853) (lf 105563585773596) (lf 10537246853) (lf 10537246853)) (node (lf 8388976669) (lf 882810540257738772) (lf 8388976669) (lf 8388976669)) (node (lf 16846250187) (lf 111057654333476) (lf 16846250187) (lf 16846250187)) (lf 3195235)) (node (node (lf 12282159239) (lf 963883575726948396) (lf 12282159239) (lf 12282159239)) (node (lf 99740291233317385788735498) (lf 122606955855914) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1135043461982863588) (lf 102265520603180)) (node (node (lf 6509830169) (lf 8265069188806141919290) (lf 6509830169) (lf 6509830169)) (node (lf 5839151127) (lf 1099008064269221996) (lf 5839151127) (lf 5839151127)) (lf 2105535) (lf 16643981347))) (node (node (node (lf 4630585349) (lf 1134990677303001112) (lf 4630585349) (lf 4630585349)) (node (lf 7852171285) (lf 122609103093768) (lf 7852171285) (lf 7852171285)) (node (lf 1876131) (lf 81366410887188) (lf 1876131) (lf 1876131)) (lf 3424567)) (node (node (lf 7600842263877932630150) (lf 123155772080156) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 680003) (lf 12818104356) (lf 680003) (lf 680003)) (node (lf 7584211051) (lf 8707755008982864412714) (lf 7584211051) (lf 7584211051)) (lf 3457393)) (node (node (lf 12550643867) (lf 900815587817979950) (lf 12550643867) (lf 12550643867)) (node (lf 1941725) (lf 1004418178778546244) (lf 1941725) (lf 1941725)) (lf 9150697582724241866934) (lf 1008913530592428078)) (node (node (lf 1400995) (lf 8855446067257749012544) (lf 1400995) (lf 1400995)) (node (lf 8120885273) (lf 93461307228168) (lf 8120885273) (lf 8120885273)) (lf 8658034801) (lf 7084234350616960499728))) (node (node (node (lf 13355901063) (lf 119856968712216) (lf 13355901063) (lf 13355901063)) (node (lf 16711688345) (lf 122604942032908) (lf 16711688345) (lf 16711688345)) (node (lf 7315693605) (lf 9002812830075578630164) (lf 7315693605) (lf 7315693605)) (lf 3227975)) (node (node (lf 10134659219) (lf 11677319212) (lf 10134659219) (lf 10134659219)) (node (lf 98531217821735768226848834) (lf 120952655151140) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 62129856946281) (lf 8707854102468317904964) (lf 62129856946281) (lf 62129856946281)) (lf 89619861700624)) (node (node (lf 121506840682645) (lf 900822184887795764) (lf 121506840682645) (lf 121506840682645)) (node (lf 13893165199) (lf 1004423676470984774) (lf 13893165199) (lf 13893165199)) (lf 16980599019) (lf 12483584058)) (node (node (lf 837765199679471754) (lf 8265123239698251857992) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 138003407855819) (lf 1098976173398310920) (lf 138003407855819) (lf 138003407855819)) (lf 3187075) (lf 1134986279256424464))) (node (node (node (lf 11476770955) (lf 1134992876326191132) (lf 11476770955) (lf 11476770955)) (node (lf 8389140539) (lf 1062954524816015372) (lf 8389140539) (lf 8389140539)) (node (lf 66528037642341) (lf 891806189405683748) (lf 66528037642341) (lf 66528037642341)) (lf 3277139)) (node (node (lf 86321931657349) (lf 1135009369000722476) (lf 86321931657349) (lf 86321931657349)) (node (lf 57729259987013) (lf 122608834625574) (lf 57729259987013) (lf 57729259987013)) (lf 7718199347) (lf 1080971123154092056)) (node (node (lf 1269911) (lf 1008919572671742004) (lf 1269911) (lf 1269911)) (node (lf 63228026183699) (lf 115455701016658) (lf 63228026183699) (lf 63228026183699)) (lf 141304224719069) (lf 1135014321366990912)) (node (node (lf 11142328850567594852366) (lf 131956025983066) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15101305051) (lf 7748299120674179547148) (lf 15101305051) (lf 15101305051)) (lf 3326221) (lf 9150593946049359642640)))) (node (node (node (node (lf 1335429) (lf 783709901536215064) (lf 1335429) (lf 1335429)) (node (lf 1089973376620322978) (lf 105013292728328) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1843297) (lf 8707664920497642422284) (lf 1843297) (lf 1843297)) (lf 3162407)) (node (node (lf 3154255887) (lf 9150449837458353291292) (lf 3154255887) (lf 3154255887)) (node (lf 1581247) (lf 909808494965243924) (lf 1581247) (lf 1581247)) (node (lf 68727060930667) (lf 1098999263142838308) (lf 68727060930667) (lf 68727060930667)) (lf 3211625)) (node (node (lf 1677910037) (lf 15033172012) (lf 1677910037) (lf 1677910037)) (node (lf 129207314800843) (lf 882803389875388466) (lf 129207314800843) (lf 129207314800843)) (lf 138555110105316) (lf 109962102112300)) (node (node (lf 10805813401) (lf 8265105217603160948794) (lf 10805813401) (lf 10805813401)) (node (lf 118211661586583) (lf 76968229961736) (lf 118211661586583) (lf 118211661586583)) (lf 2056383) (lf 1117012567442522202))) (node (node (node (lf 2483200005) (lf 105563317338136) (lf 2483200005) (lf 2483200005)) (node (lf 11437512784544503578646) (lf 122610311200776) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1990891) (lf 891794094777729044) (lf 1990891) (lf 1990891)) (lf 3473729)) (node (node (lf 1224996691971768328) (lf 8265105201110486532124) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1728707) (lf 105015306240036) (lf 1728707) (lf 1728707)) (node (lf 7449731119) (lf 882803390479368242) (lf 7449731119) (lf 7449731119)) (lf 3277173)) (node (node (lf 12550627467) (lf 8265006131814288850990) (lf 12550627467) (lf 12550627467)) (node (lf 14832672909) (lf 107759119622212) (lf 14832672909) (lf 14832672909)) (lf 8121131113) (lf 105564055535668)) (node (node (lf 10773132750418740527108) (lf 113263120072776) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8120770585) (lf 120952453365768) (lf 8120770585) (lf 8120770585)) (lf 8657969217) (lf 702640710196887568))) (node (node (node (lf 9739988966106397196292) (lf 138548666662936) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3959840811) (lf 860285394758287372) (lf 3959840811) (lf 3959840811)) (node (lf 16443613413) (lf 909808495569223700) (lf 16443613413) (lf 16443613413)) (lf 3162443)) (node (node (lf 12013723795) (lf 105557411659820) (lf 12013723795) (lf 12013723795)) (node (lf 118211393167559) (lf 14966128676) (lf 118211393167559) (lf 118211393167559)) (node (lf 1657395039200723052) (lf 1062958370959196230) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 1134996725959720976)) (node (node (lf 990879889489084564) (lf 12885426228) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1843407) (lf 1004418179181199434) (lf 1843407) (lf 1843407)) (lf 16846250203) (lf 1080966176089964602)) (node (node (lf 8633913991695749628042) (lf 123159127523406) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9224371956933029609626) (lf 1098986069003108360) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293443) (lf 9664102416))) (node (node (node (lf 13624500363) (lf 837755296490618908) (lf 13624500363) (lf 13624500363)) (node (lf 3959791645) (lf 1099000914021089292) (lf 3959791645) (lf 3959791645)) (node (lf 1925227) (lf 93465468026916) (lf 1925227) (lf 1925227)) (lf 3391835)) (node (node (lf 83572884127876) (lf 963875879145439276) (lf 83572884127876) (lf 83572884127876)) (node (lf 57729259986953) (lf 122610311200806) (lf 57729259986953) (lf 57729259986953)) (lf 16443662515) (lf 89620667007004)) (node (node (lf 1237135) (lf 15033172020) (lf 1237135) (lf 1237135)) (node (lf 12470512453668770955282) (lf 1099000918718709842) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 1153060609606975708) (lf 1117002671837872200)) (node (node (lf 1071961176664260750) (lf 136354475212896) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14832853149) (lf 765688905285795852) (lf 14832853149) (lf 14832853149)) (lf 3522833) (lf 7379400274593406222360)))) (node (node (node (node (lf 1204363) (lf 7895990173451506008088) (lf 1204363) (lf 1204363)) (node (lf 3557187621) (lf 14965571592) (lf 3557187621) (lf 3557187621)) (node (lf 876645) (lf 8707745985290935238668) (lf 876645) (lf 876645)) (lf 3162411)) (node (node (lf 5301985295) (lf 8265042150715703230492) (lf 5301985295) (lf 5301985295)) (node (lf 1581121) (lf 990873288258060308) (lf 1581121) (lf 1581121)) (node (lf 13429788193594314407980) (lf 1062942977795899430) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3342697)) (node (node (lf 10268893333) (lf 1008923970718318636) (lf 10268893333) (lf 10268893333)) (node (lf 1941707) (lf 1062972119552196658) (lf 1941707) (lf 1941707)) (lf 16712130803) (lf 117658683621420)) (node (node (lf 10805780625) (lf 9298059838636526469184) (lf 10805780625) (lf 10805780625)) (node (lf 1108007568553951382) (lf 76972793364488) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1958111) (lf 1135030264486920288))) (node (node (node (lf 13221601413) (lf 109961363914776) (lf 13221601413) (lf 13221601413)) (node (lf 1581239) (lf 129749620613128) (lf 1581239) (lf 1581239)) (node (lf 8929278100447367282850) (lf 801722100888158228) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178821)) (node (node (lf 1187981) (lf 9298167905236374257692) (lf 1187981) (lf 1187981)) (node (lf 11953940559313576148996) (lf 122608700391460) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175194287) (lf 9003001997752602951730) (lf 16175194287) (lf 16175194287)) (lf 3187075)) (node (node (lf 1946378253) (lf 113261375242286) (lf 1946378253) (lf 1946378253)) (node (lf 1695823) (lf 1062972120760156228) (lf 1695823) (lf 1695823)) (lf 140754200477940) (lf 131952334995508)) (node (node (lf 30239724199943) (lf 117661166649416) (lf 30239724199943) (lf 30239724199943)) (node (lf 1794139) (lf 882798990016725000) (lf 1794139) (lf 1794139)) (lf 17249050849) (lf 9150287701274697891856))) (node (node (node (lf 9740205143287027277828) (lf 9150593950447406153752) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 855786745484361882) (lf 1004410478438940684) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892455) (lf 1098959680724336660) (lf 1892455) (lf 1892455)) (lf 3293515)) (node (node (lf 1220629) (lf 138546787024940) (lf 1220629) (lf 1220629)) (node (lf 127008023109831) (lf 134148203995172) (lf 127008023109831) (lf 127008023109831)) (node (lf 1974511) (lf 1098989367538286666) (lf 1974511) (lf 1974511)) (lf 89620398637080)) (node (node (lf 778273) (lf 927851479636181044) (lf 778273) (lf 778273)) (node (lf 1843401) (lf 122609103339594) (lf 1843401) (lf 1843401)) (lf 8658067549) (lf 927848738507571264)) (node (node (lf 3020251149) (lf 8265105228598277226574) (lf 3020251149) (lf 3020251149)) (node (lf 53332555816989) (lf 1062960569982205960) (lf 53332555816989) (lf 53332555816989)) (lf 3178761) (lf 8265006115321614434320))) (node (node (node (lf 24740957921293) (lf 10469408796) (lf 24740957921293) (lf 24740957921293)) (node (lf 4362510365) (lf 105013292875796) (lf 4362510365) (lf 4362510365)) (node (lf 8255266891) (lf 97863514603556) (lf 8255266891) (lf 8255266891)) (lf 3293533)) (node (node (lf 3691175955) (lf 1135012667535654956) (lf 3691175955) (lf 3691175955)) (node (lf 7047028745) (lf 134153237332006) (lf 7047028745) (lf 7047028745)) (lf 16846315699) (lf 878307490923020316)) (node (node (lf 1826959) (lf 1008923970718318644) (lf 1826959) (lf 1826959)) (node (lf 1089990970954113218) (lf 1062972122370768988) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 1056879) (lf 1117005970372755534)) (node (node (lf 1581201) (lf 138555109113976) (lf 1581201) (lf 1581201)) (node (lf 139103322218653) (lf 990868890009763852) (lf 139103322218653) (lf 139103322218653)) (lf 3326229) (lf 9297861658262689251352))))) (node (node (node (node (node (lf 90119) (lf 927825091356885016) (lf 90119) (lf 90119)) (node (lf 32439284441139) (lf 9150593986731289870426) (lf 32439284441139) (lf 32439284441139)) (node (lf 778331) (lf 1062926485121449996) (lf 778331) (lf 778331)) (lf 3522847)) (node (node (lf 10537246859) (lf 8264979100320919928860) (lf 10537246859) (lf 10537246859)) (node (lf 3557138461) (lf 860285395295158292) (lf 3557138461) (lf 3557138461)) (node (lf 15906726059) (lf 1062957271447273508) (lf 15906726059) (lf 15906726059)) (lf 3514795)) (node (node (lf 14429659287) (lf 1117002666804314156) (lf 14429659287) (lf 14429659287)) (node (lf 12175256455500754599946) (lf 891806191083634730) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 13724936101522781798452) (lf 4496719916)) (node (node (lf 6509830173) (lf 105565599039546) (lf 6509830173) (lf 6509830173)) (node (lf 1761367) (lf 134153237332072) (lf 1761367) (lf 1761367)) (lf 2105591) (lf 15033172003))) (node (node (node (lf 872488965) (lf 963853888912785432) (lf 872488965) (lf 872488965)) (node (lf 64324987412501) (lf 107758515421192) (lf 64324987412501) (lf 64324987412501)) (node (lf 1892581) (lf 8707854071681992327180) (lf 1892581) (lf 1892581)) (lf 3506479)) (node (node (lf 11745222791) (lf 8265069172313467502620) (lf 11745222791) (lf 11745222791)) (node (lf 565315) (lf 1062930883168428052) (lf 565315) (lf 565315)) (node (lf 16980517101) (lf 882798992432857130) (lf 16980517101) (lf 16980517101)) (lf 3342701)) (node (node (lf 6107389979) (lf 1135030259721961516) (lf 6107389979) (lf 6107389979)) (node (lf 1810629) (lf 1004413780731969604) (lf 1810629) (lf 1810629)) (lf 16577781975) (lf 136352529055788)) (node (node (lf 319523) (lf 131954281152576) (lf 319523) (lf 319523)) (node (lf 6510272537) (lf 1062930883167813640) (lf 6510272537) (lf 6510272537)) (lf 8658067569) (lf 5756068777307456864272))) (node (node (node (lf 4764803079) (lf 7896134288639582126104) (lf 4764803079) (lf 4764803079)) (node (lf 16711606425) (lf 1004384090159480844) (lf 16711606425) (lf 16711606425)) (node (lf 7047258149) (lf 7748434233061047418900) (lf 7047258149) (lf 7047258149)) (lf 3342661)) (node (node (lf 3422773267) (lf 837765192095219756) (lf 3422773267) (lf 3422773267)) (node (lf 1026930679425286276) (lf 115455096930340) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040714415) (lf 8707755023276515573828) (lf 16040714415) (lf 16040714415)) (lf 3473791)) (node (node (lf 86322065875085) (lf 136351119769646) (lf 86322065875085) (lf 86322065875085)) (node (lf 100949364644899552838074382) (lf 1004413780866187334) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8255332443) (lf 864793393975787578)) (node (node (lf 90068884532266470469812234) (lf 138551887888456) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 121510733439179) (lf 990889780730806280) (lf 121510733439179) (lf 121510733439179)) (lf 17248821441) (lf 9664036880))) (node (node (node (lf 5033517067) (lf 10469343260) (lf 5033517067) (lf 5033517067)) (node (lf 4362559541) (lf 1004423672578670604) (lf 4362559541) (lf 4362559541)) (node (lf 16577781959) (lf 129749620146212) (lf 16577781959) (lf 16577781959)) (lf 3539279)) (node (node (lf 10182836931262867980292) (lf 12482723884) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8486466157489704943750) (lf 107758515421222) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7852679251) (lf 13087473688)) (node (node (lf 1319055) (lf 1080973869248479284) (lf 1319055) (lf 1319055)) (node (lf 1080987069697294480) (lf 990907373118521426) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 139105067245805) (lf 1080971125838446656)) (node (node (lf 59926403915789) (lf 136353804124246) (lf 59926403915789) (lf 59926403915789)) (node (lf 12839492374438441861148) (lf 666609713080860684) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3178765) (lf 136349106503696)))) (node (node (node (node (lf 1106053) (lf 1008889885857513496) (lf 1106053) (lf 1106053)) (node (lf 92487031319405306755432466) (lf 134155384815679) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1827035) (lf 8707628891700623392780) (lf 1827035) (lf 1827035)) (lf 3260709)) (node (node (lf 702640716170477700) (lf 7896071240443822080028) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 532543) (lf 882786897200971796) (lf 532543) (lf 532543)) (node (lf 16846250155) (lf 115455700910116) (lf 16846250155) (lf 16846250155)) (lf 3309923)) (node (node (lf 14429642887) (lf 1008919572671741996) (lf 14429642887) (lf 14429642887)) (node (lf 14698537163) (lf 1062972119015325738) (lf 14698537163) (lf 14698537163)) (lf 138555110105330) (lf 102259078152236)) (node (node (lf 4362346513) (lf 123157785346106) (lf 4362346513) (lf 4362346513)) (node (lf 65426781003847) (lf 1099008059235991647) (lf 65426781003847) (lf 65426781003847)) (lf 2056439) (lf 16644595832))) (node (node (node (lf 1409392645) (lf 100065759117336) (lf 1409392645) (lf 1409392645)) (node (lf 64324987297813) (lf 115455096930312) (lf 64324987297813) (lf 64324987297813)) (node (lf 1925351) (lf 765693303332306964) (lf 1925351) (lf 1925351)) (lf 3522871)) (node (node (lf 1187857) (lf 131951865233436) (lf 1187857) (lf 1187857)) (node (lf 1614019) (lf 14965588004) (lf 1614019) (lf 1614019)) (node (lf 7584211023) (lf 909820590197129258) (lf 7584211023) (lf 7584211023)) (lf 3482023)) (node (node (lf 14698127515) (lf 11677368366) (lf 14698127515) (lf 14698127515)) (node (lf 1810573) (lf 990899676537126980) (lf 1810573) (lf 1810573)) (lf 2039929) (lf 1116999921649516590)) (node (node (lf 1466531) (lf 9298167925027583557696) (lf 1466531) (lf 1466531)) (node (lf 8120967241) (lf 97859890610184) (lf 8120967241) (lf 8120967241)) (lf 8658034785) (lf 83572547584016))) (node (node (node (lf 108861718642823) (lf 123155503644696) (lf 108861718642823) (lf 108861718642823)) (node (lf 2039961) (lf 105012756004876) (lf 2039961) (lf 2039961)) (node (lf 7852564549) (lf 882786897804951572) (lf 7852564549) (lf 7852564549)) (lf 3260743)) (node (node (lf 10403094675) (lf 1008901980485435436) (lf 10403094675) (lf 10403094675)) (node (lf 98530627489893313900199942) (lf 122610311200804) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 70926084186217) (lf 9003002007648207601732) (lf 70926084186217) (lf 70926084186217)) (lf 89619861766160)) (node (node (lf 121506572181645) (lf 12482723892) (lf 121506572181645) (lf 121506572181645)) (node (lf 16040714383) (lf 122608834904134) (lf 16040714383) (lf 16040714383)) (lf 16980599003) (lf 963872585778118714)) (node (node (lf 1053944579064422562) (lf 9150593976835685220424) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 9224371956933029675210) (lf 891820483057057800) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195139) (lf 7084333429808762830864))) (node (node (node (lf 13624254603) (lf 783712100559470620) (lf 13624254603) (lf 13624254603)) (node (lf 3959857197) (lf 1062926485121916940) (lf 3959857197) (lf 3959857197)) (node (lf 66528037642313) (lf 909820588183601188) (lf 66528037642313) (lf 66528037642313)) (lf 3178841)) (node (node (lf 702645114753925252) (lf 900825483422728236) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 40136939708425) (lf 115461539381286) (lf 40136939708425) (lf 40136939708425)) (lf 16577896691) (lf 1116999920173121560)) (node (node (lf 1269903) (lf 1135020364117164084) (lf 1269903) (lf 1269903)) (node (lf 12470512453668972421186) (lf 122609640210514) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 139104664527069) (lf 13423370312)) (node (node (lf 11745452175) (lf 136354072559706) (lf 11745452175) (lf 11745452175)) (node (lf 139103322218715) (lf 8707529812508821061644) (lf 139103322218715) (lf 139103322218715)) (lf 3375377) (lf 9298275985030361579536)))) (node (node (node (node (lf 1138823) (lf 7084333434206809341976) (lf 1138823) (lf 1138823)) (node (lf 1089971177395601554) (lf 81370235961352) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12987084341976450695200) (lf 9002812825677532119052) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3211559)) (node (node (lf 5301739535) (lf 9298023790048298139676) (lf 5301739535) (lf 5301739535)) (node (lf 1564859) (lf 1004413777510744084) (lf 1564859) (lf 1564859)) (node (lf 68727060930605) (lf 129749620686884) (lf 68727060930605) (lf 68727060930605)) (lf 3228009)) (node (node (lf 1677910025) (lf 16107044908) (lf 1677910025) (lf 1677910025)) (node (lf 8634058124478159274122) (lf 891810589130145842) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2023543) (lf 109964249595948)) (node (node (lf 10805813393) (lf 9298167921729048674362) (lf 10805813393) (lf 10805813393)) (node (lf 135804116066455) (lf 765688905285599240) (lf 135804116066455) (lf 135804116066455)) (lf 2023663) (lf 1135026963804553306))) (node (node (node (lf 4630683653) (lf 7896071238244798824472) (lf 4630683653) (lf 4630683653)) (node (lf 12282388631) (lf 12818645000) (lf 12282388631) (lf 12282388631)) (node (lf 1925283) (lf 81370840072212) (lf 1925283) (lf 1925283)) (lf 3506497)) (node (node (lf 9731956877) (lf 8855401011470265925660) (lf 9731956877) (lf 9731956877)) (node (lf 1613893) (lf 122607492284452) (lf 1613893) (lf 1613893)) (node (lf 16175194347) (lf 9002893911361545863218) (lf 16175194347) (lf 16175194347)) (lf 3309941)) (node (node (lf 14698111115) (lf 9150449847353957941294) (lf 14698111115) (lf 14698111115)) (node (lf 15906414733) (lf 122608700686404) (lf 15906414733) (lf 15906414733)) (lf 8658034793) (lf 109955995041827)) (node (node (lf 10773348923200854310916) (lf 7896134315027861192776) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1549304248956272712) (lf 6979616776) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 8657838145) (lf 7084252365015470014480))) (node (node (node (lf 9740205138888510980100) (lf 8265105198911463276568) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102816351084699) (lf 801717705861644300) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906676933) (lf 9002920916466635718676) (lf 15906676933) (lf 15906676933)) (lf 3195211)) (node (node (lf 12013756563) (lf 109955995041836) (lf 12013756563) (lf 12013756563)) (node (lf 127008023060679) (lf 129755190755364) (lf 127008023060679) (lf 127008023060679)) (node (lf 1657395039200723048) (lf 990902975675990090) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 878287699444989976)) (node (node (lf 990879889489084556) (lf 1008911876090232884) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1974479) (lf 990902975072010314) (lf 1974479) (lf 1974479)) (lf 16846119099) (lf 1116994973108994106)) (node (node (lf 3020251173) (lf 136353267253326) (lf 3020251173) (lf 3020251173)) (node (lf 9224371956382669815962) (lf 108858631045128) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3318163) (lf 963849490866274320))) (node (node (node (lf 7453250302387237781643) (lf 864776894657495068) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8389091373) (lf 105013292859412) (lf 8389091373) (lf 8389091373)) (node (lf 7315742795) (lf 1062942977795899428) (lf 7315742795) (lf 7315742795)) (lf 3178845)) (node (node (lf 85771907383428) (lf 1008911876090232876) (lf 85771907383428) (lf 85771907383428)) (node (lf 7047028805) (lf 12818645030) (lf 7047028805) (lf 7047028805)) (lf 16577880275) (lf 89620667072540)) (node (node (lf 1564823) (lf 16107044916) (lf 1564823) (lf 1564823)) (node (lf 102158438020456222074355730) (lf 120953259155548) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 1153060609606910172) (lf 13826023502)) (node (node (lf 1581231) (lf 138553498501216) (lf 1581231) (lf 1581231)) (node (lf 139103053766813) (lf 801717702841630732) (lf 139103053766813) (lf 139103053766813)) (lf 3195157) (lf 85772107743256)))) (node (node (node (node (lf 1335435) (lf 864774695634239512) (lf 1335435) (lf 1335435)) (node (lf 3557187605) (lf 12818104328) (lf 3557187605) (lf 3557187605)) (node (lf 876647) (lf 9002893890470824935436) (lf 876647) (lf 876647)) (lf 3309867)) (node (node (lf 9731956875) (lf 9150485866255372320796) (lf 9731956875) (lf 9731956875)) (node (lf 1441222253865320480) (lf 1004423673115541524) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 13429788191944845590572) (lf 882803388063301670) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3178861)) (node (node (lf 10805780629) (lf 1080981565829988396) (lf 10805780629) (lf 10805780629)) (node (lf 1663117) (lf 1099000916571226162) (lf 1663117) (lf 1663117)) (lf 16712130791) (lf 119857706909740)) (node (node (lf 15100813465) (lf 113262583201856) (lf 15100813465) (lf 15100813465)) (node (lf 1108007568553853078) (lf 1062926485121237000) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1958079) (lf 1117024662070427760))) (node (node (node (lf 13221666949) (lf 7896107267041817853976) (lf 13221666949) (lf 13221666949)) (node (lf 12953510041) (lf 129757338238984) (lf 12953510041) (lf 12953510041)) (node (lf 1876069) (lf 882786895388786708) (lf 1876069) (lf 1876069)) (lf 3195205)) (node (node (lf 1319057) (lf 9298239962830412316700) (lf 1319057) (lf 1319057)) (node (lf 11953940559313576148996) (lf 108858027065380) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943823) (lf 1062947375842918450) (lf 16040943823) (lf 16040943823)) (lf 3219847)) (node (node (lf 1946329101) (lf 8265069182209072152622) (lf 1946329101) (lf 1946329101)) (node (lf 61028197556295) (lf 1098986074036666436) (lf 61028197556295) (lf 61028197556295)) (lf 2056315) (lf 138549404860468)) (node (node (lf 10847144907794593103878) (lf 119860189937736) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 51133398278219) (lf 891806189405683720) (lf 51133398278219) (lf 51133398278219)) (lf 17249050817) (lf 79168327221264))) (node (node (node (lf 1138699) (lf 85765396987932) (lf 1138699) (lf 1138699)) (node (lf 1126004372998078634) (lf 891789698409218060) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7047274567) (lf 9003074038853966594068) (lf 7047274567) (lf 7047274567)) (lf 3342667)) (node (node (lf 29139004497941) (lf 837769590141796396) (lf 29139004497941) (lf 29139004497941)) (node (lf 8486466157489772093634) (lf 134155384815652) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 17248952557) (lf 1062970465587101788) (lf 17248952557) (lf 17248952557)) (lf 837759151089598488)) (node (node (lf 778255) (lf 13422362676) (lf 778255) (lf 778255)) (node (lf 1974473) (lf 1062960569982378058) (lf 1974473) (lf 1974473)) (lf 68727329366109) (lf 12886237248)) (node (node (lf 7315234859) (lf 8265123242996786741326) (lf 7315234859) (lf 7315234859)) (node (lf 68725718605853) (lf 1062970465587003400) (lf 68725718605853) (lf 68725718605853)) (lf 3211529) (lf 9298023783451228373008))) (node (node (node (lf 9887580933094851559428) (lf 1080949679992504348) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8389140533) (lf 81370236108820) (lf 8389140533) (lf 8389140533)) (node (lf 7181262891) (lf 1098976173398310948) (lf 7181262891) (lf 7181262891)) (lf 3318163)) (node (node (lf 5838921751) (lf 927851479636181036) (lf 5838921751) (lf 5838921751)) (node (lf 13490512069) (lf 134155384815654) (lf 13490512069) (lf 13490512069)) (lf 16309182643) (lf 13087506460)) (node (node (lf 8191210140627507527822) (lf 1080987063388209204) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 981902380672499858) (lf 1098999263142862940) (lf 981902380672499858) (lf 981902380672499858)) (lf 1056863) (lf 14362001443)) (node (node (lf 1974465) (lf 8265123247394833252438) (lf 1974465) (lf 1974465)) (node (lf 16980353181) (lf 76972793561100) (lf 16980353181) (lf 16980353181)) (lf 3408159) (lf 783709901133545496))))) (node (node (node (node (node (lf 155655) (lf 10200907800) (lf 155655) (lf 155655)) (node (lf 30240126951443) (lf 122605479125012) (lf 30240126951443) (lf 30240126951443)) (node (lf 778327) (lf 7231889365801174908940) (lf 778327) (lf 778327)) (lf 3178789)) (node (node (lf 86321394720901) (lf 9297996768450533867548) (lf 86321394720901) (lf 86321394720901)) (node (lf 8389042221) (lf 801722103908155412) (lf 8389042221) (lf 8389042221)) (node (lf 16040943819) (lf 1098986069003108388) (lf 16040943819) (lf 16040943819)) (lf 3539297)) (node (node (lf 12282159251) (lf 1135017065582231596) (lf 12282159251) (lf 12282159251)) (node (lf 12175328513094792527882) (lf 990885382885965866) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 139104933028083) (lf 100066497314860)) (node (node (lf 2214797329) (lf 8265006138411358617658) (lf 2214797329) (lf 2214797329)) (node (lf 5839151175) (lf 134148204068959) (lf 5839151175) (lf 5839151175)) (lf 2105583) (lf 15033983072))) (node (node (node (lf 1409359877) (lf 981868287690702872) (lf 1409359877) (lf 1409359877)) (node (lf 3557072917) (lf 122608700391432) (lf 3557072917) (lf 3557072917)) (node (lf 1925349) (lf 1062926485121990668) (lf 1925349) (lf 1925349)) (lf 3522863)) (node (node (lf 13892706439) (lf 117658213859356) (lf 13892706439) (lf 13892706439)) (node (lf 581699) (lf 1062972117538930708) (lf 581699) (lf 581699)) (node (lf 16980484325) (lf 8707746001783609655338) (lf 16980484325) (lf 16980484325)) (lf 3285391)) (node (node (lf 10537361555) (lf 1135043453861691436) (lf 10537361555) (lf 10537361555)) (node (lf 1941701) (lf 945863686705791044) (lf 1941701) (lf 1941701)) (lf 16577781943) (lf 138549404860460)) (node (node (lf 352291) (lf 136352327729216) (lf 352291) (lf 352291)) (node (lf 8120885321) (lf 1098959680723648520) (lf 8120885321) (lf 8120885321)) (lf 8658067553) (lf 684626311150501904))) (node (node (node (lf 4765048839) (lf 9298086838244058185752) (lf 4765048839) (lf 4765048839)) (node (lf 1581209) (lf 105012755988492) (lf 1581209) (lf 1581209)) (node (lf 7852630117) (lf 801722104512135188) (lf 7852630117) (lf 7852630117)) (lf 3162439)) (node (node (lf 5570256915) (lf 864786790262095916) (lf 5570256915) (lf 5570256915)) (node (lf 1630279) (lf 122609640030244) (lf 1630279) (lf 1630279)) (node (lf 8855513644349823500462) (lf 909834883848290372) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3506559)) (node (node (lf 121506572230805) (lf 138550143057966) (lf 121506572230805) (lf 121506572230805)) (node (lf 13893198023) (lf 1004418178912763974) (lf 13893198023) (lf 13893198023)) (lf 8255135803) (lf 900822190994817082)) (node (node (lf 102816082649227) (lf 8265105225299742343240) (lf 102816082649227) (lf 102816082649227)) (node (lf 138003542139091) (lf 97863514603528) (lf 138003542139091) (lf 138003542139091)) (lf 9482761497348356702400) (lf 1008885487811002384))) (node (node (node (lf 9597722763) (lf 981870486713892892) (lf 9597722763) (lf 9597722763)) (node (lf 4362559533) (lf 76972794044428) (lf 4362559533) (lf 4362559533)) (node (lf 135255904018630) (lf 801734195516096548) (lf 135255904018630) (lf 135255904018630)) (lf 3162451)) (node (node (lf 10182836931263069331460) (lf 1008908577555300396) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1646665) (lf 122608700391462) (lf 1646665) (lf 1646665)) (lf 7852679219) (lf 981891931351760920)) (node (node (lf 1564833) (lf 1135017065582231604) (lf 1564833) (lf 1564833)) (node (lf 1728595) (lf 1004423677276291154) (lf 1728595) (lf 1728595)) (lf 139105067245789) (lf 1116999922857476160)) (node (node (lf 7315234829) (lf 138552827412566) (lf 7315234829) (lf 7315234829)) (node (lf 1567320846287716380) (lf 6567707499954620760076) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3244301) (lf 138548129792016)))) (node (node (node (node (lf 1138821) (lf 1116976278525018136) (lf 1138821) (lf 1138821)) (node (lf 133603213631667) (lf 76972189384712) (lf 133603213631667) (lf 133603213631667)) (node (lf 1827031) (lf 7231925394598193938444) (lf 1827031) (lf 1827031)) (lf 3309861)) (node (node (lf 1171471) (lf 8265006121918684200988) (lf 1171471) (lf 1171471)) (node (lf 516151) (lf 1004410478975811604) (lf 516151) (lf 516151)) (node (lf 15772246187) (lf 120953259130916) (lf 15772246187) (lf 15772246187)) (lf 3342691)) (node (node (lf 14429905047) (lf 14362001452) (lf 14429905047) (lf 14429905047)) (node (lf 15772377291) (lf 1098983323848310826) (lf 15772377291) (lf 15772377291)) (lf 136355885498596) (lf 105564055535660)) (node (node (lf 6509830161) (lf 136351925076026) (lf 6509830161) (lf 6509830161)) (node (lf 47834326425623) (lf 1099008066416705644) (lf 47834326425623) (lf 47834326425623)) (lf 2056431) (lf 16913031292))) (node (node (node (lf 2483134469) (lf 102264782405656) (lf 2483134469) (lf 2483134469)) (node (lf 1499191) (lf 122609640030216) (lf 1499191) (lf 1499191)) (node (lf 1990887) (lf 801722100888141844) (lf 1990887) (lf 1990887)) (lf 3350935)) (node (node (lf 1224996691971784716) (lf 136349911810076) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1630403) (lf 105014769303588) (lf 1630403) (lf 1630403)) (node (lf 7584210991) (lf 1062942977796407338) (lf 7584210991) (lf 7584210991)) (lf 3506545)) (node (node (lf 12550627475) (lf 1008901980485484590) (lf 12550627475) (lf 12550627475)) (node (lf 1941645) (lf 1004423676336767044) (lf 1941645) (lf 1941645)) (lf 8121147497) (lf 100066497314868)) (node (node (lf 29140078338053) (lf 9298239982621621616704) (lf 29140078338053) (lf 29140078338053)) (node (lf 6510157849) (lf 107756703219720) (lf 6510157849) (lf 6510157849)) (lf 8658034753) (lf 7895891089861657165840))) (node (node (node (lf 13745036271621) (lf 131951596797976) (lf 13745036271621) (lf 13745036271621)) (node (lf 136352328237208) (lf 122604942049292) (lf 136352328237208) (lf 136352328237208)) (node (lf 7852564517) (lf 8707745989688981749780) (lf 7852564517) (lf 7852564517)) (lf 3293511)) (node (node (lf 12013707411) (lf 100059182432300) (lf 12013707411) (lf 12013707411)) (node (lf 98531217785703672605851654) (lf 12818645028) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13577380161132323242088) (lf 1062957271447568452) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 878307490117713936)) (node (node (lf 720662262378037388) (lf 1135009369000722484) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8781650092016033906830) (lf 1062972120894373958) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16980598971) (lf 981886984287633466)) (node (node (lf 1053937981793255562) (lf 117661569302606) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8191345281055680184474) (lf 107759119400968) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3219847) (lf 95667175669776))) (node (node (node (lf 11476787339) (lf 7084333436405832597532) (lf 11476787339) (lf 11476787339)) (node (lf 3959857181) (lf 1098983321835044876) (lf 3959857181) (lf 3959857181)) (node (lf 13282160193960349040712) (lf 945849385739436068) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3211609)) (node (node (lf 702645114753925252) (lf 927847081589604396) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 7047028807) (lf 122609640030246) (lf 7047028807) (lf 7047028807)) (lf 16846332147) (lf 1134996726496591896)) (node (node (lf 1564827) (lf 14362001460) (lf 1564827) (lf 1564827)) (node (lf 12470404365078690807826) (lf 1062964968028889170) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 9445872513900345131228) (lf 1008916278633300040)) (node (node (lf 16040452267) (lf 138553095848026) (lf 16040452267) (lf 16040452267)) (node (lf 123709890977949) (lf 9002677717688710758412) (lf 123709890977949) (lf 123709890977949)) (lf 3457297) (lf 702645108243398680)))) (node (node (node (node (lf 1204359) (lf 7600842268271616311320) (lf 1204359) (lf 1204359)) (node (lf 1089973376418857106) (lf 122605478772744) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1153045214564941984) (lf 7305793435686459179020) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3309863)) (node (node (lf 5301723147) (lf 7600959364060951412764) (lf 5301723147) (lf 5301723147)) (node (lf 1564855) (lf 945837291984273428) (lf 1564855) (lf 1564855)) (node (lf 13429788193594314408036) (lf 134148204068900) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260777)) (node (node (lf 1677893641) (lf 16643981356) (lf 1677893641) (lf 1677893641)) (node (lf 1663173) (lf 1004423675128807474) (lf 1663173) (lf 1663173)) (lf 8121147507) (lf 113260637044780)) (node (node (lf 12953329821) (lf 109964048269376) (lf 12953329821) (lf 12953329821)) (node (lf 1108007568553951430) (lf 882782497342062600) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2023647) (lf 1080987068958376032))) (node (node (node (lf 4630814725) (lf 8265006119719660945432) (lf 4630814725) (lf 4630814725)) (node (lf 16577388723) (lf 6980100104) (lf 16577388723) (lf 16577388723)) (node (lf 1990851) (lf 1062930883167944724) (lf 1990851) (lf 1990851)) (lf 3522881)) (node (node (lf 1187983) (lf 8265123215508996046876) (lf 1187983) (lf 1187983)) (node (lf 1459221259681833026) (lf 107764957872164) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16175194343) (lf 9002920932959310135346) (lf 16175194343) (lf 16175194343)) (lf 3252619)) (node (node (lf 14698373275) (lf 9298023799943902789678) (lf 14698373275) (lf 14698373275)) (node (lf 15906611341) (lf 1062957277017636932) (lf 15906611341) (lf 15906611341)) (lf 16712130805) (lf 109955995164724)) (node (node (lf 10773348927598900822020) (lf 8043708267617806041160) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1549291054145536024) (lf 129749620129800) (lf 1549291054145536024) (lf 1549291054145536024)) (lf 17249050873) (lf 85771570872336))) (node (node (node (lf 9740205143286557491204) (lf 8855401009271242670104) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 138001260109995) (lf 882810539720867852) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443547845) (lf 9003001981259928535060) (lf 16443547845) (lf 16443547845)) (lf 3244363)) (node (node (lf 14161240211) (lf 426028) (lf 14161240211) (lf 14161240211)) (node (lf 118210990497927) (lf 129757338239012) (lf 118210990497927) (lf 118210990497927)) (node (lf 1657395039200706664) (lf 8707854105766852788298) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 89620398571544)) (node (node (lf 990878240020267148) (lf 1080969471201902644) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1695889) (lf 1004423676739420234) (lf 1695889) (lf 1695889)) (lf 9298289549712696230074) (lf 1135009371618508858)) (node (node (lf 24741897609229) (lf 138552290541646) (lf 24741897609229) (lf 24741897609229)) (node (lf 1810525) (lf 1062958370958917640) (lf 1810525) (lf 1810525)) (lf 3326211) (lf 1008885487811067920))) (node (node (node (lf 1155085) (lf 900805692213329948) (lf 1155085) (lf 1155085)) (node (lf 8389091357) (lf 81370236092436) (lf 8389091357) (lf 8389091357)) (node (lf 7315742763) (lf 882803388063301668) (lf 7315742763) (lf 7315742763)) (lf 3244381)) (node (node (lf 85772108734596) (lf 1080969471201902636) (lf 85772108734596) (lf 85772108734596)) (node (lf 4899512329) (lf 14966128678) (lf 4899512329) (lf 4899512329)) (lf 16577880243) (lf 837759151358033948)) (node (node (lf 1826967) (lf 16643981364) (lf 1826967) (lf 1826967)) (node (lf 133605361377491) (lf 122610311299164) (lf 133605361377491) (lf 133605361377491)) (lf 1139548161054703836) (lf 963883583041880142)) (node (node (lf 1433745) (lf 136355548954736) (lf 1433745) (lf 1433745)) (node (lf 16980386013) (lf 882782497342259212) (lf 16980386013) (lf 16980386013)) (lf 3277077) (lf 8264843990133075312664)))) (node (node (node (node (lf 1335443) (lf 900803493190074392) (lf 1335443) (lf 1335443)) (node (lf 7852171315) (lf 14965587976) (lf 7852171315) (lf 7852171315)) (node (lf 942183) (lf 891789699013197836) (lf 942183) (lf 942183)) (lf 3359023)) (node (node (lf 9731956871) (lf 9298059818845317169180) (lf 9731956871) (lf 9731956871)) (node (lf 1581217) (lf 105013293416468) (lf 1581217) (lf 1581217)) (node (lf 13429788193594314358828) (lf 1098986069003108390) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3244397)) (node (node (lf 87971199107220) (lf 1117010363385823276) (lf 87971199107220) (lf 87971199107220)) (node (lf 15906611403) (lf 891820484734795844) (lf 15906611403) (lf 15906611403)) (lf 16712130775) (lf 123156241842220)) (node (node (lf 15101075617) (lf 117660629778496) (lf 15101075617) (lf 15101075617)) (node (lf 9076798001593970114710) (lf 81366276538376) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445859000902036996286) (lf 1135039058432458864))) (node (node (node (lf 107762072780933) (lf 8265042148516679974936) (lf 107762072780933) (lf 107762072780933)) (node (lf 16711688375) (lf 134148203995144) (lf 16711688375) (lf 16711688375)) (node (lf 7315726437) (lf 1062930883167961108) (lf 7315726437) (lf 7315726437)) (lf 3227973)) (node (node (lf 1204243) (lf 9298275991627431346204) (lf 1204243) (lf 1204243)) (node (lf 1459221259480481796) (lf 111057050353700) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943791) (lf 1098976173398753330) (lf 16040943791) (lf 16040943791)) (lf 3416479)) (node (node (lf 51129237020685) (lf 9150512897748741242926) (lf 51129237020685) (lf 51129237020685)) (node (lf 43435743043599) (lf 1098986069003329604) (lf 43435743043599) (lf 43435743043599)) (lf 8389615731) (lf 837769597188259894)) (node (node (lf 10847144912192639614982) (lf 123158724870216) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 67626206978123) (lf 93465468026888) (lf 67626206978123) (lf 67626206978123)) (lf 17249018097) (lf 864770297587662864))) (node (node (node (lf 1812045835) (lf 837755296490553372) (lf 1812045835) (lf 1812045835)) (node (lf 1126004372998078618) (lf 909804096918732812) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7047274535) (lf 93461307244580) (lf 7047274535) (lf 7047274535)) (lf 3359055)) (node (node (lf 83417800140907063963435012) (lf 900819985864507436) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7896134315035445444742) (lf 105015306240038) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1974509) (lf 1098999263142936668) (lf 1974509) (lf 1974509)) (lf 878307490654584856)) (node (node (lf 86441664369572614215221262) (lf 963880277192015924) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1646737) (lf 1062972121162809418) (lf 1646737) (lf 1646737)) (lf 8389566573) (lf 963877535526600768)) (node (node (lf 59926403964941) (lf 119861129461846) (lf 59926403964941) (lf 59926403964941)) (node (lf 68725987057693) (lf 1098999263142838280) (lf 68725987057693) (lf 68725987057693)) (lf 3227913) (lf 8265069165716397735952))) (node (node (node (lf 9887652990688889487364) (lf 1134992876326256668) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4362444829) (lf 122605478920212) (lf 4362444829) (lf 4362444829)) (node (lf 16040960235) (lf 891820483057057828) (lf 16040960235) (lf 16040960235)) (lf 3375457)) (node (node (lf 10268893331) (lf 13422362668) (lf 10268893331) (lf 10268893331)) (node (lf 13490503876) (lf 882810541734133802) (lf 13490503876) (lf 13490503876)) (lf 68727597867061) (lf 1116999920441557020)) (node (node (lf 2214830105) (lf 105565330604086) (lf 2214830105) (lf 2214830105)) (node (lf 1089988771729391762) (lf 1099000919389798492) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 909407) (lf 14362632278)) (node (node (lf 1974417) (lf 9150566962934502342742) (lf 1974417) (lf 1974417)) (node (lf 1135030266232520860) (lf 1062926485121433612) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3440927) (lf 83566373732376))))))
set_option maxRecDepth 524288 in
private def p19875 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3652363c15f0d191b1605784d30be717cc35846c3812a02c2360c0d909fa085a35fc00d002e03d235ec0391a411aee1528d1e8d6f00a469946b3888e34a2356c28d1a811a160158d6a8c3b019430e467d854a358215dc2a50575198e0198d10882b068c69b429d806a34e20d9c1a3036507ae146829c838b0a440f541a7834e0712185c2a906150b2e2018414854f0a9c16542d1854e0b420dfc1a5037d06f60d281bc860f0aa418341b7834606da0dcc1a3037108360d4820c8c730abc67642b7854a0ada15fc2a5057d0dc61558370859b0a9c16642cf854e0b3a1b6c2ab06d90dd6155837486df0aac1b7434188120d022ffc6390bfd18de31c86368c5b18e431646278c72189a2f9c6390be5057e342815e8c5f1a1433145f18d0a17c2005c62f0015184631786108bd718bc2f545e38c5e178a2e9c67d0ba519ee33e867a8bd319f42f446ab8d5a1aaa330c6ad0cc1188e35686228ce71afc339468b8d861a2a32fc6c30cbd1a9e35386b28cf31a9c33c46718d4e19c233bc6b70ced195e35b86568bcf1adc2f3466f8d7a19ba344c6bb0d11172635d85c88ccf1aec33345818d8a1602347c6c90b011a3636385808d171b042c044238d16108a344c6890845181634784228c071a34211415f8c06057a300c60102bd17fe302815e8baf17fc0af400b8bae002a2e9c5d3001517362e6800a8b9317240054d97868e0c521e1c40507850d162048344868710241a1430585520c12184c2a906110c0e154830286e70aac1b94d918356364225bc295096d36162058d849ac7103c6b14d7f852a35fa6c1c2b31b0536560c78d589aef16d469f4d5389fa354a68ac2a51a29349e2258d269a6b0a9c69a41f3853207ca1a7c411069d072e0d581ca839f06ac0e741cd835607321e6c40d07990c5615883148a2706b42894239852e08e2131c29504c5097614a825c84b70a5412d41d183560742108c1ad042108560d6821487070acc1c1437d85660df2171c2af05c50e7e207839e873b103c1ce439b881e0e6a10cc1ad0431084e0d68212842f06b410b41d38356074a172c2af05c90b8615782e085bb0abc16e42df855e0b7a1c0c2b307010e5e20783968733103c1cc44178816105a1eac40d07a90f4620683d0879f10341e743d3881a0f4a1bdc2b306f534ee0d58d769a1f103c68746b9835a34ea2fec5fd02bd18ae35c862a9b2704ac0a74d9183da01bc0e74d8f814a028401042bd854a0af21bfc2b306fd36360828d88896f153c12e44b5896e12d421d4d8b8b0a16342b7437f89fa0dfa6c4c40f0a4a0b541ce437f81b20dfa24fc039093d361e205819d0b76105a12fc29504bd36160ce84169b0703441c0437b881a103c1bd4d81856603441bf4d7f8a9e097a6bec0571a0f1a642f0c67d0bc1187e683861e84c30a541304d7b852a153c1304d79825605526bbc48f00e607426bac44308e112fe26184bf08750ae615282b89ae70bfc1a482e48c37077c30d4d7199da0bfa6b7c3b3138d35b61d583a5075227326b5c2f908860af26b1c10507351876154847d0c3a358a6b4c0311ac1359e0b0816b023d359614a84ef09e609726b1c1a700ca07126b0c449057d186e2248477054a069c0308031038a186c15f46438cfa190a2fcc67d0bf1357e32285fb8c5e17ea6aec5bd0ae9356e2578291012607aa6acc4030b6210526abcd450b6e167a6aac2af0822103c17246298d7618a26a9c0d9070508ce14782329aa3177431e4d3f851a34fa15dc02b0575353e157804901520b926a6c3a510a5352e361861e9a9316c420184ad068613546a3cd070cbd35162a585490875350e2a683f50ae9350620181911a7e105431a86838d0a1a0a69fc191053934f601c8ceb004134ee27e80d904290566276843b0a3a143a0abc15702c2056269cc2250182039269bc445036d34d6230804705a134ce0da8d3180aa34be30485dd8d7a1772696c54f0b3d126e0da849b1a571a7c3054d298aba1272693c1a3005e07940dc4d2588ea1262691c47703be1262690c08d028a05240be4d1f8576127468ec63f0d3f1adc34f4d198abe141230dcd190c35175632185d51a37183c0da46538ca6346635d863a9a2f194c35d86069a2b113401a82be9a27030c0724d11889e08b40dc4d0f8a52043c1cd45f78c1a179635385f681ef194c35d85e481e303dc00880f0893f01ac046449b893e106c24d4d0d9a1604740764d0b99d605f408d80ec9a1311d424e4d058876131c277859e99d70334065817c8c2734143094579882213141a745778aee160c2bc4619835a33aa2ecc5d90c31193e33e864e9a0f1b0c35446478d76194a2e5c5cb0c8d341635d86909a0711dc23a8c6c9a031aec30d4693803603d2335c10502f917462e8866a8b9f173c34946498b9e192232dc6570d6e19a2162c2ad05891876183865b0c39185635e861499ff033c07a465b8baa196a67ec6bb0c2533ee22f847099f3034407a40b3816633de34085ef8d5a17ba085c109021a0082083c10b020e008267ac10101fe0082679c0930161144e06782148a1b144c214850c99e309944724cef84da2612676c2e306a20b92675c0cf09e60852674c16302d60552673c16502da05520dac1a3036933962c585830256097a671c03901e92e466718b91004a00a45f24b9199c62e7c0178b9099c7009c01680331725) (ReplayFast.packedGroup 6 0xa5457d8aaf04a625322ecc5af03d5164e2138e4a8283176432240e58c1a284c5238e2b052a0a5c1088de9042602fc2798ad915862adc53a816702de08ac2c980e515aa0cdc56481530ac2050443f45938b26162c2b883370ae5039601a8295052608ac2af8b21129e256435a826901c9284e5098441089a2cc2509c60d052a0a5c5558ad88c1b080c3068451089e2cf2306cd19161e284c7158a9f16d22e1401b860c970b38e45c24e6388ee1262730c2bf1a3a1262306c22d0c1938e614a8297155534665878e2b04062c9c545803317163464306c1b709ca030c303860f0c1a199c2fc86a706e2038c1d585029a33080c59e4b8b845a2cf2590c4e51a312c3e14a82971bd129be021805694270a5414b8de9164229bc01b82a501be117c14b82931426010c17c86850c8a18f42f185cf00ae38746ba4a6f96422bc45908037052a0a5c14c822d0422084c00d843309e6074c5378b0f1cbe06d40ec8e391715397e717860e9643080c14a8297164237a459e822d15152c867158b270556295c06f845f034a0a5414b8299042237a4109801b1516138c219803303a6105457f86070d1211dc23e8b3706462c8272ec1e50369396e23b86b29cb3018c1de83089caf0be415e4d2b9a561262723c4991c8e1a9272ac08107ba3422729ca5703ae2bfa728c4f10875393e21981d29c8b01840318aff1c8a2c82726c02b057a354402a4acf959e11142218ab6959f2cc42288ace8baf18ac2eb4e4b8866142a724c00d002e03ca59ec295052e2cf45558b1080ff018403f4e478c2206d2722c2950532123c03981d29c870eac2384e4184421052072c5f901c938fe1d889fc9c7b11146db8414940b0e945024d2f9a5e06d22fbc0c1044217da71dc5d30c1d38e614c829309be02ec1004da39b460afa71bc0631c6b183c2f480809c670e1c4f242a788ba0a9a718c063010138be32182be9c5b0eac1b84e2b852a0a5c70dc0d909fa086257dc2950532293257ac295053236aa555c4f30425037e06f8aaa95bf018404040df9c362b7c10d80de95c70bdc15e40df95ea111406f8ae315e300dc20a860f0c862bb617a82bc95d305346714a1d8ada143206fca1d01be0b9c57a8445052e0a4c01484150c1e18242f085cf15d214b4127811115d92ba6173847108ba2ba2576c057008a2ba617e8ae894f721d4439826b10fd293603581ca8bef038c2fb841481bf0a4c14b80df049e059c0b78aed058a0c9401e803b15e2054453d8a4d027e21ea576c58b0b32115c29d40df95ea04441268a1d0052105430785f91c562bec22b850f058a13c401e803b15da29ec52680c3027a037a715caf5049a14cc4bb4e2985e6117402282d09c4f038c712c5f7036d388e14c82930401388627580c906e1387e06880f2905720a4413c82707b220aa70dc295052e0a4c10982111bd213cc05f8a7b15f608b4019844f036e183c30685f90d4e038c70d8e1d822214b41274e1b852a0a5c10984e309e6140c57d4e1989e2360a70bc0370baa0ada70ac379073d36fe27d8dbe9c2716141ce434181360d02708c105023d383e044819502a90ae6021802b00ae354415c409f826e15541e8409d813a027c0104e0d8b82382269bcd3703d5382e29382388b4f169c1ec82ca9c13066420b4e078c6e35da6e9c18f1ba535be22882bc9adb12b42694d3d80d606ac69e4a018756278242dca0110b620fc1d38854940335b46b78a009bff248c48183b3101921666ff8850907b216441e47f9875e0eb43fc486787b20f7c4334859875e21624e4c4ad0d152106087839e907b21044e483b1107921061d183a5108121661d683a110b13816093814e9c0705546bc812903a138061d789c29bff0eb441d4dfd852a04ac0be4dfb82560982187c12d061e0f4a6fcc03d01e537766ee82bc9bef12140e74df5825635fa6f9c4f30a1d0c4618881371ad609826f8c16d1b2209826e5c68b1b9533de67b80ae9bdb17441b941319bda04c41084def808606fa6f6c6b91bda084a6d6c1851b5937b627d83d09bd719843404de9819e08426f3c10f07393796082839c8c5b08cc316868e927f0254049893e86230c4409ac13507a5373e25685ed0be2197c3578dce9bc716940c0849500f61b126f0c0390119377e2f586449bbb11c46edc5cf0c79376623282e29baf07dc0e74dd5884e10cc2874d6b839e072c2478d6a9ba70254057461f8c3e134a6e8c127025200826e7c34305de13526e6c4f11b01372e35484d28b8b171420b4dc9825635ea6e3c4570a1d36e625780930cfe1a046a585ef0d56356c6dc80ae9b8b16142c685749b87153c2ba4dc18a42167a1a0c4b3068136fe27b859e9b7b12cc0e24dbb832e35e26dcc1df09a536de2388db58b9e18226d9c093095e1b12364c6c9015d36c604980ae9b5f16540f94dad87be169c1654dab890a07326d4c457058919ae207866a9b4f03ac07480209b4b18bc3464d41825a35026d0c07b1b41368e0db86110c89368604981c3015e356c6a585ec9b3f026c1a14d9d892a1b126cdc55507a9366604a834305e613526b5c13707a5358609683d29a830c341e94d399a5612722bdc30d09af04dc2aa83d289a3135c2bd84d09a6f17c431a4d338d561352164c4ad05920d0a694c6370d6134862e4863a9a3f0b2c688c6830d5d33b62f980b08d93197c2f640b38166)) (q (ReplayFast.packedGroup 6 0xec4500429d97120834272837d089a0afc32086a70c8a17ac2808503053a14142af8b828a0b2a8c5bb80e70222141409c80f08a0b0cdc18f838d94d22d6c031828701010a762068411077a0f742ae8b5b1706357c1918483062a2c2c534805d071a0202106cb89089a0afc32086a70c7618a4322840f081a2db41598d53163239dc27385fb089a089414e80c10a0a09dc10644cf81ce1624205840f0b2e103429d84cf140a27fa267c40b081e10341d58e3e86fb103c206837d13bd08fe329867c81cf2b4c11f8b35099e2ddc6e98b5b01ce112423a80370cfa18fc34f856303c61272267c40b081a133c1ff8139047e2cd41968a690062374c5ad806301ce19f432285eb03ce0202267c23f166a0cb453480311ba62d6c073844908ea156433e863f0d3e20d424e43739ce62a8a11fc325047e2db41b98b8901ce12446e98b5b0b2216242068b770ade0ef42ae89ee847f39ac11f817702d2047a1b9c7af08ae08fc267817702d20e1c5a6811f007a0cf617e82c481cf039c534832f1705039e5c18dd316b6039c1958b7706f62db41de8411081a274420589e9047e133c1d183a113da26f41ae835f049627ac3f086b11341039e6e98b5b00c62e0c5c480e716ee0cf42f28331166a00c422682bf06e618ea2f2ce6b16da133c1b4837d881610344f485890b2e14ec1d189ec86e72bdc0d28dd316b60aa42e4804314710cf65c48aa3005a0dcc5b6837d0bca190468a833c86fb00b45904373881e10341598d5306fa2c6405f82250662038c59a85e50c82345219ec3311669039e5c180e700620c9c59a40e79712039c1938e7317122cd422682bf0c76199c3238dd316b6018c27283bd1cb20c141b9847b018e374c5ad83bd099e282c205840d13d20cf41d089bc867b102c20689e908020d741af89eb0fc216c40c78095067a3522073caa3027e2b4c227822d1c4a039a73bce6b1545396e0ef8e5a9ba7374c18e8a689ceb102c20688b113de0f6c4fa4dd386362e0c56981e506322e0c03b85910b1205a40b88b770aea05542b1814310d5357e20684111a6701cc247831491670bf4459438f819e13cc10b438d83ae2b4a19fc55907fd0cf61c7838d067e0cf4363491d802a023211fcdd30816103448e855907fe05a40b8823f029e0cb448e423f9abe34cc6e9859102e2208c13e8271106620bc11f861904bd39ce7358b6c9ce30bdc51c4dd3923a214c1fe8dd315460cb4534813d0fe939be1928b34812f025c04c85c89c5f1a9c2804dd390a624741fe80f09a67133c2c4840b0b2e14ec699490b881610344854dbd881e10347334db5881e103420882dd05be10b400a83149b6308e41274d5f899e102c699c84d0746214248ec16902e2208c48e8d3302aa00e4569821b163234fe06780f29a6703c448ec8231546089c569490b909621341ed87f4916b13cc28848b3870e2d32451c09b1b791296252836490af0c5c59a44cf899e132442b832b06320c941968b8316b62cd4534803103ce36d242bc4c916ee215c1978329063a2e0c59a8b5b0892215423a88b31146125c71786a29167102c20789e090af102c20789e114d22ddc20788a310ae12945c18835121d228e207840d07b2277a42bc40f13cd215601b8ad2908b357c070481b876e19be337863c8f5f0dec5b646b18b6612b40c68637903607aa267c7af0816103c20884cf123a246c48585b1095a135435886371aee091c47944cf8f5e133c5c1883514d202ec1948b3508921044205836505ce28e45698af700520aec0218d511cc920d60f28ad2899f1244197832b048e2ddc534840b081e05a40b8841102aa050c45988a3111a22d42da8d3f095a34a426747af881e1ebc404481b9a6618ca3d7cad3081e102c42a8411108a206c42b84ad0b62135435786b10be218dc6bb883503f61ebc0f08dd2903707f40ff81f9106a1ebc40d85b5032207ac04a86350c6217c46a58db103ae36f2732c40b0822015c0298e6185ce02b41b2469994d2110c73086991cca0af424886450c7a173c2f1863b19fa28445348535149e117c02181bd08de015c02a8093095e04643624e65806e292a34cca691cc2110c73286990c860ada1c1c0d1070539b61d5897a9cd7103c2068e6886f713c41bd4e6981a20df2733c2b31aa539962218a4f08be11c4730c2f914210fee2dd83fb1c1138e61ec88a89bdf155409b82609b6b11d46d1c4491cc134b62dc8d2c9a37376c237462d808e06f2258c1bd037e12c428c862c8cc707943314d1983ae2f02689c43303a12e162f48d1a96d314cc280449b8aba126a0dcc22903c206e2590c22b027a344a56cc44503692b566da81b495930aac063805f0b912b0e22f804303792ace0318475060d2abe2a785708c2b117c6f745cd8c2a1732420c52910812a7e0178029172d0f161e28d82950b00dc22882be91730ecc45c4a8188a22bc2529c0c914a529d62288037036929ae22880370baa0afa529c4eb06e529462b688e588a61442306c60d01ca239452b8a53006e114410d8a511cbe06e2528c1d503c6294457a8a6a91cb183407288e4948f045c02b4a1388a200dc6d148e5852a284c542821b129a094c4724a13852a0a4c113894d12a6099c46b497f84d6234a472cafb150118360728ab3052e0a4c30688e5040a09944bf48e5852a0a4c4c2827911c9183652380e51566) (q (ReplayFast.packedGroup 6 0x18441b54369947a2d7c04b838315ae0da403182a9034611142e481b5017e183c2f48371007a395c59d43838c0e0daa1b8c0f5027202021b5cad915ad0da60218af8860306fc0f381e115ad0b3e192802f00622aea0dfc32b008d031e24281d08133117c5564055808e2a5402a8325151e00c404b844305d60af41958aa700c618fc34f840b081a026409c83ff0ab20dc4684409986562a9c5478031012e110c17582bd0c8a17ac1b8808080ab011c0638047152a0cac5538475008e2a5402a8a7f034a025c14e803108860afc32182a90c06151404c80fb85f2285a04cca7f034a0a740188443057e190c15486030c76191c03183070c7a173c2378a7f053a281c20084cb099a18f42e7863b19fa11c428b868d0c5e0d0c04c809b037901561928a8f012e285c018844314fe069403182a9053a281c200804305f2015415e8aa90c7618f41bd8cfd0c8e17242e78a99037e0c2407d80c908e211bc23d85ab0961031e1928a8e80ab1104021802500c60be415e863b0c7a33f432385cf037e06f4184830508e211bc28c809b095e11ec2988da50685011e03b816902e2031c0238a9d02a2015214ec45f14fd015655480970b12102c2cb853b0a6601544f983db115d044e17d8a16808f031c0898047053a16242cb853b0b221624205840d13da27cc1ec89fb064e15ba14ec113018e011c14e8e6b0816103c206836b0a66025a14ec09716c60b3c299829c859f16242cb853a853b025c7358b53053a270c17d8a2a853b103c17e8e33168906a622f8ae6808f044c06380970b12165c29d8047164a2d042998055077a39ac5954055881a27b2023c597018e162429d8113012e011c299829c808f025c023845f15f9011e04b82f50062110c15f863b0c8e2d8c167863d0b9e19142f185cb054a165c2c4853b081e103414e85350a5e0e0c1b4842f00aa0acc6a98b1d03521a2457e82c70816103469a804707460c0417f89ca80ab283467e809708022bf45a881a50d1211f423c847b0d1e189c6aa8041148211bc02a8d5b03790e0e205840f081a0dae5b983bd13d20e8c4ef4369881e10341c142cf881e103421084e31cb20e0c5b9429d8b221624205840d13da27cc1ec857313f5044e0638113004a28ca089cb7f1cd62d9c2728097022611045ab8063055216242078597081a0a745bd84750a7614cc4f289ed0f160da4302838b00150a7614e8327165d0a761c38e6b16ce1394089844116ae018c154840d057e18ec344829d159a0784488429d9cd62d9c154840f08220fa418089ce8227117c57940c780ee025c1c680c7053a0b3c59783390062110c031816902e2103415f863b06d625c4566815502260a14454436b870e114c04b844306f62d9c154840f08220fa43c089cf0efe0c041e080c906d62c5c34484f308b61444251843a87d30da41e0c5c907172bcc0218a32870f068c56642cf853a018c1bd82cf077a2cac2218031057e19142f58387028602021c3c1e1158d0b4624284a8859f103403b816902e2050c0aa88a8853b2d5c0a1807702d205c40aa8ac103c22192063c37b012e103c22b803d058a0b9c19382fd06be0d740638b5316be0b3c5a28387121d031e1bd83c1018e2dc45178b47087e0094022845d053a192c1c582d0853b195c14e438b8bbe1a547218e64853b179c14e40c78816103c200840d08220ef44f489d113be1f844f5818f012a12b42d8838714122d3c1a1847507160e2433286611cb217fc2c08659018e13a46f643c180c60aa41bd840f16ce2dec5198b4b087e11d4012804508ba0e1c16886510c96193c32b83090efa180c1b5800a871b0dec03b816902e2103454e8a9502a22a641de88a902862a721b8c1e514f10d1601781b486430ef4529429d8d3e0a7218fc0cf042d0b3e0f28ac0853b018c23a8e5906120a740f28ac6853b018c72a420d8c322c6a089c02f088a1752073cadf1bbe19f204bc2cf16ee039c551820d012e2cd422b803d058a0dec5b688b3041a0dec5b68097166a103c20689df077a0a72073c11301cd0b3e7378097859e215404b42cf88a22b4a0bdc8a7074a22aa023c04708c20b3a04bce71057a039c04b8aa30227045c51c40978226102c20780e70822274c106837b16da0aac3c2863b081a27a44f08369012e0e241c386410cf219142f5811101e204e40bd855907d20ff45bb417b881608344b980e7022203c420889d3081a27a41bd8b6d1416166c0bd840113ea150c18f8b77077a2d6c6af81f3128212cc1a286610ab6160218fc139029a0c841c641138c76199c106837b16da039c505840f0802103420883a50762273c3be89df13ca140c4f383d916ee0c7c0898aa30782133c58c84eb06e1044e0c582ab0186044c04b85ff0d0e169a281c0e7074a103c1d889e50cce08341bd8b6d12de133c1b884eb16320f0455180dd114e05a40b8850187fa054a1e0c3c10419133e106837b16da030c0648aa316320f06121861886e726ec1d289be853b0c5c5ad420d853a2d6c1068856853b28e414e8b7701ce133c08b83bd06e50a76737820d90aa2e2422682bf0c821a9c10684e5053a1414281822d15a50c866af8500863f0f040928b5b1abe0c7c1908b0b1706186c534450581ce2e2410684e5089a0afc31d8667053a030c7164501863e0c845858b8314d2077c56f429d81ce102c207829d06fb) (ReplayFast.packedGroup 6 0x109c26349ff84f609f445f48bd84f609f445e49fb80d2019c0be49ed80920b824f5c489039d277e038817c90930e8c42445458a8a27ca491c3b11345247e00a82e08e2b12240e647138e2a1c4c21d491d8c5e18d200cc01905c123ce04988c891d710bc21984c690bf217c42e826911a1217e13d826510bd175612e85d504bd04ce09981ce8d571aac48948e188fe12a2459c0291a6214d223dc4c108f5218614488609153245c40383b311fd219e01c80ee90b30e8c479472587360e5c08682e08db30acc15783968d571aac40346d78dae1b6421d47238e461c9421d485790ae248c1d0891e90af0eb41d3891a90ab243c1d38916906b0ebc489482589e2143a404c12d07011ebe0c287b48f170fc41e9478580de073a3bfc3f51ac11df600d801701551b1e2c385950a75193e1d888aa88c3193c23046bb976a088c5e346b782d608e2119c0f904651ac614288908d5b0e944f146ab8762245a097c137025e0e02316cbe1199e0bb4669446188c218b2332c6650cc501fe0178b8500fd1a9e68b83088d4700cc0da4699874e212234ac54510b11a3e1c0839e8d13146407c86c68d0b003448e4669901a0e8c404466587620eac48d4663901e248c1d2891e8c9f185c3278d348cc319845d782e91761198617882f718fd18a60138bae8c4f0eb4401461b99d603b2302c2f305f23312301c01b011917fe6a882ba8bf704ac12f45f984a632f22fbc64306d517d62fa827d04ca23aa2fac8e104e223ea2f2c0d30429177606a82148bb7346c15e45d580e2073a2e2c4490d7510de2908436862315541884479831e11e22cec02f1cb9166e14a8d2c8b2f068c331455b80620afa2a2c3b11c010c0622883008a6b00a456c4531806e2a7a297c5211c290c3e1f9830e8a0b0fcc6a04503854a35a21b5c44306d513a62268ae2886f10e421b810b00420b5c1ce44e799d603d2271c5291bcd08ce28c823286870b2c6f58342899f04b41e844bd8aa212f2266c04b05bd132e0b5816302a112f6096837707e60f42243c487062912c61f98380893b118c17043e78b3a1654207810d073a0ef6024817c86430ef419083e70cee19a224cc4ad012a18d431985f10c5e1aac6cc80b088f712f421d4479812633dc6ca445d8b6a1ab220cc095095a0d0a0cfc19f0b89104603581d0880316dc29d4225845a089455a43e987b61f821e0c4f30a150dc6327860e83530c9c5bd40e3955a038c07d83e90556038c0238a4f03520ca457341a981c6287c0148685037e19143088ad903c62be2071ca1f0052111408b85f715c236f457780c3044e389a04cc2fd06c9010622f8a1f08be010457080e304360262020c04101c6089c04c404188ba117c20c804701f606fc5278099019e0dc401c802915d6010430781e30369010622d85e107820102071c40b081e038c4b983a512dd038e0d480e301310ffe2ee85f481c7117c50f82fb083200a40db860f0bf2178402b800701c6011c1948a4e81c700cc07141a98352106457880988083103c20882dd1aaa0b9c020805687d339ac57743c1822203ca1c6ccfd0bb50b3e01c80f2837b010c238861303790a7603581ce84a30944736882884a30e8c1d888248227114c28740fb808e291407d832f154d03ee0238a45071a025c0898a7903460f0407d8aa904a2025c14e84450552180c32182cf151e0c0601b82bc859f011c1948a4481f7011c5228097059e03ec1808457151d0b3e1e0809714f211141678457151e00dc15e86450c22078c56c43c188ea11dc54a8d5f15050c0617380fb151e00ee01d82c4859f0b3c53c8047148a025c1808329151d0e3618e8a948603068c222829d055600dc15e863b0d12138c31e85cf1aea14b42874251881e103427284e71532399c54440b3831e02ca0dfc047065e1a641938a5a808f011c18d8251037e29e2167c37b1531094616781bf008e357c04b8ab106322b3412883171575094623b81df00c210fc152803106022b747358ac71ad2186c31d86450c7e094433385eb0d3e0e3c040849d156a0f74529438b87ba0f7c4f443879bb635d2180c2a51cb634746b442cf95ae06fe0238097037e0c04167437188be2be2167c4451abe0b3c1b8802f036a183c32182bd062e2cea1c1c01b01d90dc61738db505de2d3a19fc0430d6d0c0618080471abe06fc167802f012e111419f813906e10cfe18080471abe06fc167802f012e111419f837195be17a43078e5c867f011c0df830108ee01846af82cf005e025c2228371067e39721b8c4771abe0b3c0178445081610441b88499093a13241c18317165e06d430785e90c8601fc73082bc86e300bc22283708707102c20683dd10ce2482180c047037e025c6af831706010dc635286111cb90c06586802f088a2c0c72f830086d307cc1004301805e0e0a167c1e503ae2c320dfc31b008d015606780ec808f011c02a81bf06020da41b882cf00c611d404b843f071a156424e86a30c860cfc1c3838a871b011c02a81bf06020da404b843f059e0dc40318475067e0e1c205840d07fe04e404085eb0c8a0e2e1928aed15750cfe205840d0c1e182c2f4833e870f025c1b482cf070710fc72e4371859e025c1b4843f158239747358b530c1e190c1b8832516490dc61558d6886d70be415d433f8d3e020424e8139067d0da61b4802514790da604b83690c8a)))) (q (q (ReplayFast.packedGroup 6 0xa542e98ab701ca2c4410d88d094672adc03b81e51ca62bd459b48dd852e0a5446e85d3956e078c0ea8b3715ea2bfa0d4c44b1a561672060c189031a1ec2030cacd00c203041948b2e81832dec51940619466299401781a900c22dfc22780c116ae06d43078643062e2cbc67782bc818301845bf844f14ca018c15485d3005e06a40d181b50c0e1724060804680c301842e9c04315e50186532859102e233c45ab8d5f161201841bd8b670556174c06080c9162e2a72678ca650552018c2e980c119e12c5e58b8261071d174e01781a90346174c3078535012d33c60238a6496f706a42288cef1c2d06a60d181a9165e0a9401b845119e228cc6888b5716f62994023806301820aec68a8d2096f70cbc0f18b7a9a2b010c57e4d119abe2c240ec81d716f60c8c5324cf183522cbc5198cef85f2025a0d4c32914ca07940d440c18186030458b8dbd16cd338622882f71c2d130e14c84c30b3d334e0828cc58326047a653c63f07c5120e2a8848307a50c4e2a8843b06260f4a267c4ef09e2133a651c1370aaa097a63fc457058a004c21d44838562114c2414c07826e366a2a9c405080627a22a8c5510aa610ea601c03d05890e0e00783829407102420189d280071024202800293272ddc09f86590cf20f8a241c4830875136632482a688fb13642cf406588121014032847d0615246e20384031326246c13a8a028ceb2e1433a8b8897e716fc28f853a977718442ce441d880a100c1f983f913950dc620e8470860b0dc415340038c96172c32b863b060a000c15e4b77881210145bb4b89880a100c5c44b95880a101c272836c971315741f04b858812101423a8302854f102420382a6970719c41db4b7780c60c125b8c13f07c5291618286758c8e19d2166c2ad05822912022c04505992db623a830896c7328c65282f317752d7e292839c96b736fc10944ff938a257427f89c289eb13e427a859e96a713bc276859e96a3147428d843a969f063469b80b085c7141c200405b8726012c17140598a3e0e72000c05b00020162500c2dd14022d36232859e969711541624b478b82105a586c0eb01d20a646c7817d0252369a585c15502520c5254fcdaf04711af65a382990d7a0fe40cc840b082e16142c3835306b62cd407480eb153e1b640828de51ac600646c7866b1bfa04b40948d8308662c2a54fc19907f21af45a3835306b62cd40cc84170b82161c2c2840b02aa33a46738a9f02522c340f9804d0356369a5a3c3f9168b0d840cf836304012cee138827d13092a7e36c8a9f0ed92cd66b3815089ab16ac26a4b2188a6392c254485590aa2c8467888d6964309e4133894c90ab23c467789528d7b0fe41b081990816067c20b83fb0b1617041a9835b10aa0abc042808b003233d459086bd0092369a00cc431003121562c28de50b162154595cb2511aa23b413e8906964b2c944a8828112cd2c9613c82871335215654f8b2510aa281c13c82810e792c960448085011633d408f86bd01d2363c10046bd810a1af408f4b219c22133408f4b19884a10b42544b0d94020b7426682df085a01246fe8b0b83a207ca4bfc8d112fe236a581c48109511896317862495fb038c04b4af98346010c4c3ce3b03651af604486bc84d709ac4c34ae3804e2b8a553c451154d16be2d585ae940b12cc6cf44e9805613a220ac02908291676225859c8eff15343bf452f821214ba187c553061d19a65348d708ccb29a4502449d86921272331c6630cca19a2424c37d109227ca41ac807106a23fa4ddc9bf13860e8c4dd4af7900e244c1d2890e94b7325452d8c269343079c0ee81e317e51ab635689f08cef268c44583db134118fe33b863e95e32fc40ed8c5e95c32b840ea81e1180d1ab6356884e95df16c468f84d294ff29fc0f54aed83c2303254aca9503be07945d54aeb88c60d242634ae797320bac5cd4a7f9a5229fa570cc6903b62fda56fc1e103aa300a569c1d517292b060ed8baa9563113464b4aad888a3382553c44908863252551c4450896114466743078ca60c1a54fc78d074e1e0254acb9503b22e4a52dc1d7195d282e5ce8d19176d06de02180291a6206da504cc8503aa329a4c1c1e51a71036627e80d8910700cc5d1426984d22224476827313051fc652d87f084d3220c13f826911c5220e431826711051fc63f88a0889ab11b426a47258d3220ec50589c28d2b16542318725140101fe222807e8a8b1a542a2884c83d716cc0f54a8f88a2385a268cd1109a12a0e1768c1e9247269c4918832909327941d28850901f203c1d7890486fb0df4424884c80ff075c03f4133896e04cc6bf4a7f8b66134a3f9c89b07621fca313cdff0762189a534c2af055a0bfa52dc7f10312060c3fb426b94b609ac141888494b7265413488ba8bbb09842ee825c949f0f5c6bc4a459b1210ea51cc2d3073d28be1378271112924f604a8093127928ae196819e81b303641c0456f87da15ba50fcd2f00ad151608886950a8a0ecc4df4987911e261c13b89ac941b034407749ab89e6085230ec2530c3916be2d685af13551fc60c8818503161fc24b0c96712c60f644b049b1851226c2505c3ab13751a6634c83a90766279234cc69910a1280623182dc90b71094500483d907a216a443c26504f609f44434a09906e05fc4474a07933e269c1d38996940b35cc23182fe9403) (q (ReplayFast.packedGroup 6 0x356c310862b0466081439e46e18dc21b8c38582850ded1b8e136826f0de51b86381873104e61bd236ac6d50e061cc413a873c8dab1b5413882870e151b56393826d0ead039636a80e50e311b66132870281cb1ca413380e50e951b5639481f50eb91b4604a8b4e8d9f12b453f4499831a16cc24c468d831a07aa341c70f0ed209d43a246738e421d8c133875281cb06b40d5825b04ba05b42c780e48c6f151c0928263830e16ac3444137826e098a30ec24b0a1917fe12f825b0bfb123414e45d988be111423845ad806a16b228ec51d08cd16b642282bc8aab075430e4543805617120c1c185030606043ed4263835a06ac2aa82628a8316cc31b4499893207aa29fc44d05790f5654a8a0a8753163c2b9438985f232a2159c1cf04c10ac601585fe855f150429f8422855b16342b9412395be2bc207ec1230e220ab415782b302460e640b180fd0db2161420b87110dfe1ba2091c0fd07120ac4511812285631e04158835b02471e1c091878087131e041c485fc85631db41d3878c855b261c372415f8b522d3a07ec0fd0f0e0ac4091c2ad055e0bfc1d0876c81fb0d6c158838907ee1db41d383d70f1a1e3c1fc83eb048a1bf43c1874106c60d841a981230a860a3c07e86d10f121dd40c085a5012a12b40af438986b61b941d4876c85631e0451787110562293c367838885630abc36c859505620acc1cc8173069e05ac2c683d510820a3c28a8711145e295c36a86730b5a1b841ae87590bb21e643c987a30f3a1cb420185430d1a1a0c38445d982fe0abc158834f051e0ec43c887790f2e1e6c2028123095a150c344868b013618c42ec872a8dc31dc41d887728b5b1ba437686e70dc61d6c37886e10b5a150c1ae87090dd6272433f46d58e221b94517835b0da9295e1fb8711149f1b9437fc9870f0d1b563b683b30f1919ce5178673075e0ecc3cc46738e2228bc37483ad0dd917f63c383a50dc90e261fc86fe82bf10140af85fd0d1a19cc1c446cf8e22293c1fc86d48bb317643674841855e0acc4208740949f0ecc1ad876c946705c42cf49df8256096a1bac407080a0dd23bdc4c906760d923bbc0290896391a3b5c44905751cb625784ad0ef6277c39645ff8bfe015a3b3c58d0ae10f0e049818f015d0e261c483c28ecb063c67b82ca8ebf12bc57746cf83ee1b3a3adc2af0566101c20486e30df61dda3acc7590f3216c43ce47598b5616b43cb46cf83ea1b3a36fcad317251b3e0fc89df0d9e1d7c36f8a6906c91c4615782b30df704141cc46df86b6277c3ad8765095a02543ac80510dbe1af437d87670ed6378c3884767833a1d862dd83f7082d1d7e3b286cf0ece16c43af8760944706745a347678d9e1d944ef875b012a0ab4157875f0ec2063c0588dcf05fe1d623afc9df0eb612b404a8a2301620d6c2f685f10eb2197c35782c909aa1d7c3b38a2f8a3e1b62511c181030e1bec35e86de93bf131415782b101520d3a4c3c3b1074a261c3c6851f0f01261e1d286d90f0115e60548578929f07e40e748dd832637f2468c3ad134d175e46882290bad23464688c39043e30ba468c21d045631f23ffc7ff075e23521e5c59f07961c12467c8cf07660eb441448cf92c60ec440f48c5875a25ca461c2af05aa3944386448188fe12042cf4343895a02541a148c188a6221e278851090a30424386484395462a9c642843f190520ce2838509087520be2de8aae905b073c0e5848d04bd1196232851f05c9201e61a821d18f50de615782d502120e6c1bc843a8bb7110c22f85da8feb0824419477f820a1c3628f839a8e1306141ed82ca870f0be41c3836a891f341c238407380e6123c0e7470589ea0e02326cb830c99183622b85108baf089c10d8c4a81f303e42eb82328be7109c21985108ba729ec4438a2f110117364a7895904ce236a2c0c0bf070114a62078dc0862336fc10c42ab821e14a411c41b9889e06e20b3c16702ea047a129c32f0ae9082615581f503f61eb40fe884f100e094c3fa8581109a01ec40c820908f220bc1eb83db0622212a2c0c1fb0f5a201c0fe884f04a61fd403d818106a60d6c421883b012a12b405785f309a914662a78d5c89a31094217851084a7094c15543f589a23652129c1f504a607f44274253900e094c42985a31032065c28c884d07ea12bc24a8093031e09d43628db9059620bc03b8a4e8a330a840cb83f9082d094e12983f583f61eb2129c1fd04a608ec4164323825a1dfc1fa8d4306460552129c84f04a60aae124885084a70a3c2de85ab0a3207d440c8807095e094c6ad8d4b0c461aa426984911a86212c1fe84050aea14f42c042538382070c6e4882e8417072c03789de841306046d0420797fe075460641bb88862ac2072c1ab03e5037e6e8814e81872adc10385d301ca391401782091516037c5888b3d045a030a06fc0df052e088412981bb119d082655b80e5005e39142e9820701be069414a82971bd22c4412981bb0e12233c1048b311446010c2e6861483770694105820503761c144c34253852e0a644608205118503961038a5701ca2bec588825315fd030e14b82951c362c9c1558ab701be03940178e4501862be45114207840e18345198a8b156e0a5446882211715081e46e8ab701be069414a82970532174c462870d03762994722802f1bd2234458882070b92181c56781b494cb) (ReplayFast.packedGroup 6 0x10430d440f808212021e5c0410795103602087048817010446e420b8082082a188c04106210ffe02084c287b7010421543a1808227ea1c5c04109e90e060208b5286f7010450043378082139a190c0410b350b260208dbe844b01046fe422180820e020dfc041064105f60208d0c82ef010416441718082342a0b4c04119d5036e020859e812f01040be406192c60e8c4af404787422792020c17100c2036c0208177044101060b48a1b008e14b404b8afd0082176471e869b006e18445138a1b008e05c40308333066228446938a3c82ef0ad40df40db81b605a60238977008e102c2078973074625ba06dc52d044a011c0bb8169012e01041bd83ff01b6045c08f833686f700a471e4337808e208a112c17100c20c940df4221864a289a106c42f0a1d03ee01480fb1add06fe04b82f5044903ee6a8836681c707945474047881a05c403080e3143628841138a17019e2ba40238a1081c7025c110840d02e201840718ab507fe13cc06d8a5101f610fc56b40e3812e0bec1108afd0082103422280fb01b606fc07184710d221a6c67e86110c2a14d411781e30419038e22282fb01c60104206840b081e0df412082470c32151c0f18b1a81f7025c17d80e3008205dc205840f02d203ec08f84b506fa123a110c17100c2088456e8337148233841c5433782e201840f181e1171e0cdc5394367805229ba110c22109ca08a411583db1576113404b8533143606fc2748ad70c82157c717422184422b1c1148b7284430d9c1bd8e6b0441162600d81d0881b087410d83ff82e2018404b80fb008e2bf45258333029a2aec07882f502220ae450d43db82e20c94030438b864a2d02073c1df01cd038617d805707fe0382112c2fb144d0886206840f0442399c1128a9882f7110c01a82be82e305c41c583d70b2205dc2c4840b081e05a4424811f01b606fc2ba417187b605c4205840f049a18bc07880fb01ba05ea317c171121518ae45588a7074622ba1c5c1711cea05c4205840d071638e4455438b881610341c543db82e2102c206897312e20f6c43d4627812a12b46ce425393ea35344f3422d874e27820b8c40d045a094c0b8891907b224420b8c17107ae05a40aa8153011608b412985910c4e0f644bc827904da26a44c8825f019e091c0794627881a27bc1438970848b0914286425384a6102c4894253845a094c205828712e5094e20589f4845b0f5c0b4817102aa16442c48252844b2dcc1168ac6844308845548a7904462a22110c225163a088456e40e38086038a26ec3f91c1911f626e847c8c43128c25384308b5720641d889448aa30d5410045478a6a00a4303860f0c1233f42f085158b9e185411785148a7b0924100451b87ee067a28ac4711c3a015a26ac263023d0ef602583bc814f029c01044d3830e014467684d4897f00f470f44b5804e291a231c463169903f607e8832890703f463f447b81fa120a189c0fd062510ee07e855081bf03f406f443581fa3742218c0fd16a110ae07e8b0c884303f423d409d81fa02721dfc0fd1b4d0e0607e8d3c868303f425f432381fa12d2190c0fd1aad056607e815885c703f46a242c981fa3412083c0fd020d098e07e8cf4821703f4085402181fa0082128c0fd087508ce1288976803f10843594013803e004c079423182de28ca0e1c52d0c4d0296052804c837715343c541b9805e06e20dbc451037503060c880c0824b146c17140ed81fa07a40728d8e803b112424b401984c606dc0d681ab01da12dc385853d024a0ff4707812d0e3a151c1b1871f0b62100c0448ce901ca12bc1488439003e10ac00e843508620d5c1af871700320c54389809b038612442698dcb0d5e145431782c90d1e1c6a0e1c53d01da0ff42158013058a0ce20dbc23104da03940e18125015a14f40d580891342048c119835706be0c6c193801915c20c840f0845118121b7c17681b6864314f407683fd1c1e04b409c8559087206b400f81ab18ce31b46388321070231ba118c0e504c612bc092853d035a06ac07684b7052202241b183fd1c1e26840918751025a0d5c1af84030b621d3c3a4874709a6026c35786a90c5e352c1a082c911461d340ea81db05562fd45fd873f077e08c46e54263824a06b40d580ed096e098c0fd867284c707fc092c263024a099c36c4125824a098c387826d0e65098e0d681ab01da12dc09286210e8904960fe81ad035603b425b85ab024a092412387550dba0ecc3a3835b07621d42092c0ed0a7a16ac2de81970646049413680e5052210e4215843508620924123823b0d961c8438e87230dae1c1c04984af080a18da092c53d01da16ac2de81970646039414886cd0e761ce404984af080a04942a38249048e08ec4bb86db04c61cba310c73104f21c2a30fc21b187516ae07281e9040114f60d681ab01da12dc370423383562bb463a4137895e16c430f8d5a81db04dc38c80ed035a06ac140828b0d06277c37c41378e3203b40d681ab0ed2099c13f875713be1c02076c1fb01da04dc11986f505161c0a119c1ad035608ca076c247049210ac21c850b035a007c0d580130bae03b4119c9df0da904de11d86d30e86091c09b81fd0f3d04de377818704921e840728093026e1d5c1198726826f16ac07284af052206b40d5813704ba096c3ca853d0242101434442338dde09243d080e50386))) (q (ReplayFast.packedGroup 6 0xaac3d08d0e8a5f003c2cd43c79b060f1c297884080eb01d408546f58dea208a429c81f125625943908950909b13ec6fd484b92aa24bc414872112f921160db844f088a33421c6c58f07190d3610884810426034c1a688ea90830e2c6c043d992f20f644b84833967626a41328990901f0f644de47e7820a0e6c094c58502511f864a9845d12e513e6687884884bb37bc06c825d04b613e409747d7825a0f3a094c58d0b2a14a208fc15502520efa07fc513042a03fc08f47a18f4203623eac1571af20c7a023c04713751e866f786c08ef32ee410f8bac8e8330d41158c968e371d04649821b197519862c685950b3214a2116c71b0429011e023822c8b13118c1284311891a095c2c48310897b010c22f87a0861f0c3c25e82508c0707e414e44c380de130a008c0110c050bb61d08de085d70bac5cd82f5172d0bae17b82fb1831076617582ed03b2198238cc5d30be91c4e0a9832d029d155e12b855681631b0c47980b08cfb1c4c38c401d803a19f2399c7790e651c1e57d870708211ec623b8da28f5307e403947a583021ec23d1c18f030a1e9200ecd1d00391e866be846e8937112c24d479f864a067a2abc48d0aad1e760698214866f00f419b479b85f62f323ccc6e901b51e5e17c80e28f2b11dc0d445f7958617dc30b46139586184c2cf40a9898a02a23c9c1ff0d0a0d5417040a9815207ca295c0db08c614aa3c8c4d701b10e0e4338383019a032c3548de081df0c6c26b40b981de02d405c81688d1f1904299868e8f1f35b46a384188d93106404a86c88f1b07bc4f5478b81aa09823c4c0d3042d1e1e5ff813d186d1e0e5f8813d18551de63bc899b051222223c0c1e1184d1d1e21987468ef309f413d889e8eeb0ebc411473d8e7a32023b9c8f108ba244a103c9a1040d1cf6666822319611b2e365891911e20a0c432472d82d61cb22c5c5990b1614ea069c0d30e790e361c682e28ee305a4079476d8b8216ec286476988a6103c2b284a8874b1f5c3d483a50fa91d8e2228db7036910ee2b3854d08760ce23aec9ab09e61c6e06a80d30e36084a3adc83b12ba037444c475991d60e021b9c373107517662e785d88eaf17642228ad48eab159c3a44753803206fa3a8c28b04fe25623a7c48d09121b5a3a6c5b70ae51d2e0b2834e8433095472782188e9316342c1853a810f16dc0434747885212a23a2c2270436311a10ecc77043a30c2396c163029d16b617b85ac8e4306243a240df8032037a1edc19307b51396272885e8dfb1bf439644e584f21c82073c03101cd04062de84e4814b0404052428f9186016207cc28f01f11d162578a7e835307940d4474383262cd23a0c229043e31e239fc9b1112513f627e812f0d811cf606a8096845b08b44f9473b91a2265a39cc10b0735011e1d680468e6721dc4a8828312cd14a629480da8beb17d44bf472d8e5a218447d4731900624141d889028ddf16e42ba408788621bbc2b280da8107020c04380208dff153c37f472f8b1e15d2396c27d04f621aa395c9170e56244a0e1c1c3101e37fa395c3a3121d1ca647f8917075a244a393c6fd10ea0a0443f472384e621d2390c26704fe21ca38fc84b109a0f64429471d8a4a119a1c6c52507191c6e14a80968e23078c38847198e322eda025c04b020a0b92385c70b18c91c3e0f1870e8e3307545e0471783b20794605471383c607745d5471183ba31ca103c20703b6078463a42c5884e0b12387c1dd18bd1c2e0ea8c9a8e1312340e64707891a036a382c5bf0a761664382404d8356046c0b4803d012e0134038802083bf2ff40ef8c728e0b16fc29d8bf30b1a0dea16ec2dd099a382a381c2ab10791b9633082eb03ca1b922e9c5d304fe0a2c13989888e0307340e5842d123d1bfe2dc85708dfb09e4142828711291be64bb88c512b91bde0c387b88deb0ec44b946f38a4608e2297c39101b510de03881d086f310dc1bc852e8de30e0428746ef886214ea376c40f09511bae08780968dd30e0428784250a551b963728ae705f22a0a373c32b033d1b9660b8c1905e62e5a294c5290a4a0942371c7f5133e0e944d1438d85aa119a02bc38d00ad1b864cc8051106d1b763f083d90fcd1b6e0c587aa8db3316462782f91749149e23182e08a47149c29182508daf14dc29c80da8dab0bec1778b988c5b121412846058592144a1cac04b07290e260c9814e85d718b43028bd105d62f5a176cb6305da0e245de42ed85d60bb45df45ff80d617fc0e546d38b6e15c2366c16d02ca054a365c6cb050209fc45846cb93520a2c44545ad822e2b8c2d68645000e178c25a46b38ad20e02357c0cf00411aa605c80b5012d1a9e22b88868d37233c4bb41b39c6a06ca347c67107691a260f284750351018603089768d0711d4353448b859208520ebc683091630840eb8caa891707640f28c088877122c18a43a788760f4a0e9c25903a5018603083ad074e25ea341cbf91912077c635467390ae241448083a312050e561ca8dd88c6f0a5c081809687db16ec1f684168c5f0e441e383c9093b036c020849c8c3703b40f9459f888233ea2cdc01b01e5164619b84f5828a025a273c39b1ac6042407944e58a9e15ca261c071012d123e0cb8d928857025c21a842a877b114c47285f309da13bc23e84a8808301041de44638082118a23ec04108f912060208b5a8857) (q (ReplayFast.packedGroup 6 0x7fc425845d103a24a40c5875e85cb01341b182c986be1512159c51f080109b63ff88d884d3045c61b423183762c641d3421989ca21820cdc8d5120e09c447141798592155c06d416787f61ca2026c04d02ce07ec05b811b081621520b3c24d009a1af40cd8e1106be011a061c5870b1e15c2038c44b13061672026c35f00e2059c0bc859905320a4c12680bb018600f45a585a901ea0d8c19280d11ac60132061c2950526030c134417f90be144c27d8433056505be17b82f5176904be4cb845d137d04161558e0b05c901c605d824d048e066c1af836300e202dc19b80619c2219cc0308279140d01c60cd81f706c60d5c1af824d016e04140978df700e219ac023412f8032066c1268241025e03fc35c843308521f9c023412f849a091c394826d096e05ba082c19b03ee0934120862700e60ce4097817f020a011a097c19b03ee09341238241025e19ac04b86770ce6046c2868218825f05ac6b3807104161afc0e7842d08660b8409787290df608c233bc66b012e19dc339811b0ad6086233bcd7f0e2a1c243cc85708c4f081c39442318dca26ea0e9c071046212340e945af80c62db22d4c4571805160e2bb86ca8a93131c3a9420d884a083227ec07104aa344c3c44441850a222a1cfc661073d0ef63bc821b04522f2a1d4c3a910c609ec47643a984f20a14444417182e21cf417c8626826704cc168438d8e8a201a16bcbaf05f6320a0b7c6fd0e3a0b5a069c16f02da034a179c58d0b061da2069c0d3135509b613684fc83af077c1ea82f303ad0dee2208b6886ef0ddc64a8447192d0dde2228441087e326216cc95708ba25f216bc85d11b2235422e83ad11a6092c4bb42238d762f8a0b8cc8f19be088c65c404d8aee1fb42bb81ff0b8e066c0b88357023619cc103820b04b20dec026427783ce2ff210cc5d709fa175c6bf871c83bf296c10c81de84c30bec1778bb084331c5c52d417f812e034c10c41098f3a1e1408440c181821b6a092c0c1024a061c3ed40a7814e1faa0bbc17f0f49049606086db106d047e434892504ee239a025c4df0032388c0258453077a15a42b2811f0a6e141c2c482fe823f012c26f8e23077a15a422980190a1e10bc21984ed0d660d440bb81ef03ea359442a40d588860ada025c4df0096092410085a90b6e388c17f86c70e92100409284630a3e353c0f984a70b35012e24884df0e420bfc16385a9065603546c38e2304820d442d784a70946080400c83a9055a012c0828d8d05ae0e346b1852904a21ae42d083770e36175c13083db04f219da025c4df0b520cac1d484910e420bfc16380d51b0e0d442d78201023e10bc2a4804b05ca353c4208573002a1684063826108160a14315411f8922137c39082ff058e16a419580d51b0e0d442d7832f094e128c00c825105b21cac142862b0326047a2d7c9770b5e1c9a2d4c4df065e0d44195874304860924126820105fe0b1c2d487490d8e1d1c3a8852f01e2144c67381f30bf6031a2d4c49112f2254c2d487268ea3055c37e474389be0cac1a8832f16320bfc39080d5009621543658ce70815035626f80d48e4f25d43e9878f12d11c8612380d48e3b1d4439346db831e1b6a245c7210915162620785888dd30e8c44646af8126026c3e1462797662f7c1118bc487ff100c203840913b501d603a805881fb03f421883fe8a8f11142a345a58b4a189a10cc07104311306260871c8c5b06b4357459b835618b22c8c5850dd10de6214837888f700e42c843d988a611ea1bfc3d912e50c7e3c6831084c324543e2878f121105d629780c682e721b440840d586560c6c1ad832f06a20c7c0fa82a104c203c40b9801910921bd406a85d7086610a40ba874684c336ec35582610de90c7e00c8201049e166c0d080f109f20dfc18f459b849e055c29788750e86166c1558791018d1d0e3a184291b0121d627c824e82e7216c439407582d605cc03a4873875223820d9c02f036509b614284e504da220242ec8db10ba0f7c46c486d924e0ec4492478b81520802130c87310d9042610a878b0425035611d829303ea0a7c2eb86b9042a084c3ce801b002e03540848df7015609842c68a388f471e8c142827b11e91e8e4348279111d1ac635888f68f43033c289884d042104ce24281331b550c4618880da8e47062c3d146eb842a084c06a8d7a89fb13944a4872311a50dfe14b87a106fe13f40f686ea863f175c37a4103863e144c081840a90e709b410483b1131921b6136898e8deb1bd44bb417582ea2122330c5850cc11ebe0c787ae90bf034c108473f8e7e25da420cd4f03e505d643981751c562102422c7910d811fbe17e84e28e8739a4096885e8dbb1b743f144e78a42139a0dbc845036e321c2208c828e430a5410846b790fa21b443a87210fdd0336066815680df2f4c1118bc2809301bc02480aa8a470174040420f8a46083c35b8d7e823f006408f8742843f31ec10f8c9690e70e3429443c787160f1a066c0f3019a0552435c02b006a2e7a407c80f1389219e3ac850e90c3254c4c2826f1115217e6c08e69085e0e9a0a0c1410c291bce2c986f3049d215e1a582fe820f14bc0798107019e08e23f6c293052a1c6239fc9ff0e7d029e1ef87ec8147028c05343a98b0e0ea2156c58505591c7616d871c8187030c17b82f514692106330839a8297052c0a380968b37) (ReplayFast.packedGroup 6 0xa4c29440878526021a293c2930a4d18fe14986d68c5f0a4c317449d85261272302c2930d5110ae149842a80830a4c02044638526118a23ec29308f91206149848087970a4c1e5420b8526082a1d0c29307410e2e149838a87030a4c1c04437852619aa0dfc293037d05a6149816881b70a4c06d40978526025a0e6c6eb096d05f6007869281570a4c72480ab0ee104ce0f7813281430a4c0e881cd086e003c00d80a102f917d6299812e8bc70d7c02540b9852602e21d4c3a911aa254413f88768bb700f402a455186ae15422e6c5cd03c2079c64c45cd9802078c6144489852612222e3c4db15d5062e0c587f911721fda2cfc4431bb916660f28ce083bb07740f181d51881077661b81dd185914962928a0881c32f7417d8cdc804f009c08b80e08b2304fc5ee44b5808612d42998590896b0bec25a45919a0e167a2c5c2f90bb5161e19c83511a6515be0f18c348a4b078c0ee8c6885ab0b5417f440f9726079c5db42e384a20b8c20785748a0b2144687821489eb1654282437988660de223dc29308f5131e587860480e3112c038422185260882248c3df1ad50e762dd84c6830b16541ce41258a4a1242069c16101a503060928413018105de0c28176835707fc0d5408d807202340a4829309e910e60c884130fe201343d7420f87821bca083c439041d004e00981068a2b115c378443b8aca10ea282c5990b210de621c837885db0a4c176438385260e0a263c54d0add122626181ce890b341c25a4455807a33e2168c05b05a106ae0d58af5017106ae0fb845305a206ac6f98132835706ac22985b7090a159407e8133039e006c12189aa87cf2ff40ed8c7287bb11fc263412f825e2e9a038c0630b3a1a0c23a81e500de0f74038412f98b604bc61c41a79a02069a097c3e7025e2fbc184832918a10c2617c8a8e825f0f9c0148ad90c0e191c222812f18ba0c243cb8c5086130c5c62a847500c601bc0388309064a0f7462b412f825e0f9e1f381e117dd0f9e0f1832f18b904be1938ce118a1042e010804102160f9c09742958c76191431e8cfd0bc61452149c29505262152217cd6707111036419840d0b9910b60c98d6702a510362ac85f504ea0a044a443d383c60784602439d8b0a08dc245412982520e5a1bfc4531606238436b8b20868b31f41a2860f0c860dfc65a830105ee2f2a1bfc39d06fe33041e98c7d08960d14305869f0c0e191c18b8325196e32ec0318d0900de0f745b6437f864e32d465f83450c1e190c1b58bca868b32fc1a2840d182a31f40f1837e881b0d140f08c7c87a731f41948c1503ca0c9c660434598fa111453a8345196a0e761948c1486ff0cbc660429985322f8c17a8bd285330bdc17d8cd0820713cc0818d3e852f16143b34267808613da12bc01906820802111c3531a65072e31f82be82f3099c4a5413183a2072c2168489053206fa037c02f1c6e0d1202dc05b03ea01ba02dc05b094e1b2a037c06f09be08040bc845500de012c098417980de137c0b8c247040104be1ce83990b0a16341e9840c80df07ec097405b80b601bc097c04d08a602e422982970b16093a037c1fb00b7137c22a804b0636129c195832f08a610a421384250446388c097805b06ca13740cc8e090d7a093c2c3806f06d227b4271869880df093c6c8810f0e49016e100878b0af2095c037857b025a0f4c3eb86c10b1a1d2402d8db080df0d4c0bc81571c92360c31c8d0f0a2605c436e871f00a201ba0bcc37f0fc104be26f82230402388c22a804b0636129c195832f08a610a4213842f0f160d4c262817904ae093c3a48505025d095e0c98e0282f3090c12085c70e0608dc06d817904ae1b043eb442f86ca13740cc86bd049e1f54217412f825e203c4df422388aa012c123813184920cac0cf854480df088c17a806f175d027e35c809f0261134e1df884884b3024c25784d283a7082c12c81d309121752116c2eb03c2076c11682fb18e51ace1d788108bf7081c35541a788ee069a2a4c5870e5d13de0148a1e881706ac13181d1039e03b420544e587fa055a248c2db07390ba617b82e917a90b6636f822d83c22b020c5c7f3113905fe66782f717c102e61728335016a0cac11680b906c60d7c24881fb0d9606547078d7903ee04b4419804d03fe062c16c884b028f0ebc41340b586c60d7c05a84e5032a07dc1728243045a013405b8549028e14bc0bf882d09ed15261b1835f016a13940ca81f7009a0e9c27bc2071069062e02681ff10a502d611684e5009a065405a8169059d02e60268039011202e20c4c18b105206244aa44e5809a03c4116448d839e072c24685fa885f0aac39243df891a073a1d3cce91af2082a19ac01908021d2431086d285930cd4199857684672ed408b8c34845b01341b1822d04860b22116c23309ca01340ff81fb016e07dc05e824f045a10bc219842909ee1d1c1ab854884670d8c02685d70466175c1b184e5092201340ff81fb03ee02ec127884b05b20f5c0ab86b707be1d243a6897885b307fc16c4233848608ca16cc3a705b1062e0c581911039155e155884889cb07ec05b81f7017602f41b186b30aae1392359c36306be19de02688348ae3077c17d83d48aaf081c2ab87490da61b2a2abc72d04161cb411244fd846a13f2087c2ab021e13f627e809689cb0d7c026854484670aac11943a7809a))))) (q (q (q (ReplayFast.packedGroup 6 0x115c02c4205808a132c2048405080e06640a8812d040a0bf41ac8e091c262762102c409080a03de1a989b680b30e6402c8824805b06b419280450272008c54d8acb005a0c9c18b8b7916aa07945bb80f71c6101160118317064a081418581cb027e2d545bb86550c92011415f8b488397102420181cb06b60d44452430b840a0c5c5498b770caa19240228a91057f0bf41bd4205942a0c9418b865283971024201889706a6226a0d6c1cb0046007c0d681b90812100c55c81e112060d4c47e41cb803e008c0d681b9039608140f08ab8840b007c0dc8a250e4e14d455c41cb803e06e455c801f0372181c3238b7716460d1c204840306b60c6c59c81e5121906e617e85a8835b007c2048405080606b458f85a9062e0c941ad835113ba0ffc26b84e3071e262c4c08b15040a25aa0d6c1ad16660a9c328861103722ce45128721157106e60d68b330e360a9a0d6c327062e01c4328864b0c22195c5bb8b5914522d743908abe80e30a9c0228a368047007c0388a430046296419385a914da0c5c17382fd14be297453381b91709008e15f802314c20c2c0388a43003e1014203840314ce283c1b5863b0c82199c3388a53076a295429681ad0c321434078852f1c92343c1fd84d28047007c0388a430616101420384031c3e03c401181391492283c22882f7057a18ec32086470ce219e40e583b514c614b41f285590a190c2e088840708060afc1db86710c820c0452442bf85ea299a0e5c0711486007c27883c514be2e141958a6c819313ac064837481ab0bd422182bc80e3101c201807114b200d4533844305ea0af43208671076e045c5074071941e072c52e82fd06f60bec533401f81aa007c38a82bf14da01c4192831714c619d452f42bf865203520e5c4070806045c178864d008b1024203804481ab0354223802b057e0c2c22380d500560e7438a81cb16f10afe038844d057e190433c8405080615841f0444780e21c5459c830b165a19d4591801f063a296206ac30b003e1c5403880d514b22ce45968675063a2c8a06ac44706161c5406a8b79159600dc0e5c23f063a2d5206ac715147601c40e580d5006e2b42223c01f141d072e22681ca873b01c4226801f0e2a29b453181cb83962e22032c06d00d6019211fc23f17090c2e00f8715065a0c645368a5914be2e14323863b150a29220dcc4d90ca9007e00f8071061606e418c84470ab603545ac437b8812100c4df8353136506e60188447057e190433c8b890c8a18440dc8aca803f01c4185853f073a0c9418b8b55171219ec35a86790d4215745ac8abf03ca007c1bd439d8a7e2c8c185871500e210242998b2d0aba2e2433c86a11cb62c042cb8223073a0c344eb45978aa60c3450145338a6614fe038830b08122acc32c8679171214fc5968409080a165c1f585d186a627422cbc409080a100c4e989e906aa0fc44f889f5092a244a29fc32508122acc32c8679171217445ca8b6515961024559865d0c2217ac01781e50b2e38c454d813908a914ce18c8b2286e3018c2048405148a1a3a185c7150a7e2ce418b8b5d14761c5429f8b390e3e0c2c17d8b808617018c38a80710812101420384030e5a10f45c08533076a19b433886470d2e0dc4185472d8e2a101c2018c03154a045c1db866d0c8e2dda29fc71500e200c429f8b808e4f0bf4599472183ca14d238fc40908060d6c1a889d28e37192c32b831b16ee2c8a032cb0100ca2c8a38ac715064e0cbc038871b089a156c53380d5880e100c29982f5076a19bc06a471b880e100c52c8b770cb219c438d83b516661c7617d8a248e3714cc5994715864e0c6c197807114be2c8c0188b590a7f101c201853e8d1f10142018b708ca710142018a29132628c22adcb770ca6156a29fc2f50d1e14fa038ca3f00e22e341978327063629c459f8b6116ee191c31d836b170d01c60388ada81c700c422482bc80e31c545388071167e038c51f807105ee2cfa38ac71b0c0e191c5c287148e372e1c51f81e30a6901c6038832914e101c6192831716fa01c45b0471788122acc5dd865c8e2b0c745b046f38ca62e121cfc15719d2360c1cf462f9ac637940ce85c10c5e288a2fcc5f9195d1bc6006801509a91bb6346891d08310ba637682f505d11bb637682f105de2f3a376c79b19851b961fd850c8b5716ac372824912611b96496827911951b4e19482fe8b5716ac1ae86d28b5716ac37282008b57091c37685ab12811bb61ad86d38dda1b4c4a28939075a2502369c6e50f9e1bc449d80950da607f44a184ad0a361af446589471bc621c2369c6f112720d8437286d28de3251449c83ad06a62502372c1f70dca1bc41af89388de301341d788188ddb20644a283b312711b961b189408dbf125457746dd87a62fc2233cdc508ce0a4a36dc01904020d041b446d785f631622c8cba50b222e72369c931128624ec24c87ce85c730d401a8c8285270a4c171410b8526042a35dc2930ee102d614980b483a70a4c0e944c38526130a1bfc29306fd04a61498128874f0a4c1d344fd852613f2087c293021d1ade1498866866f0a4c19b46a98526217a2c4c2930b1104261498108863f0a4c18f431185260c421e3c293078d052e149814a8d330a4c3f3434d85260d3228ac2930a2914ae149852a8d270a4c37642f385260bca341c2930e9d19ae14987588a53) (ReplayFast.packedGroup 6 0x8c00f806700da01a431b84370c323734038833300ca2ca415f8b1280e31024202840708060f3c4ec835313f90166022801f00b201560dc80230072387c02a8b2916260afc0734059808a008c01c801f0812100c0a686bb069606b44e940458006008c016c329163d001e0118007005a00e4022807100b2008c01c801901a2081401040598046007c2788d810072000c204806700da01ac02c83a107262af458a8b050aaa2d0a038c19d03322832022c02301a201c4022814919c501c6011801901a200e40518a02808b008c00f84f11b020114038816b00d20232038c023003e13c46c080030806025c086839304422af458281d5122501160688039009a283400c81450292020c04e810d012d00b6016835b005a0d44501402d942a0bdc20489b300062a44011834715260cbc55286f30ed5001e0038aa1000e285454b801f080a101c1b5863b19fa199c1b780c9017e2a1c4d5822f0059001e07b811f05ee04440388007004610142038b6b060218ec3338044823f001c51b40f780e203dc17b803700460c741978a29047e28ea07bc071080e100c40d830080e32b44003c2f5004610142038403000e28b450c83010c761904333867106de0edc05f8111059d001e17a8443080e100c01582bd0c7619043338671076e04440038023080a101c562804586de02fc1674007888600ac15e863d0b9e1914308863b0cce008c03b857f080a056c0ae857d080e14d4022836f06da001c20f8e4d08de078c362404583c603da001c045058e0ba403881250046047c18e8002824b011459982ef054e192c32b80e68007172c31d81250c96195c20484050006106c181412596ba112415b411f865e008a07bc023065e2dba073c023065e0c7459c8b85164501161948022805b185453e402382a20c640228023154200b40bd82f506f5008e08f8045004610241a980e701ee04f445040e7823e04940a88023044604f401680230a06190433c840508060f8c0738b0682f70d6c08f4125824a0c6c0a84125804600b4018840508062de45c08125194e03520a8c02302a205ec5bb86590cf206ea0bdc151008a00b4011840508062d54549813f07c619e4320817b16b106ee01680230ab6110c0228b750d1e2a820a8c11f07d6047c20484050ba1047e201840502a2047c45b8023081227741ab87e900f624820a8c11f080622ac0a8832b0632008c09e8045004600b40188a93047e2a920a8c1bb03fe047c011840908060d5445281510fbd06ee08f802d056a007c0dd8a030af60c3419c801908a60bcc11883cd02da13c4210834f0396246c1c88b210d26170c2e941cb88a615a4251846304a106ee08f8865008a008c09e8143153504960228023154a04fc5bc411f808a047c1958156823f1014201811f07e627a208fca0306a200b415a840508060ce41a3830d05d2272a022c125005a0ad41858339003e072c16d827309e236041828019008a06ec201824504d6328c08f88bb110a09d4432426b89c61862122c2db04e6049401682b5003e13c46c08305003201140dd826b1946186412280f084d70b6c1398125005a0ad4185833907920c141a5801f09e236041c9809706920f1c0e58019008a06ec20182a304d50c2e00f827303762302022c4f107e604b419c845319d20112182c403039610244e941bb803e09cc2788d8105b6049401682b50a9a06ec1f8816b0672114c2b484a300321984128858916bd09ce09281cb05b60c1413983cd079e16340b5839a84e70b6c0928c070396100c1f988ab023f0b6c1f983f10396100c13989950516047a139c1cb05b60fcc20183f104e6047a182c4070806278216dc1cb0aa50afe32d80c88397007c2048405080e072c0ce8353057e38644ec877f0ec2143215fc35b003e072c0ce82bf09e2360416d83ed0a190afe09281cb06a60fac1e682bf0b1a358a16dc51f0c5d072e204840506a6072c1f589d08397007c3b681ca857f102420389ce824b049418c801f0eda0afc6c280f0857f007c18c81250eda3822102c6bf0d7a39220d6c76d035a143451181cb9c1203c20d6c3fb1b0e03c2092c409080604944e9415180f62432092c01f024a0c3470c4125868e0c64092840508060e5c1cc858d02d60f444f44125880a101c20183ff061a27f2081c619048203c202cc10319fd00b6011802d00b20c5c1938125003e0b9c2d4815115262a9438b8a7682a30c9432981ad02a22b2c1b88abe835b2de41b88b5c82a3101420187170e422d54307813f0cf60f8a092cb5917021c5c568405996661c74016c05906a2054401181ad005a01640928409080a100c4ee83f302ad05461ad8058824b2a341ad840908060d4409e88a480b31024203840300b2271c1a989b481ef0fbc096819902a101660d6802d151a008c02c80f7165a04fc0e540f78812101407b835307d626da07bc403137d016620e802d003e1024202840300b203dc4e589b90ede133c096834705b60f6419c40f7835a102420280f680b306b4204840500b203de0cc8151025a03da02cc02d163e06b42658023003e10242028403139626e43b784cf025a01142298b3916662ae4182859c808b0494189402d835a007c2048405080e100c22b8045005a0f5c18b820500b2272c4dc89c70ede133c09683130842054416d874a80b30f5c265801f05fa01641a883fe80b3)) (q (ReplayFast.packedGroup 6 0x20c01d840080cb1b4c1b2405b88be074a025c0190de10116047850c800f03a407586bd009a0444126811b048e001c574814b01da011402d8a1d0662012c0db80310e520b640dd822d0402048c26484bc80b703a4022804d01d6046c003814b01da2ba4123824d0d7a0804103835d0e51011607480eb0236001c0a580ed0326130c1ef820a800f042c04681550216091c08d80e901d6064c026801901da01940528205000e089400a812d008a016c3a380c70db501160c980e901d603b411286bd009a01140f980a9090e026419c404581d203ac0228d3b0672109c19e41558216091c08d80e901d60134046825101da016c251806d10e601141b4410b86ba093407480eb0d7a064c00c826302aa021418e810b008d098e26f835d028a093435e819303f20e9c313420b8236090407480eb032601141058433025603fc12f42518236093407480eb0aee15240468dd5008a186a122c32505fd029600c80a507b508fe0398c22846b37ec4194223844608c43de827f0f6508c613d827910c9088e3e887bf050a1ed207ec5b701f907ae0f58dd4844300ac2c541078866041a072c52106f100de01b80e4842f115c41241cb83fe072a10ac66b04a1074e021854682c305840e941078852041a02ac51700a9084e6fa808f0dfd03de07b81e1081d03f628480fc82e70a240b942058236047404b4031806214c45d7802517ed02262db808883d703c401d85f281bf003c00a852f01bd07566698046839712ec25c877c837f06641fc815283770f9c0ea81e1181506e600c849f00d605140a4862d004217fc0f68168835b06b43c08c94835b078c13b41958ade31620bdc2fb096905060a0836a80b3016431181c48253129c25180190aca15a41a8831b06a615e4094842104a214a428e808d107904a625384a30032141c2788129008d049e2b2812682e325ac367897c82df10e40c1888e806b00dc4354033806a00cc31440d781ae20220aec211109a08520adc227045204ba0a8c2f30ad20e040e541338fde2122009c013049d04c617a8a8e824f15a406d4031806200ac01b8b928107371404182ac821b159c2b580da80e31b740f38c6480d323544b3849512c9007e034801f03fa0d74038832905d22caa034c07106520d841ae824d17e601a2033c067000e14ba038c35d0b7e0934093810d003e07e426d863f0bfa144426f832906aa0d744218361084a0b843c98e49106a04e4038412786ba0d543824125824a0bdc17a8be0824b333c17d8bd0823f05bc16b41138d662492086c38109e212e434a41098daa307c1788b9a81f31c0c12740f7973a078c5c940e797d638845f340238f92008c3e340e58052220a06ac6cb1bf61032066c4fd0eb902fe0fd80bb017d0326387870a817f02fc2798113009a02fc0fb80c9049e08d46ea80bd0911032605f8207009a0d8c35540bf89e614dc2db8243042a1bac00d831e813b365c19c408f87f600ec04786c109e6084c27c84f3011e085c093838f03261402047c08f084e13cc6e4854f0256032404e80be8193065c0fa823b021102fe01d83fb12460fec35582790de9028e26d80da813b064c6c886370eb9023e01d8df280db020c2b6832f02ae33a4036801908a615942b4856d09e236042c48b5f052501b6041856d065e01b401d8ce907f60e6c023406d8ada0cbc6738157011e15942b4808301b611f4229835f014601b4279809c814708040cb81691bf2012a04ec5650ad2020c06d845308fa04cc2b6832f19ce33a4047803b153e07d4127408f8aca15a404180db08fa02342628327009a0fec02584a4811b01340b8408389da114c287803b8a1200ec2b2801901061284218847c810700ec00c85650b6e020c044c62101b5020e01d85650ada141c28485b700da14f42ca80190b1211fc1fd804d032a02242728e0f019a04b41af803d073e01a2036c1e901ca0d0201dc5b700760ff46e1406985d20dca01dc24900d201b401d8683082100ee00f80bb007501c633e85250b5a077201dc5370032141c28485b704021b6c1a0803b0d9901b6034801f00ee092412685b71a8600641fd8e491c320b3c0a2803902922144065842b0c0a023c0608af70d5a1b8c0f586350be202bc13c83a480d3092412685370b6e0064283850907fa15242ba815719ce119c297813103e606e42a8843a80cb046c1ed4003800603e202cc0030c010156001868a808b064c261840a8077159c06d402d8086117c14a402387621e9a00fc4df0b7e00642838509064614dc31f87550a9a093400f80390a5e3864724873906ba0d5416f8466803f142400c8507064616fc29b81bf049a0c84383836100320c8c26f845b04861bac28e803b0a5a0d7441a85250cfa0e1c17b8711071a17e44a540078236047423d4003805a001c00180350046101c201804505ee045c1db86710c820af4224801e808b28dc016c007005a045c0018a19044e2a02016c007000600d4203840305ea206c06a401f865e2e02001c003004600b400f8a25003e2ccc00f8ab9000e0bec022801f000e045c30785e106ce2b92022c2270829007e0118055003d001e0018023003e001c0228a8d1522015622b803b85fa00ea022c00700b2008c0a48045003e047402a4059800e0114011805900320194034814500820efa034c00700b2013400c80230072019413182ec80cb) (q (ReplayFast.packedGroup 6 0x38614388be80fb25e4145887a806f01cc03e4017802e18e201ac18d01c100ce01a80370065076e10d8c4283ab00ec6ea4023951e340c2e240018002008a07ac00101e9046e000811a814b000411140198032029204cc0010131074e00c821482df00040b741cb80021df2024c001009106ee00c84d2837300041b440c180020302053c001014d06de00086ae8357006410741a180321a62008c0010021065600c830e8313000434241838002060a0bcc019051d05de00c843482eb0004100417180020d920b4c0010f59058e00087d282c300043e2415980021f2a0aac0010f7d054e00087cc82a300043e0414d80021f920a5c0010fb1052600087e2826b00043da40f980021eea070c0010f71033600087aa817f00043ed40bd80021f7205dc6cb020a15d205cc117172502de04b8088816b0cb41ae801f09be07e41b083290dde17f42a781fd012e137c03580b50a4a19f417c8711032a32541138a12816b070c3398cd3043102b600381d4812f025c14d84df16560ea4056821304f205e2056c8d50536137c59583a904ca084c47140a98e76266204bc1fd132d02366fa808f0aed01fe0f181e1183501f626b84910e1204d2002c4490c8a197435280e305ce0012034c3b30601016601e808c809b0a4402c402785f62d3a007c44f015100160008ab30ef63492000c00503f60d8c026835f000202e401d80bf01f100060268363007e07ec002800f06be000422e83d7020a08c42bb85490c7e1a6a000c35706be00140fd803f00020d8c0268069016a093c05f82ab004d01a61af800503f600041b185b70172141c29b803b017e01a411c800503f602dc05e81f7012e05840e6821880d300ec29b85b702d6058c4df82e9020a1272013c2dd05d220fc4e383ab1399003e0fd8363134601343fa83af03f60d7c4cb4005801e07ec1b1804d06be2cac0028279050e20e41d789ac801f02ec1af81ff004e01a4007800105d6079408f40538d9604ac2064027801e07ec1b1804d031207fc1af8357164a009c0b88954804f01343ba400f86c601341af826c80130bdc08b8ae30cde0ee2000c36306be0ca40008009001e02e4172804d106a26843418dd680130d7c6d480b8800b0d8c33b4001800214b4172400181720d7c19385a9065201340008bed184e2e7408b82fb10750006194835f0b520c9c5c88325062e02b40008be1176e16445d28bdb00fe018c5e0807d016e02f42f480cd0c1e39045e4400186520d7c2d4832717220c9418b80010dae316461b80050c12176461f400583c214d2000c001000a00240318cd719b204fc0134001809a02b408b80010bbe179c03e813f01c220ea000c0530002010c17d8ca080eb01d469f412788be0bec0e9412383de0c42087c10f025e08a45cf410f844e08ac5dc410b886613bc27985d4820f142c38c84ef04bd040642c88f8806700cc61840f38492268c489827912e503be1d7895c81d70cac0804089922a0224456828512e9022604480eb13820ebc4f884dd076627da075c0eb0113022442740eb81d60d6c4f840eb882604441d889f701d61ab2044c089048e2692044c0ef07f602244f840eb8492269407580ef93f209f44ba40eb80760aca044c007049a334c4fb83a313c500fe26f803e810f13fc0974075800e33fa036c4bf000e115201fc123007d01ae009806b070500fe077803f0492091c2a2403f807e03bc036836505a21e2a036c0ef007e0d9418d812900da15e42a8406d81de00fc1b281290f1603bc01f8365069201b40948327065e01d40438089000e0ea414c82eb023e08a40f080c6811301d40ba807501de00fc1b281290692021c12784a7020e166c260883c810f128c00c80830112153c0504075807e03bc1b2806d02520d2c1a484a3094e0cbc195801902ae01d40d08087049e043c41e40758032093412086f9008e175c35c869880db0064075837e807f02e40d5837f00da0d7c077804d065e0064251831b064e049c08580f315d603c4174803f00ea0dca093c37f017e0d7c0fd80ef009a03e2036c06d06ae2c6405c81f708a60bcc1ee84a90c7e164a036c06d017103be1b183530292128c28d83fb0b7603bc229801902b2049c12b866b03de359410c414986fe03be19386e701de0fdc2dd83fb020a15ca0a2c49912d104de22f859e81df03bc35e86ca81df03bc12784dd0d9503be09b8d0f05561b0406c83eb01dd04de12082430bc61c92094c2470492146c2a24123864e178a08dc29f0341042e179863e820b08642a786ca81fb07d449540f582ee1c8c37b40f38aca03f2041c019010503b60038cd281d704a41a4815081d3120410881cb0d51031e4bb88d9075a2352055c007198902a62258aac814b0b0c07282cc81331f8c1f487b6811b033c6fc800701e9022e0fa85aa810b001c0c98152810700ec2db83fd0a7618846c5406b809a047408d82ec80cf0064042808b09a9019635e89a28083001c2174039800e10b2010c1db03ce04da009c0bb029a004c0cf824903ea019c0a4800700720ca4079800702d2151442b80aa802705340a480390042383420b85850025008605d8039003205340a28149000e0234100806b0152019404280410c5a00844ef80cb020a093c041840c811b001c01c801f049e387c27c4013800e004a035c039063a01ac0dc81ed0f1a01041a780648107) (ReplayFast.packedGroup 6 0x21ec13f8026807300841fe8038804f091c4a9402192f2058c2ac807d0306008414089528043009c1a88973031e09244bb81f50762208440980210b49009e03e802707ae0cb4140827512a6065c04880071b262532048c9731b2a063c2d88db912e603f41d781f51025009e04a849500fa00fc0138157000e025c04881e1192102460488972812f25cc01f8c250123051c4b04027812a009c19d807d12e600fc03b8329063a02444b083af015a20aa048c4950b62063c36f83f519ae1d940598ccb09560244183836a812b01f44b9812d07e6021404a406d879e01b419c409581de208a046c6190d8e131a02bcac30086015a044c3f7007e16ec1fd8b4503ea02ea039c14118c901be18e806f007e0224039820b03ee0fec01f85fa81130c642a4407380e605b4037806280e7065c0ff83190402152c18e8351161501be1fe808d1a750016002808880cf00140e94065800a2452031c0050371014e00286b6809300141094037800a22f2017c00510b500ae0028174804f00140b8401f800a224200ec005135d000e04981870005005e118886511f209bc14488e9105e249a007c2fb08be010c2428470801b086c1a2400586ba003400b800509be025c13082e9065200aa006c017000a137c1ae8097001a0bec33e400d86aa0d7404b800d004e003c00b81f909c200143808049006e007c2fe80a30a4e0e540c4822503f60664017801d050227d201bc35d012e005c00284df002b0bec07b400d816a005c26f803705fa025c2b882fd06aa07e427087010a9e149c0068015058a073a01bc0b500a6005a017c095012624fc49e83b1102d00ae08482fb05de07945eb402786c2052400780271c0e1a1a013c027001e06442da82cb08260d7404b83ad005602d400f80a701f100ae007835d012e001417d8017004e06442da82cb07ae104c0fc84df07aa00dc04c4027804e0d740fd8168804f13241d78026801f07f41ae8361012e00ac05f800f09be005c1ae809700de07e40fe802b02a601cc33f809b06c202fc00282ef005e07040fd81351b5a15c405a80bc805701bc00b835d012e0d840fc81fd09be02540158933015e0444032807300c600d42f68066815f03041078cf30bda352c32f88a3140a070416381d906520f52015c06f06ba025c0fc81fd000a02bc01583af102902be00b835d012e07e40fe80af03f621bc1458937075a07dc49a40af80de0d7404b802b000901ce6a5865f114628140e082c703b20ca40eb406f86aa07f44ce4063906e0194447402f8966281431281c4802f132400b802786ba02da00bc161004e0d540fc8005002e232404a801d06c2233200bc00505f60d540db8027031a07e405885ef0c6635dc0af8361004e0b9c0fe80c7002e2492013c35503f207f400288ef118e05541b088f5031e0bec01380b08057063c01382fb0d85009e2f6865f05de2812012c07f17ed00762da8026802f020c0fd81c2801f0ebc0664005800a0ca426f81ad003a137c2648017004a00ac3448cdd06ba018c002802f001e16a462c813f044e06ca017c01d09be132400b802500561a2466e814300dd00ae00b8025005600bc00e800509be13240398cd519b20d7424d859d0352336c307847308ee16a42f48cad03f2314c0e7813f0a4501ce18b80048057137c05781e50f523362012c025184607e40ae8073015d009600b8b9b09be309c2648475035a1dda00bcbfd176a009400e800509be132464a8c8f062e322c154806308ea00ac00b8377192e157424b869d0c8e16bc72c83bb191a138426d8c63071606942c085c88057010c631401786ba005a00ec325000b13241ae80b709be05fc00e816714d60014035801d02ce0b8c2648da30f6211cc3018c72803b059c00281e3176a00ac0fc84c90e220a7423981df0ac600720efc32d191d059e26f8ccf1906078c0028c8309be210c0b386a50c221a8c0358c4c82cf137c66788430992398c6928ca50f52331a002c4df0992059c0028ccf1832331c23a81a91905001626484df02ce0d7405b836103be014c08f8a750c2205fc00282f717b1014e0ef84c909be0d7405b8053023d077e264835d05d602da0b3c35d03f201cc0578167042a137c42184c9016e047c26480b709be049453a860b0d3e348c0ef421589be13246678ca50f2a320a0efc2f7177d059e0fc815d89be13246138b9b17fa1ddc23b8475047e302a063c86504f6031c0e180db83ee1b2a063c24d018d02be26f81de80cf01ec057401b800e064c0334017802e00ec1068dd50b72136c1c084830035014e0f28124803702d426480b705d6047c0fe81e102ce041410c80db03f2175411b848b039a006c4a7401789c2136c1c081f903fa132405b850d0be61344288801f048618fc241843d0062047c17482eb081a07843658053036a04e430785e9002e148c1ef401784b609740ae8505002d05ee5fe8c0117ca2e4c0bd8bf083ef0cd401dc215049200ec0fb8231111507de10a827b050a07da10ac249007621ec4a9827f11ad084e11886b0841f1b8405f40eb81d620ba0eac1d50be5082e0038388840300fc6ae408d807e023207ac11101e907fe01f85bd1a8503a6074834c815b093417386bd015907ee1aa8039000e025c19280ab19a61334174418380720cb402040a389c2028a0b7cd65039900d60c18439006a05ba0fbc24911e1)))) (q (q (ReplayFast.packedGroup 6 0x6d430785e90c0e33f42d580150612099c3ab833f0c2a086c607800300be04ec040408d807e008400a80bb0612023402a8a4d012d02360108015044e023202bc247049200fc010801500b2015c3a240598a2a143407883fd0a91015e1238249007e008402c8057066601540cf8a4d0d56025e11381dc80af0bec2d58021002a015c04b80ac80b71e7c142818a80af117c0218445017a00a40108015034606d445984f70ec6181c67e86670c2a045c1d5821b01ce000c5648c448033008400c805b00ae01ac01d40578042005402b806b0719015e01f884305f601ac0148021002a02ec02b805880b7006401f8021002a016c07b821b178604c45e3405b807e008400a805b0117086c6088cb30b3232f202dc531007e210c17d805b004a015c1e9405b85f6016c670802100d3005410d8c9c80af00ac0f4802d011601a402b40198652003401f8099014a03dc00c40a5801a02642d482e7007a02f401f80210052006401581ad0362081c1e9808b03d207bc29680570a2a371c088876d09ce0df200cc5a9014a37e40f5852f01960d6c00c8af6814b00f42d4824d000e14346e3817d011203943954099804200543a2803b05f6016402d802b03d201c404bc117011b086c04c4059802a089c30f403b802a089c10d8ba0801b008400a82290019005601d8021002a01640ad403b89e600ec00a405188ae025a01dc60d0076371a00fc2fd0489005600f81e903ea00fc028808d002a0b9c05284f30c3226ac2f280ab049e14e429b8123018502ae08880ab002201c40d640c38a4a032405780fb0cf90296010803f014a01ac0ad40a5804a06b407b85f707a502360288021003e07d4046824d014a13cc30c80ff033a1ca41738a8f044e0382052c08d00a2008401f801f03ea056c6f48513000e10cc27d8df1040a09540f980c30d9502360288021003e07d412781f7014a186404685c1018e0b9c547822901d5031e01f8b2b019a044a052c01f03ea014412781f70042056c2798aab01a614e429b81230bba163c0f981650e261b2a04dc1ed09f9023e1ad86aa80a3007c0fa8243048203bc00a82e7018e014401f822f003e07d4121824101de03e403b801505ce031c17f82c701820014286808f014a026c3648351114103e601281ad01ee05041e940c7804206bc01f884302b601ac06381ad01ee00b41e940ef804203bc1738a8f045203ac35580890dca1bf2077c0210386022459582290dfa1b9414c40cd8532157c09240979be607dc45a401f807e210c01085ab0406068c00f80970452033435c861900d614c42e681b5151e181c60e8cc919a22f4c64f8cfd0eae1854133833f00862b2400140eb99a22f4c0938c9e812f007c010803f0b56080c066802b053e0924123822702b626ac0698aab0eba01540a781cb10ae03ac547890511be21940a8880317d204ec001401f804208a41138097053213cc0778619003e090c02280f081df29ac62682fb174503ae0f081e317d9037643280dd0159038661e8c4d00b62e8a066c23b0055031e2e680f709d2009205fc0b3115102f610b803b0d4d01ce03980b3038502ee11381da816f11dc1b585430c7609c40d340b580aa36ea057c67d022e0772056c247041101f6003807a80e714b403e8834803b093400e4047990a01cc64a4037863e1e8200fc2410a25007612380af008e022435e850d00421cfc053846d006e007c144801c808f091c0238325007e15dc05686ca81670054015404785ce115c10b8dd50342011a058c3c1020d02be0578089000e091c36540af85ce091c054c02b002a1ca2053c15b0e81028e0108091812209e43d182850dd1026e142802080ff0a04423401580fe005404bc03f012e049200ac07f0652005204cc03f189230bc0f28be6812f078c08f407f83ea025c592807d0a5a02240544071807e03dc5c8805707a601c2012c03f004901f603e803f0132026c07b82f7004b01fc01281e71909026e04c807d007e01ac08f802103c6089c36c40998652005403e409784f2008204ac005134e053437689d4812308c41428892802b00fc00a81ac80fb270c03e808304922caa045c02b03d2117c0de407d9386092406d405580aa004c03dc12b032e1c4a02ac1f51456091c010824900f6015403e8285050e1fea03ec2850c9e038202ac07b10ca0154144886c80f703ac0fa810b047607346ea829c80ab01dc3fe8055101a01ec43287fd00aa203404488110512008203dc12b002606fa02ac16901260194257818f078611e401f85ed0bde0f5c28c8d4b0d0220440e285a7038237bc40540518112143201cc247041204e412380f104920224286802100a20374097835b09fd0086002802106b600e44a9824912ee058c4ae805500f61fd202ac0210072254c124897700fa168c0b186bd03ea21ec46b85ab0302015203dc2590115015624a807b1b6500e6010835b00aa25dc01084dd0072024404a8163000a0a0c24c8878812b008404489670502235202ac29b0042022404a80550d7a1cca02ac163007202544ad8005095a1cd439b80910b660634146881f0d1a1b442a086ed14fe18c4235846909260eac7148649055e01542114095807200140a28162812300e40b18005004202244e2849912d901f6010808912f100e61a980218042235a013c2d30df500860028027004207dc37a40278072) (q (ReplayFast.packedGroup 5 0x4010835b0082017c04182c105860d440088d3f002a13442f985390a22019c277838103de035200ace4902ee1d2412f8832802309140ab8000801b01bc031858f0469002e001884317222e7c6158c37186a2f94618802d01c5000600182e7004200440fa8249048e02b4005806b00aa293451580af10ca0374000831d06520a245cf8c371862013c011400b802207d4056824704760924150829f0042003400582ff01d2005c00a8025105d005e263801f0a2500561ad8015004d002e12382490bb60144087800b002a005a006c01103ea02b4123824905420b9c010801900560224078800301ea16ac02c821d001a0054032886501ba0004257878702762e7c0498079016e0454026402b804200441248247015a03c4001801510ca03740138289173e00e40ac401580060054006402782e6219200cc0f10bae0d440294011802201ac365808900320f5c010823108821dca00cc01100321b2c08185768033004407880190022093436585771baa009c0508ca30b0d009e25b82188033004401e807500220084078811d0dfa0cdc0b6802680230084365808903ee0044118892280231b2c00c82410056004419689ab0aed00ae6b386cb004f35fc10c40258eba015c4d540198d9602240fb80190236093c0158025013617ea012c2ab0146198a00cc6cb011200d40fb802500320bfc16380210482359c0158231020a012410c87a302de35fc0f781c7039213cc35c804707ae15ac6ac852b0cfe009c02ec65f029610644ce4047813e0272012c00300320b9c010805d021e1b2c04481f7052e01a4127822f004a011a034c003021e175c08882410d72358c3158783027a0ae4618401f8866171a00cc021003202f400f80db04621b2c12780891a1e1e8c04881008033007c1738021014e043c01582310d9607a4164801900e2200202fc133049d0176001817a80b3000c119401f849a359c00f8457016208646f98d7e80a7115c029401f803e160a02bc8570395010e04481c28077081c047402980060b9c01581e9022e30dc615843f08be2b0c30b8cfd0c861a4423883ab0576118461882fd186500960f386aa8033000c1198117001630ac309812e801b000c006401581ee079c134400d81722f92005c0030466045c2fa40038042005401f800d003207d41508249048e000c01d821b00d601645e18bc700be04c2001c03f0042005402b8003071a01ac0454003807e210c01485ab002a068c17d808d00d6000c01283d3040e0a9402181c100be08841588e4d060212bc08c8115012619140268121018a20b402e800a80bf00540f081e31825000e421802100062a3c03440038052) (ReplayFast.packedGroup 4 0x10414f80df00120924022800b03aa01042868df503a217ea005c2490dc9002600280010082008414f80df0542002400580cf030a08ec01b400b8002001414f804101be07d4124848d007500262478e050bae08ec10840058002002403b801300160d6c060832905fe0d4418e832d058e00342968083001e05a400286c9100a01fc418400f80060b9c019805900522ea409b8bae801b093c2ab884509f1002e000801b0013004401080010082002472480150106002c268866905fe0d44232835b01820b1c006870d19d20f5c00280f31ab2117402e867e801b14e401085f300020e4c27880d11c3205e406b84b100da0f2c01781ef03e20032005c01505fe0d440208e4908ca14bc041835b01820b1c22c853b0b42005c16a819500160364282800501e610cc18a833907ae11740a583431339002e020801501060bfc1a88e4908ca14ec67288328013000c1738011001600c400080150a5a210c00c8385001e00245da81371751003e0018baf1906003c63040198002004400a808300820d6c371825305022bda00bc6e304fa094a00ac041049e00547248017041a01141558668802f3924297824f06b6116427c81bb05aa0aac0ca80d8802b0054272850c802b0104127835106b60bfc1638459012a155c27c837d01b20b540ca401185fa))) (q (ReplayFast.packedGroup 3 0x2714004800700420a1c3984009848e0012003c0050002092412380f101121d6c00440058002001c039800509ba001c00080be800f093400280010d7a064c0038060800b036c00280010166010c0108001000a0ea4006800f8006047c2d485db043e0bec1de400d8752000c08f800b08ae02c40b581aa8017043c17d80a68013143404340058006001400e811e800b093400080a901121cca000c001000a0a7c0048013001a002c007801103ea092403d8a4d015a02bc355401181da08f41258d670096021430e866509ea0432007c2fd0da50036000800900260014150829f0042175c0fa823b00f603a2004c0050002) (q (ReplayFast.packedGroup 2 0x47a004c007000a00040108009011207dc1238003023e016c0e14009800a092428680210002001c0028247001e002a003c001000a04a40028249004200040028007138a0a1c004800d07f21cc2006c0210002001400389c5050e02d40cd400980fa066a003c0070002002400681f70a89003600282490002) (ReplayFast.packedGroup 0 0x7e00141248009000e00141508001048e15140018e09064a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19875 : (runProg 6 (evenMask 217) (s19875,get4 s19875 0) p19875).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h42 h44 h84 h86 h88 h90 h92 h102 h104 h106
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s19875 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4941 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5858,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2401,(R Z6916 u82 82),Z2401,Z2401⟩,Z3464⟩,⟨⟨(R Z272 u38 38),Z5127,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u30 Z1515 30),Z6110,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u113 Z2731 113),(R Z7253 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3761⟩,⟨⟨(R u79 Z543 79),(R Z5376 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1885,Z6311,Z1885,Z1885⟩,(R Z2986 u42 42),Z4186⟩,⟨⟨(R u15 Z760 15),Z5628,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2134 u106 106),(R Z6703 u116 116),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u63 Z3247 63),(R (R Z4652 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4971 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1296,(R Z5980 u68 68),Z1296,Z1296⟩,⟨(R u49 Z2518 49),Z7007,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3539⟩,⟨⟨(R u79 Z340 79),(R (R Z5165 u42 42) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u92 (R u88 Z1650 88) 92),(R Z6159 u116 116),(R u92 (R u88 Z1650 88) 92),(R u92 (R u88 Z1650 88) 92)⟩,⟨Z2781,(R (R Z7395 u83 83) u116 116),Z2781,Z2781⟩,Z3814⟩,⟨⟨Z618,(R Z5408 u86 86),Z618,Z618⟩,⟨(R u102 Z1959 102),Z6538,(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u127 Z3056 127),(R Z4302 u86 86)⟩,⟨⟨Z810,(R (R Z5733 u42 42) u106 106),Z810,Z810⟩,⟨(R u44 Z2247 44),(R Z6735 u68 68),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3264,Z4730⟩⟩,⟨⟨⟨Z88,Z5019,Z88,Z88⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z6028 u68 68),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u49 Z2543 49),Z7080,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3637⟩,⟨⟨(R u1 Z414 1),(R (R Z5313 u86 86) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u102 Z1750 102),(R Z6204 u82 82),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u127 Z2849 127),Z7632,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3880⟩,⟨⟨(R u30 Z690 30),(R (R Z5490 u42 42) u106 106),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R Z2001 u40 40),Z6568,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u63 Z3126 63),(R (R Z4444 u42 42) u106 106)⟩,⟨⟨Z1023,(R (R Z5771 u42 42) u106 106),Z1023,Z1023⟩,⟨Z2313,(R Z6791 u68 68),Z2313,Z2313⟩,(R u127 Z3296 127),(R Z4789 u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5077 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1497 u94 94),Z6079,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2610 49),(R (R Z7178 u82 82) u83 83),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3684⟩,⟨⟨(R Z481 u42 42),(R Z5352 u86 86),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1814,(R Z6244 u83 83),Z1814,Z1814⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7852 u116 116),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z4084⟩,⟨⟨(R u79 Z742 79),(R Z5546 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6627,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,(R u30 Z3196 30),Z4540⟩,⟨⟨(R u30 Z1093 30),(R (R Z5839 u42 42) u106 106),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z6881 u68 68) u116 116),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3357,(R (R Z4884 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4946 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1241,Z5918,Z1241,Z1241⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6937,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3489⟩,⟨⟨(R u102 Z288 102),Z5138,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u30 Z1519 30),Z6120,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u113 Z2739 113),(R Z7263 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3765⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5390 u42 42) u86 86) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1896 u38 38),Z6336,(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z3002,(R Z4263 u86 86)⟩,⟨⟨(R u15 Z764 15),Z5662,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u44 Z2192 44),(R Z6708 u116 116),(R u44 Z2192 44),(R u44 Z2192 44)⟩,(R u127 Z3251 127),(R (R Z4664 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4975 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u30 Z1306 30),(R Z5999 u68 68),(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨(R u113 Z2527 113),Z7036,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3553⟩,⟨⟨(R u79 Z346 79),(R (R Z5173 u42 42) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6168,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2801 u86 86),(R Z7458 u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3826⟩,⟨⟨(R u79 Z646 79),(R Z5420 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6547,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,(R u127 Z3063 127),(R (R Z4342 u42 42) u106 106)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5737 u42 42) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u44 Z2251 44),(R (R (R Z6748 u68 68) u82 82) u83 83),(R u44 Z2251 44),(R u44 Z2251 44)⟩,(R u63 Z3268 63),(R Z4737 u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5036 u42 42) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z6035 u82 82),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u49 Z2547 49),Z7105,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3644⟩,⟨⟨(R u1 Z426 1),(R Z5319 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1770,(R Z6218 u82 82),Z1770,Z1770⟩,⟨Z2859,Z7758,Z2859,Z2859⟩,Z3886⟩,⟨⟨Z708,(R Z5521 u90 90),Z708,Z708⟩,⟨(R u104 Z2009 104),Z6587,(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u127 Z3151 127),Z4482⟩,⟨⟨Z1064,Z5777,Z1064,Z1064⟩,⟨Z2328,(R Z6816 u68 68),Z2328,Z2328⟩,Z3317,(R Z4797 u86 86)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5084 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u30 Z1503 30),(R Z6092 u116 116),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2652,(R Z7192 u82 82),Z2652,Z2652⟩,Z3701⟩,⟨⟨Z486,(R Z5361 u86 86),Z486,Z486⟩,⟨(R u44 Z1820 44),(R Z6258 u83 83),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u49 Z2929 49),Z4108⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5559 u42 42) u90 90) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2096,(R Z6662 u116 116),Z2096,Z2096⟩,Z3214,Z4550⟩,⟨⟨Z1129,(R (R Z5843 u42 42) u106 106),Z1129,Z1129⟩,⟨(R (R Z2374 u38 38) u42 42),Z6891,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,Z3378,Z4894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4951 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1282 u90 90),(R Z5956 u68 68),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6968 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3496⟩,⟨⟨(R u15 Z302 15),Z5145,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6135,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2753,(R Z7288 u82 82),Z2753,Z2753⟩,Z3793⟩,⟨⟨Z565,(R (R (R Z5398 u42 42) u86 86) u106 106),Z565,Z565⟩,⟨(R u102 Z1906 102),Z6410,(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R (R Z3016 u90 90) u106 106),(R Z4272 u86 86)⟩,⟨⟨(R u15 Z768 15),(R (R Z5692 u42 42) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2229,(R Z6713 u68 68),Z2229,Z2229⟩,(R u127 Z3255 127),Z4696⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5004,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1356,(R Z6015 u68 68),Z1356,Z1356⟩,⟨(R u113 Z2533 113),(R Z7043 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3614⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5177 u42 42) u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6176 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2821 63),Z7593,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3832⟩,⟨⟨(R u79 Z657 79),(R (R Z5457 u42 42) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z1967 102),(R Z6558 u116 116),(R u102 Z1967 102),(R u102 Z1967 102)⟩,Z3082,(R Z4374 u90 90)⟩,⟨⟨Z882,Z5752,Z882,Z882⟩,⟨(R u44 Z2261 44),(R (R Z6755 u68 68) u82 82),(R u44 Z2261 44),(R u44 Z2261 44)⟩,(R u63 Z3272 63),Z4747⟩⟩,⟨⟨⟨Z159,(R (R Z5040 u42 42) u106 106),Z159,Z159⟩,⟨Z1447,Z6042,Z1447,Z1447⟩,⟨(R u49 Z2551 49),Z7136,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3651⟩,⟨⟨(R u65 Z441 65),(R (R Z5328 u86 86) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1789,(R (R Z6223 u82 82) u116 116),Z1789,Z1789⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7767 u116 116),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,(R (R Z4024 u42 42) u106 106)⟩,⟨⟨Z719,(R Z5532 u90 90),Z719,Z719⟩,⟨(R u104 (R u102 Z2057 102) 104),Z6600,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,(R u127 Z3162 127),Z4498⟩,⟨⟨(R Z1074 u86 86),(R (R Z5818 u42 42) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2344,(R Z6846 u68 68),Z2344,Z2344⟩,Z3324,(R Z4815 u90 90)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5095 u42 42) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u30 Z1507 30),Z6099,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R Z2671 u20 20),(R Z7198 u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3729⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R (R Z5366 u42 42) u86 86) u106 106),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u44 Z1827 44),(R Z6278 u83 83),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u113 Z2946 113),Z4120⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5567 u42 42) u90 90) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2107 u42 42),Z6668,(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R Z3225 u94 94),Z4576⟩,⟨⟨(R u88 Z1165 88),(R (R Z5847 u42 42) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u102 Z2382 102),(R (R Z6901 u82 82) u83 83),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3397,Z4910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4959 u42 42) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1287,(R (R Z5963 u68 68) u82 82),Z1287,Z1287⟩,⟨(R u49 Z2509 49),(R Z6998 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3506⟩,⟨⟨(R u15 Z318 15),(R (R Z5150 u42 42) u106 106),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6148,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2776 u38 38),(R Z7292 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3799⟩,⟨⟨(R u44 Z583 44),(R (R (R Z5402 u42 42) u86 86) u106 106),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z6440 u116 116),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,(R u63 Z3025 63),(R (R (R Z4286 u42 42) u86 86) u106 106)⟩,⟨⟨(R u79 Z788 79),Z5713,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2237 u108 108),(R Z6722 u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3259 127),Z4716⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5011,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1393 u83 83),(R (R Z6020 u68 68) u116 116),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u113 Z2538 113),(R Z7052 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3620⟩,⟨⟨(R u88 Z393 88),Z5188,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z6195 u82 82),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u127 Z2840 127),(R Z7627 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3861⟩,⟨⟨Z671,(R (R Z5466 u42 42) u106 106),Z671,Z671⟩,⟨(R u102 Z1975 102),Z6563,(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u92 Z3110 92),(R Z4402 u90 90)⟩,⟨⟨Z889,Z5764,Z889,Z889⟩,⟨(R u44 (R Z2266 u42 42) 44),(R (R Z6763 u68 68) u82 82),(R u44 (R Z2266 u42 42) 44),(R u44 (R Z2266 u42 42) 44)⟩,(R u127 Z3292 127),Z4764⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5045,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1493,Z6063,Z1493,Z1493⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z7170 u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3666⟩,⟨⟨(R u65 Z452 65),(R (R Z5336 u86 86) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1801,(R Z6230 u82 82),Z1801,Z1801⟩,⟨(R u88 Z2889 88),(R Z7815 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩,(R Z4060 u86 86)⟩,⟨⟨(R Z723 u94 94),(R Z5541 u90 90),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u104 Z2061 104),(R Z6619 u116 116),(R u104 Z2061 104),(R u104 Z2061 104)⟩,Z3177,Z4516⟩,⟨⟨Z1083,Z5823,Z1083,Z1083⟩,⟨Z2351,(R (R Z6860 u68 68) u116 116),Z2351,Z2351⟩,Z3328,(R (R Z4852 u42 42) u106 106)⟩⟩,⟨⟨⟨Z249,(R Z5107 u90 90),Z249,Z249⟩,⟨(R u30 Z1511 30),(R Z6104 u82 82),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R u49 Z2712 49),(R Z7223 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3746⟩,⟨⟨(R u15 Z518 15),(R Z5371 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1834,(R Z6288 u83 83),Z1834,Z1834⟩,(R u113 Z2955 113),Z4146⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5571 u42 42) u90 90) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2125,Z6695,Z2125,Z2125⟩,(R Z3229 u94 94),Z4636⟩,⟨⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5851 u42 42) u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u102 Z2389 102),(R Z6908 u82 82),(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3418,Z4919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4942 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1235,Z5859,Z1235,Z1235⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6917 u83 83),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3465⟩,⟨⟨Z275,Z5128,Z275,Z275⟩,⟨(R u30 Z1516 30),Z6112,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u113 Z2732 113),(R (R Z7254 u82 82) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3762⟩,⟨⟨(R u79 Z544 79),(R Z5378 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1892 u38 38),Z6312,(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R Z2989 u42 42),(R (R Z4258 u86 86) u90 90)⟩,⟨⟨(R u15 Z761 15),Z5653,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2135,(R Z6704 u116 116),Z2135,Z2135⟩,(R u127 Z3248 127),(R (R Z4656 u42 42) u106 106)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4972 u42 42) u90 90) u106 106),Z35,Z35⟩,⟨Z1297,(R Z5990 u68 68),Z1297,Z1297⟩,⟨(R u49 Z2524 49),(R Z7013 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3540⟩,⟨⟨(R u79 Z341 79),Z5166,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u88 Z1652 88),(R Z6160 u116 116),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u102 Z2787 102),Z7444,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3816⟩,⟨⟨(R u15 Z622 15),(R Z5413 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u102 Z1960 102),Z6539,(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u127 Z3057 127),(R Z4306 u86 86)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5734 u42 42) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u44 Z2248 44),(R Z6738 u68 68),(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u63 Z3265 63),Z4732⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5029 u42 42) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z6031,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u49 Z2544 49),Z7097,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3639⟩,⟨⟨(R u1 Z415 1),(R Z5314 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u102 Z1751 102),(R Z6210 u82 82),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u127 Z2850 127),(R Z7738 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3881⟩,⟨⟨(R u30 Z691 30),(R (R Z5491 u42 42) u106 106),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R Z2002 u40 40),Z6571,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u63 Z3127 63),Z4466⟩,⟨⟨Z1025,(R (R Z5772 u42 42) u106 106),Z1025,Z1025⟩,⟨Z2318,(R Z6808 u68 68),Z2318,Z2318⟩,(R u127 Z3297 127),(R Z4791 u86 86)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5078 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1499,Z6087,Z1499,Z1499⟩,⟨(R u113 Z2632 113),(R (R (R Z7185 u82 82) u83 83) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3686⟩,⟨⟨(R Z483 u42 42),(R Z5353 u86 86),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1815,(R Z6254 u83 83),Z1815,Z1815⟩,Z2912,Z4092⟩,⟨⟨(R u79 Z743 79),(R Z5547 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6628,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,(R u30 Z3197 30),Z4542⟩,⟨⟨(R u30 Z1094 30),(R (R Z5840 u42 42) u106 106),(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z6882 u68 68) u116 116),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3359,(R (R Z4885 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4947 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1247,(R Z5942 u116 116),Z1247,Z1247⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6943 u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3491⟩,⟨⟨(R u102 Z291 102),(R (R Z5141 u42 42) u106 106),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u30 Z1520 30),Z6130,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u113 Z2743 113),(R (R Z7269 u82 82) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3767⟩,⟨⟨(R u79 Z555 79),(R Z5391 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1897,(R Z6340 u116 116),Z1897,Z1897⟩,(R Z3013 u90 90),(R Z4266 u86 86)⟩,⟨⟨(R u15 Z765 15),Z5683,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u44 Z2193 44),Z6710,(R u44 Z2193 44),(R u44 Z2193 44)⟩,(R u127 Z3252 127),(R (R Z4665 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4978 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u30 Z1307 30),(R Z6000 u68 68),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R u113 Z2529 113),(R (R Z7037 u82 82) u83 83),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3575⟩,⟨⟨Z349,(R (R Z5174 u42 42) u106 106),Z349,Z349⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6170 u82 82) u83 83),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2808 63),Z7459,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3829⟩,⟨⟨(R u79 Z647 79),(R Z5421 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6548,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,Z3068,Z4356⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5747,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u44 Z2252 44),(R (R Z6749 u68 68) u82 82),(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R u63 Z3269 63),Z4740⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5037 u42 42) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u92 Z1439 92),(R Z6036 u82 82),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u49 Z2548 49),Z7106,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3645⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5320 u42 42) u86 86) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1786,(R Z6219 u82 82),Z1786,Z1786⟩,⟨Z2860,Z7764,Z2860,Z2860⟩,(R Z3986 u86 86)⟩,⟨⟨Z710,(R Z5522 u90 90),Z710,Z710⟩,⟨(R u104 Z2010 104),Z6588,(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u127 Z3152 127),(R (R Z4486 u42 42) u106 106)⟩,⟨⟨(R Z1070 u86 86),Z5779,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2338,(R Z6817 u68 68),Z2338,Z2338⟩,Z3318,(R Z4798 u86 86)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5087 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u30 Z1504 30),Z6094,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2658,(R Z7193 u82 82),Z2658,Z2658⟩,Z3703⟩,⟨⟨Z496,(R Z5362 u86 86),Z496,Z496⟩,⟨Z1821,(R Z6260 u83 83),Z1821,Z1821⟩,(R u49 Z2932 49),Z4112⟩,⟨⟨(R u79 Z747 79),(R Z5562 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2102,(R Z6663 u116 116),Z2102,Z2102⟩,Z3215,Z4552⟩,⟨⟨(R Z1153 u24 24),(R (R Z5844 u42 42) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u102 Z2376 102),Z6895,(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3380,Z4899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4952 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1283 u90 90),(R Z5958 u68 68),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2454,Z6969,Z2454,Z2454⟩,Z3498⟩,⟨⟨(R u15 Z308 15),Z5146,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6139,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2755,(R Z7289 u82 82),Z2755,Z2755⟩,Z3794⟩,⟨⟨(R u44 Z569 44),(R (R (R Z5399 u42 42) u86 86) u106 106),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1911,Z6411,Z1911,Z1911⟩,(R (R Z3017 u90 90) u106 106),(R Z4274 u86 86)⟩,⟨⟨(R u79 Z785 79),Z5694,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2230,(R (R Z6714 u68 68) u82 82),Z2230,Z2230⟩,(R u127 Z3256 127),Z4704⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5005 u42 42) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1364 u28 28),(R Z6016 u68 68),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2534 113),(R Z7044 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3617⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z5179,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6182 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2826 63),(R Z7594 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3847⟩,⟨⟨(R u79 Z658 79),Z5460,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1968 102),(R Z6559 u116 116),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u44 Z3085 44),(R Z4378 u90 90)⟩,⟨⟨(R Z885 u20 20),(R (R Z5761 u42 42) u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u44 Z2262 44),(R (R Z6760 u68 68) u82 82),(R u44 Z2262 44),(R u44 Z2262 44)⟩,(R u63 Z3273 63),(R Z4754 u90 90)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5041 u42 42) u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u30 Z1452 30),Z6050,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u113 Z2572 113),(R Z7149 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3661⟩,⟨⟨(R u65 Z446 65),(R (R Z5329 u86 86) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1796,(R (R Z6224 u82 82) u116 116),Z1796,Z1796⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7794 u116 116),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z4046⟩,⟨⟨(R Z720 u94 94),(R (R (R Z5535 u42 42) u90 90) u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6608,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,(R u127 Z3164 127),Z4502⟩,⟨⟨Z1075,(R (R Z5819 u42 42) u106 106),Z1075,Z1075⟩,⟨Z2345,(R Z6847 u68 68),Z2345,Z2345⟩,Z3325,(R (R (R Z4819 u42 42) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5103 u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u30 Z1508 30),Z6100,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2700,(R (R Z7199 u82 82) u116 116),Z2700,Z2700⟩,Z3735⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z5367 u86 86),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1828,(R Z6280 u83 83),Z1828,Z1828⟩,(R u113 Z2947 113),(R Z4126 u86 86)⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5568 u42 42) u90 90) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2108 u42 42),Z6672,(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R Z3226 u94 94),Z4584⟩,⟨⟨(R Z1181 u83 83),(R (R Z5848 u42 42) u106 106),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u102 Z2383 102),(R Z6902 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3399,Z4911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4960,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u30 Z1293 30),(R (R Z5964 u68 68) u82 82),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u49 Z2510 49),Z6999,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3517⟩,⟨⟨(R u15 Z320 15),Z5153,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1606,Z6155,Z1606,Z1606⟩,⟨(R Z2777 u38 38),(R Z7305 u83 83),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3800⟩,⟨⟨(R u92 Z594 92),(R Z5404 u86 86),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6444,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,(R u127 Z3045 127),(R Z4290 u86 86)⟩,⟨⟨(R u79 Z789 79),Z5716,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z2238 u108 108),(R (R Z6728 u68 68) u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3260 127),Z4720⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5014 u42 42) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z6023 u68 68),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u113 Z2540 113),(R Z7055 u83 83),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3632⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z5189,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R Z1735 u38 38),(R Z6196 u82 82),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u127 Z2841 127),Z7629,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3866⟩,⟨⟨(R u30 Z679 30),(R (R Z5481 u42 42) u106 106),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1977,Z6564,Z1977,Z1977⟩,(R (R Z3118 u108 108) u116 116),(R Z4410 u90 90)⟩,⟨⟨Z934,(R (R Z5768 u42 42) u106 106),Z934,Z934⟩,⟨Z2295,(R Z6783 u68 68),Z2295,Z2295⟩,(R u127 Z3293 127),Z4766⟩⟩,⟨⟨⟨(R Z167 u20 20),Z5052,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z1494 u94 94),Z6064,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2594,(R Z7171 u116 116),Z2594,Z2594⟩,Z3668⟩,⟨⟨Z459,(R (R Z5339 u86 86) u90 90),Z459,Z459⟩,⟨Z1808,(R Z6231 u82 82),Z1808,Z1808⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z7816 u116 116),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,(R Z4066 u90 90)⟩,⟨⟨(R u15 Z730 15),(R Z5543 u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 (R u102 Z2067 102) 104),(R Z6620 u116 116),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,(R u30 Z3193 30),Z4524⟩,⟨⟨(R u30 Z1084 30),Z5824,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2352,(R Z6861 u68 68),Z2352,Z2352⟩,Z3351,Z4855⟩⟩,⟨⟨⟨Z261,(R (R (R Z5108 u42 42) u90 90) u106 106),Z261,Z261⟩,⟨(R u30 Z1512 30),(R Z6106 u83 83),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u49 Z2717 49),(R (R Z7224 u82 82) u116 116),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3747⟩,⟨⟨(R u15 Z524 15),(R Z5372 u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u44 Z1838 44),(R Z6290 u83 83),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u113 Z2956 113),Z4148⟩,⟨⟨(R u79 Z755 79),(R Z5573 u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2130 u106 106),Z6696,(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u63 Z3234 63),Z4644⟩,⟨⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5852 u42 42) u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2390,(R Z6913 u82 82),Z2390,Z2390⟩,Z3420,Z4920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4944 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1236,Z5864,Z1236,Z1236⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6930 u83 83),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3467⟩,⟨⟨(R u102 Z282 102),Z5134,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u30 Z1517 30),Z6118,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u113 Z2733 113),(R Z7255 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3763⟩,⟨⟨(R u79 Z545 79),(R Z5380 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1893 u38 38),Z6315,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R Z2990 u42 42),(R (R Z4259 u86 86) u90 90)⟩,⟨⟨(R u15 Z762 15),(R (R Z5656 u42 42) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2189,(R Z6706 u116 116),Z2189,Z2189⟩,(R u127 Z3249 127),(R (R Z4657 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4973 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1298,(R Z5991 u68 68),Z1298,Z1298⟩,⟨(R u113 Z2525 113),Z7032,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3542⟩,⟨⟨(R u79 Z343 79),Z5168,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6163,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u102 Z2793 102),(R Z7450 u116 116),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3817⟩,⟨⟨(R u15 Z634 15),(R Z5414 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6540,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,(R u127 Z3061 127),(R Z4308 u86 86)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5735 u42 42) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u44 Z2249 44),(R Z6746 u68 68),(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u63 Z3266 63),Z4733⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5030,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u92 Z1430 92),Z6032,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u49 Z2545 49),Z7101,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3641⟩,⟨⟨(R u1 Z423 1),(R Z5315 u86 86),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1762 u106 106),(R Z6211 u82 82),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u127 Z2852 127),Z7739,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3884⟩,⟨⟨Z702,(R (R Z5492 u42 42) u106 106),Z702,Z702⟩,⟨Z2003,Z6572,Z2003,Z2003⟩,(R u63 Z3136 63),Z4470⟩,⟨⟨Z1048,(R (R Z5773 u42 42) u106 106),Z1048,Z1048⟩,⟨Z2326,(R Z6814 u68 68),Z2326,Z2326⟩,(R u127 Z3300 127),(R (R (R Z4792 u42 42) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z5081 u42 42) u86 86) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u30 Z1501 30),Z6088,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u113 Z2634 113),(R (R Z7186 u82 82) u83 83),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3688⟩,⟨⟨(R Z484 u42 42),(R (R (R Z5356 u42 42) u86 86) u106 106),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1817,(R Z6255 u83 83),Z1817,Z1817⟩,(R u49 Z2920 49),(R (R Z4096 u42 42) u106 106)⟩,⟨⟨(R u79 Z744 79),(R Z5548 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z2081 104),Z6659,(R u104 Z2081 104),(R u104 Z2081 104)⟩,Z3208,Z4544⟩,⟨⟨Z1095,(R (R Z5841 u42 42) u106 106),Z1095,Z1095⟩,⟨(R Z2371 u42 42),(R Z6884 u82 82),(R Z2371 u42 42),(R Z2371 u42 42)⟩,Z3372,(R (R Z4887 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4948 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1260,Z5950,Z1260,Z1260⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6944,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3493⟩,⟨⟨(R Z294 u86 86),Z5142,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6131,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2744 113),(R (R Z7280 u82 82) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3773⟩,⟨⟨(R u79 Z556 79),(R Z5393 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u102 Z1899 102),Z6344,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R (R Z3014 u90 90) u106 106),(R Z4267 u86 86)⟩,⟨⟨(R u15 Z766 15),(R (R Z5689 u42 42) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2203,Z6711,Z2203,Z2203⟩,(R u127 Z3253 127),(R (R Z4668 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4984 u42 42) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1308,(R Z6007 u68 68),Z1308,Z1308⟩,⟨(R u113 Z2530 113),(R Z7038 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3579⟩,⟨⟨Z353,(R (R Z5175 u42 42) u106 106),Z353,Z353⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6172 u82 82) u83 83),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2814 63),(R Z7465 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3830⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5424 u42 42) u90 90) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6555,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,Z3071,Z4364⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5749,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u44 Z2259 44),(R (R Z6751 u68 68) u82 82),(R u44 Z2259 44),(R u44 Z2259 44)⟩,(R u63 Z3270 63),(R (R Z4744 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R (R Z5038 u42 42) u106 106),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z6038 u83 83),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u49 Z2549 49),(R Z7134 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3647⟩,⟨⟨(R u65 Z437 65),(R Z5323 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1787,(R Z6220 u82 82),Z1787,Z1787⟩,⟨Z2870,Z7765,Z2870,Z2870⟩,(R Z3994 u90 90)⟩,⟨⟨Z715,(R (R (R Z5525 u42 42) u90 90) u106 106),Z715,Z715⟩,⟨(R u104 Z2013 104),(R Z6592 u116 116),(R u104 Z2013 104),(R u104 Z2013 104)⟩,(R u127 Z3153 127),Z4490⟩,⟨⟨(R Z1071 u86 86),Z5784,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2342,(R Z6839 u68 68),Z2342,Z2342⟩,Z3319,Z4802⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5088 u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u30 Z1505 30),Z6095,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2664,(R Z7194 u82 82),Z2664,Z2664⟩,Z3725⟩,⟨⟨(R Z506 u90 90),(R Z5363 u86 86),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1822,(R Z6270 u83 83),Z1822,Z1822⟩,(R u113 Z2940 113),Z4116⟩,⟨⟨(R u79 Z748 79),(R Z5565 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2104 u42 42),(R Z6664 u116 116),(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3220,(R (R Z4564 u42 42) u106 106)⟩,⟨⟨(R u88 Z1158 88),(R (R Z5845 u42 42) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2377,Z6899,Z2377,Z2377⟩,Z3392,Z4903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4955,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1285 u90 90),(R Z5959 u68 68),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2478 u40 40),Z6970,(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3500⟩,⟨⟨(R u15 Z309 15),Z5147,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6140,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2768,(R (R Z7290 u82 82) u116 116),Z2768,Z2768⟩,Z3795⟩,⟨⟨(R u44 Z574 44),(R (R (R Z5400 u42 42) u86 86) u106 106),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1923,Z6415,Z1923,Z1923⟩,Z3018,(R Z4276 u86 86)⟩,⟨⟨(R u79 Z786 79),Z5704,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2235,(R Z6716 u68 68),Z2235,Z2235⟩,(R u127 Z3257 127),Z4706⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5006,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u92 Z1370 92),(R (R Z6018 u68 68) u116 116),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u113 Z2536 113),(R (R Z7050 u82 82) u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3618⟩,⟨⟨(R u88 Z382 88),Z5180,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1712,(R Z6184 u82 82),Z1712,Z1712⟩,⟨(R u127 Z2834 127),Z7596,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3848⟩,⟨⟨(R u79 Z659 79),Z5462,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1969 102),(R Z6560 u116 116),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u44 Z3088 44),(R Z4381 u90 90)⟩,⟨⟨(R Z887 u20 20),Z5762,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u44 (R Z2263 u42 42) 44),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,(R u63 Z3274 63),Z4757⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5043,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1490,Z6051,Z1490,Z1490⟩,⟨(R u113 Z2573 113),Z7151,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3663⟩,⟨⟨(R u65 Z449 65),(R (R Z5330 u86 86) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1799,(R Z6226 u82 82),Z1799,Z1799⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7812 u116 116),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z4052⟩,⟨⟨(R Z721 u94 94),(R Z5538 u90 90),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6615,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,(R u127 Z3166 127),Z4506⟩,⟨⟨(R u30 Z1081 30),(R (R Z5821 u42 42) u106 106),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2347,(R (R Z6853 u68 68) u116 116),Z2347,Z2347⟩,Z3326,(R Z4820 u90 90)⟩⟩,⟨⟨⟨Z244,(R Z5104 u90 90),Z244,Z244⟩,⟨(R u30 Z1509 30),(R Z6102 u82 82),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u49 Z2706 49),(R Z7200 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3742⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z5369 u86 86),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u44 Z1832 44),(R (R Z6282 u83 83) u116 116),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u113 Z2952 113),(R Z4134 u90 90)⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5569 u42 42) u90 90) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2109,(R Z6691 u116 116),Z2109,Z2109⟩,(R Z3227 u94 94),(R (R Z4624 u42 42) u106 106)⟩,⟨⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5849 u42 42) u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2384,(R Z6904 u82 82),Z2384,Z2384⟩,Z3413,(R (R Z4914 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4968 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u30 Z1294 30),(R (R Z5966 u68 68) u83 83),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u49 Z2514 49),Z7000,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3524⟩,⟨⟨(R u79 Z328 79),Z5155,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1631 u24 24) u28 28),Z6156,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R Z2778 u38 38),(R Z7322 u83 83),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3810⟩,⟨⟨(R u92 Z603 92),(R Z5405 u86 86),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6448,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,(R u127 Z3049 127),(R Z4294 u86 86)⟩,⟨⟨(R u79 Z791 79),(R (R Z5725 u42 42) u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2240 u108 108),(R Z6729 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3261 127),Z4724⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5015,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 Z1426 92),(R Z6024 u68 68),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2541,(R Z7058 u83 83),Z2541,Z2541⟩,Z3633⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z5191,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1736 u42 42),(R Z6199 u82 82),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u127 Z2846 127),(R Z7630 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3868⟩,⟨⟨(R u30 Z688 30),Z5484,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1989,Z6566,Z1989,Z1989⟩,Z3124,(R Z4418 u90 90)⟩,⟨⟨(R Z940 u20 20),(R (R Z5769 u42 42) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2300,(R Z6784 u68 68),Z2300,Z2300⟩,(R u127 Z3294 127),(R (R Z4785 u86 86) u90 90)⟩⟩,⟨⟨⟨Z194,(R (R Z5074 u86 86) u90 90),Z194,Z194⟩,⟨(R Z1495 u94 94),Z6067,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2597 49),Z7172,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3670⟩,⟨⟨Z471,(R Z5340 u86 86),Z471,Z471⟩,⟨Z1812,(R Z6232 u82 82),Z1812,Z1812⟩,⟨(R u88 Z2900 88),(R Z7849 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z4074⟩,⟨⟨(R u15 Z739 15),(R (R (R Z5544 u42 42) u90 90) u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6623,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,Z3194,(R (R Z4526 u42 42) u106 106)⟩,⟨⟨(R u30 Z1085 30),Z5828,(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨Z2358,(R Z6879 u68 68),Z2358,Z2358⟩,Z3352,Z4858⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z5112 u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u30 Z1513 30),(R Z6107 u83 83),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u49 Z2719 49),(R Z7226 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3756⟩,⟨⟨(R u15 Z531 15),(R Z5374 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u104 Z1845 104),(R Z6292 u83 83),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u113 Z2958 113),(R (R Z4164 u42 42) u106 106)⟩,⟨⟨(R u79 Z757 79),(R Z5581 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2131 u106 106),Z6699,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u63 Z3235 63),(R (R Z4649 u42 42) u106 106)⟩,⟨⟨(R u88 (R u84 Z1226 84) 88),Z5853,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u102 Z2394 102),(R (R Z6914 u82 82) u116 116),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3462,(R Z4937 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4945 u42 42) u86 86) u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1238,Z5882,Z1238,Z1238⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6936,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3488⟩,⟨⟨Z284,Z5137,Z284,Z284⟩,⟨(R u30 Z1518 30),Z6119,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u113 Z2738 113),(R Z7256 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3764⟩,⟨⟨(R u79 Z550 79),(R Z5381 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1894 u38 38),Z6335,(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z2992,(R Z4262 u86 86)⟩,⟨⟨(R u15 Z763 15),Z5659,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u44 Z2191 44),(R Z6707 u116 116),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u127 Z3250 127),(R (R Z4660 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4974 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u30 Z1305 30),(R Z5992 u68 68),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u113 Z2526 113),(R Z7034 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3543⟩,⟨⟨(R u79 Z344 79),(R (R Z5172 u42 42) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6164,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u102 Z2796 102),Z7451,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3823⟩,⟨⟨(R u79 Z645 79),(R Z5417 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6546,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,(R u127 Z3062 127),(R Z4310 u86 86)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5736 u42 42) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u44 Z2250 44),(R Z6747 u68 68),(R u44 Z2250 44),(R u44 Z2250 44)⟩,(R u63 Z3267 63),(R Z4735 u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5035,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z6034 u82 82),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u49 Z2546 49),(R Z7104 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3642⟩,⟨⟨(R u1 Z424 1),(R Z5316 u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1765,(R Z6212 u82 82),Z1765,Z1765⟩,⟨Z2855,(R Z7745 u116 116),Z2855,Z2855⟩,Z3885⟩,⟨⟨Z704,(R (R Z5493 u42 42) u106 106),Z704,Z704⟩,⟨(R u104 Z2004 104),Z6580,(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u63 Z3140 63),Z4474⟩,⟨⟨Z1063,Z5775,Z1063,Z1063⟩,⟨Z2327,(R (R Z6815 u68 68) u116 116),Z2327,Z2327⟩,Z3316,(R Z4795 u86 86)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5083 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u30 Z1502 30),(R Z6091 u116 116),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z7189 u82 82),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3697⟩,⟨⟨(R Z485 u42 42),(R Z5359 u86 86),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1818,(R Z6256 u83 83),Z1818,Z1818⟩,(R u49 Z2921 49),Z4104⟩,⟨⟨(R u79 Z745 79),(R Z5550 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2083,Z6660,Z2083,Z2083⟩,Z3209,Z4548⟩,⟨⟨(R u30 Z1096 30),(R (R Z5842 u42 42) u106 106),(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6888,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,Z3375,(R (R Z4888 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4950 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1274,(R Z5955 u68 68),Z1274,Z1274⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6961,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3495⟩,⟨⟨Z300,Z5144,Z300,Z300⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6132,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2745 113),(R (R Z7287 u82 82) u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3774⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5397 u42 42) u86 86) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u102 Z1905 102),Z6346,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R (R Z3015 u90 90) u106 106),(R Z4270 u86 86)⟩,⟨⟨(R u15 Z767 15),(R (R Z5691 u42 42) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2204,Z6712,Z2204,Z2204⟩,(R u127 Z3254 127),(R (R Z4672 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4995 u42 42) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1341,(R Z6008 u68 68),Z1341,Z1341⟩,⟨(R u113 Z2531 113),(R Z7040 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3613⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5176 u42 42) u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6174 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2815 63),(R Z7486 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3831⟩,⟨⟨(R u79 Z656 79),(R Z5427 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6556,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,(R u44 Z3079 44),(R Z4370 u90 90)⟩,⟨⟨Z881,Z5751,Z881,Z881⟩,⟨(R u44 Z2260 44),(R (R Z6754 u68 68) u82 82),(R u44 Z2260 44),(R u44 Z2260 44)⟩,(R u63 Z3271 63),Z4745⟩⟩,⟨⟨⟨Z152,(R (R Z5039 u42 42) u106 106),Z152,Z152⟩,⟨(R u92 (R Z1443 u90 90) 92),(R Z6040 u83 83),(R u92 (R Z1443 u90 90) 92),(R u92 (R Z1443 u90 90) 92)⟩,⟨(R u49 Z2550 49),Z7135,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3649⟩,⟨⟨(R u65 Z440 65),(R (R Z5327 u86 86) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1788,(R (R Z6222 u82 82) u116 116),Z1788,Z1788⟩,⟨(R Z2880 u40 40),(R Z7766 u116 116),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z4008⟩,⟨⟨(R Z718 u94 94),(R Z5531 u90 90),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z2029,Z6596,Z2029,Z2029⟩,(R u127 Z3154 127),Z4494⟩,⟨⟨(R Z1072 u86 86),(R (R Z5817 u42 42) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2343,(R (R Z6845 u68 68) u116 116),Z2343,Z2343⟩,Z3320,(R (R Z4806 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5091,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1506 30),Z6098,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R Z2670 u20 20),(R Z7196 u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3726⟩,⟨⟨(R Z507 u106 106),(R Z5365 u86 86),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u44 Z1826 44),(R Z6272 u83 83),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u113 Z2943 113),Z4118⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5566 u42 42) u90 90) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2105 u42 42),Z6667,(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3224,Z4574⟩,⟨⟨(R u88 Z1159 88),(R (R Z5846 u42 42) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2378,Z6900,Z2378,Z2378⟩,Z3395,(R Z4907 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4958,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1286 u90 90),(R Z5960 u68 68),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2503 u108 108),Z6992,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3505⟩,⟨⟨(R u15 Z315 15),Z5149,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6147,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2774 u38 38),(R (R Z7291 u82 82) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3797⟩,⟨⟨(R u44 Z580 44),(R (R (R Z5401 u42 42) u86 86) u106 106),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6436,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,(R u63 Z3019 63),(R Z4282 u86 86)⟩,⟨⟨(R u79 Z787 79),(R (R Z5710 u42 42) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2236 u108 108),(R Z6721 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3258 127),Z4712⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5008,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 Z1371 92),(R (R Z6019 u68 68) u116 116),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u113 Z2537 113),(R Z7051 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3619⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z5183,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z6194 u82 82),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u127 Z2837 127),Z7611,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3854⟩,⟨⟨(R u79 Z660 79),Z5463,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z1970 102),Z6562,(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u92 Z3101 92),(R Z4383 u90 90)⟩,⟨⟨(R Z888 u20 20),Z5763,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u44 (R Z2264 u42 42) 44),(R (R Z6762 u68 68) u82 82),(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,(R u127 Z3291 127),(R (R Z4761 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5044,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1491,Z6062,Z1491,Z1491⟩,⟨(R u113 Z2575 113),Z7169,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3665⟩,⟨⟨(R u65 Z450 65),(R (R (R (R Z5333 u42 42) u86 86) u90 90) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1800,(R Z6228 u82 82),Z1800,Z1800⟩,⟨(R (R Z2885 u24 24) u40 40),Z7813,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,(R Z4058 u86 86)⟩,⟨⟨(R Z722 u94 94),(R Z5539 u90 90),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6616,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,Z3175,Z4510⟩,⟨⟨Z1082,(R (R Z5822 u42 42) u106 106),Z1082,Z1082⟩,⟨Z2348,(R Z6854 u68 68),Z2348,Z2348⟩,Z3327,(R Z4822 u90 90)⟩⟩,⟨⟨⟨Z247,(R Z5105 u90 90),Z247,Z247⟩,⟨(R u30 Z1510 30),(R Z6103 u82 82),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u49 Z2707 49),(R Z7217 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3745⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z5370 u86 86),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R u44 Z1833 44),(R (R Z6284 u83 83) u116 116),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u113 Z2953 113),Z4142⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5570 u42 42) u90 90) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2121,(R Z6692 u116 116),Z2121,Z2121⟩,(R Z3228 u94 94),Z4628⟩,⟨⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5850 u42 42) u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u102 Z2388 102),(R Z6907 u82 82),(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3417,Z4917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4969 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u30 Z1295 30),(R (R Z5968 u68 68) u83 83),(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨(R u49 Z2515 49),(R Z7006 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3536⟩,⟨⟨(R u79 Z331 79),Z5156,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u92 (R u88 Z1649 88) 92),(R Z6158 u116 116),(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,⟨(R Z2779 u38 38),(R Z7361 u83 83),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3813⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R Z5406 u86 86),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u102 Z1958 102),Z6535,(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R u127 Z3050 127),(R Z4298 u86 86)⟩,⟨⟨(R u79 Z794 79),(R (R Z5732 u42 42) u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2241,(R (R Z6731 u68 68) u82 82),Z2241,Z2241⟩,(R u127 Z3263 127),Z4726⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z5017,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u92 Z1427 92),(R Z6027 u68 68),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u49 Z2542 49),(R Z7066 u83 83),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3635⟩,⟨⟨Z406,Z5192,Z406,Z406⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6203 u82 82),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u127 Z2847 127),(R Z7631 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3875⟩,⟨⟨Z689,Z5486,Z689,Z689⟩,⟨Z1990,Z6567,Z1990,Z1990⟩,(R u63 Z3125 63),Z4422⟩,⟨⟨(R Z941 u20 20),(R (R Z5770 u42 42) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2303,(R (R Z6790 u68 68) u116 116),Z2303,Z2303⟩,(R u127 Z3295 127),(R Z4788 u86 86)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z5076 u86 86),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1496 u94 94),Z6071,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2598 49),(R (R Z7173 u82 82) u83 83),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3680⟩,⟨⟨Z480,(R Z5342 u86 86),Z480,Z480⟩,⟨Z1813,(R Z6242 u83 83),Z1813,Z1813⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z7850 u116 116),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z4080⟩,⟨⟨(R u15 Z741 15),(R Z5545 u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z6624,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,(R u30 Z3195 30),Z4532⟩,⟨⟨Z1086,(R (R Z5838 u42 42) u106 106),Z1086,Z1086⟩,⟨Z2364,(R Z6880 u68 68),Z2364,Z2364⟩,Z3353,Z4879⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z5114 u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u30 Z1514 30),(R Z6108 u83 83),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u113 Z2727 113),(R Z7248 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3758⟩,⟨⟨(R u79 Z539 79),(R (R (R Z5375 u42 42) u86 86) u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),Z6310,(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,Z2978,Z4184⟩,⟨⟨(R u15 Z759 15),(R (R Z5601 u42 42) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2133 u106 106),Z6700,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u63 Z3244 63),(R (R Z4650 u42 42) u106 106)⟩,⟨⟨(R u88 (R u84 Z1227 84) 88),Z5855,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2397 u106 106),(R Z6915 u82 82),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3463,(R (R Z4938 u86 86) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19875 ok19875)
