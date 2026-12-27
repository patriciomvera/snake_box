import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s19690 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 95668450983982) (lf 90117) (lf 90117)) (node (lf 15771984011) (lf 8265105228598277226574) (lf 15771984011) (lf 15771984011)) (node (lf 8929188018558074372242) (lf 8560136001704948105224) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16980549875)) (node (node (lf 13624369291) (lf 1117015865977405536) (lf 13624369291) (lf 13624369291)) (node (lf 35737953558569) (lf 1004423672578670604) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029675210) (lf 7305712375291212873748) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 139104664395965)) (node (node (lf 1499287) (lf 7084387486198430908456) (lf 1499287) (lf 1499287)) (node (lf 96718788228421268288241696) (lf 945860936248999974) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990887) (lf 7674674288259443916838) (lf 1990887) (lf 1990887)) (lf 3522845)) (node (node (lf 6509830173) (lf 954863182198439990) (lf 6509830173) (lf 6509830173)) (node (lf 1053962173196812426) (lf 1004423676336767044) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15772246187) (lf 8117477222917199183932) (lf 15772246187) (lf 15772246187)) (lf 3260771))) (node (node (node (lf 1597579) (lf 963877535123947578) (lf 1597579) (lf 1597579)) (node (lf 1071961176664260750) (lf 9298276023513268551766) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6241820693) (lf 936825693676011532) (lf 6241820693) (lf 6241820693)) (lf 16577880247)) (node (node (lf 1695887) (lf 7822203199355556839452) (lf 1695887) (lf 1695887)) (node (lf 33539064487979) (lf 1004410478975811604) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555767885) (lf 882796790993436708) (lf 53332555767885) (lf 53332555767885)) (lf 2056383)) (node (node (lf 3959660571) (lf 1008898681950797864) (lf 3959660571) (lf 3959660571)) (node (lf 1613893) (lf 122608163455024) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 1044928579286925354) (lf 7315693605) (lf 7315693605)) (lf 3260721)) (node (node (lf 30239724216359) (lf 9150449853951027707962) (lf 30239724216359) (lf 30239724216359)) (node (lf 59929625468997) (lf 1004417079669555274) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194319) (lf 936856481880997956) (lf 16175194319) (lf 16175194319)) (lf 3178869))) (node (node (node (lf 13221601413) (lf 117660831105100) (lf 13221601413) (lf 13221601413)) (node (lf 11289920815357025861650) (lf 105012487651336) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 134704470204565) (lf 7231970430594467725324) (lf 134704470204565) (lf 134704470204565)) (lf 141303956185273)) (node (node (lf 3422773267) (lf 9298023790048298139676) (lf 3422773267) (lf 3422773267)) (node (lf 35738222026781) (lf 105014500835364) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218653) (lf 891810587452260388) (lf 139103322218653) (lf 139103322218653)) (lf 8657838145)) (node (node (lf 51129237020685) (lf 8855446054063609479208) (lf 51129237020685) (lf 51129237020685)) (node (lf 1035945575865442498) (lf 909832140035276850) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15638257863) (lf 936857579513495600) (lf 15638257863) (lf 15638257863)) (lf 3506497)) (node (node (lf 57727649128487) (lf 8855392024062220468288) (lf 57727649128487) (lf 57727649128487)) (node (lf 8781650092566125265038) (lf 122609640243282) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111225898279995991730552880) (lf 8560280153176907939914) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3359103))) (node (node (node (lf 1122439) (lf 1080980471888609364) (lf 1122439) (lf 1122439)) (node (lf 103366442500244) (lf 1099000913752653832) (lf 103366442500244) (lf 103366442500244)) (node (lf 794711) (lf 936825695555420172) (lf 794711) (lf 794711)) (lf 16846250203)) (node (node (lf 10182981046450943836164) (lf 9150666010240467468316) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16980123837) (lf 127556167467044) (lf 16980123837) (lf 16980123837)) (node (lf 1843297) (lf 1044949469739221028) (lf 1843297) (lf 1843297)) (lf 3318163)) (node (node (lf 990895282651873420) (lf 954858784151928878) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 5436383241) (lf 990896933730746424) (lf 5436383241) (lf 5436383241)) (node (lf 136905372803241) (lf 9002956961756329164850) (lf 136905372803241) (lf 136905372803241)) (lf 3162451)) (node (node (lf 128105521160329) (lf 963886874261880908) (lf 128105521160329) (lf 128105521160329)) (node (lf 16175079633) (lf 882780298319003656) (lf 16175079633) (lf 16175079633)) (lf 16443662547) (lf 819747502097350696)))) (node (node (node (node (lf 155659) (lf 963865988708352046) (lf 155659) (lf 155659)) (node (lf 1540266) (lf 8265105231896812109908) (lf 1540266) (lf 1540266)) (node (lf 6241820755) (lf 891787500258377736) (lf 6241820755) (lf 6241820755)) (lf 16712114405)) (node (node (lf 42333143932933) (lf 6420223628153316507676) (lf 42333143932933) (lf 42333143932933)) (node (lf 1405189058732695592) (lf 1098983321835044876) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 9224371956382669815962) (lf 8117450179329202356244) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1153060609606779068)) (node (node (lf 12282159239) (lf 9150422822457658785832) (lf 12282159239) (lf 12282159239)) (node (lf 1153027620231151800) (lf 1044957720237375526) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925315) (lf 8117450189224807006246) (lf 1925315) (lf 1925315)) (lf 3195173)) (node (node (lf 319523) (lf 9150539923744552026166) (lf 319523) (lf 319523)) (node (lf 59928820162635) (lf 122608700719172) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727060930637) (lf 7453376426261984362564) (lf 68727060930637) (lf 68727060930637)) (lf 3178861))) (node (node (node (lf 2483101701) (lf 954870336271843392) (lf 2483101701) (lf 2483101701)) (node (lf 62126769446959) (lf 9298276029010826690656) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327672045637) (lf 7231871351402665394188) (lf 64327672045637) (lf 64327672045637)) (lf 9150697582724241866934)) (node (node (lf 13892968591) (lf 7822239228152575868956) (lf 13892968591) (lf 13892968591)) (node (lf 94905178124558541550600218) (lf 1004413777510744084) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555702301) (lf 1044926379994693668) (lf 53332555702301) (lf 53332555702301)) (lf 1958111)) (node (node (lf 10537361547) (lf 9150512894450206359592) (lf 10537361547) (lf 10537361547)) (node (lf 116561454579844) (lf 115461539381296) (lf 116561454579844) (lf 116561454579844)) (node (lf 16443580645) (lf 891813885987192880) (lf 16443580645) (lf 16443580645)) (lf 3309875)) (node (node (lf 6715398561535624495238) (lf 9298113878533520130106) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100344237589254090412032012) (lf 111063493083210) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911055) (lf 8560280149878373056580) (lf 16040911055) (lf 16040911055)) (lf 3342709))) (node (node (node (lf 2617434119) (lf 136352529055820) (lf 2617434119) (lf 2617434119)) (node (lf 133602945163411) (lf 882810539452432392) (lf 133602945163411) (lf 133602945163411)) (node (lf 1098995421161226388) (lf 7748515293456293724172) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1121531563521933496)) (node (node (lf 12013707411) (lf 1116978477548535836) (lf 12013707411) (lf 12013707411)) (node (lf 1423172670715281436) (lf 105015708942372) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 9298167940976811344028) (lf 1044936275599491108) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 17249050817)) (node (node (lf 85837127537679366701088780) (lf 9298239969427482083368) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8486466157489704943750) (lf 1004423675128807474) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781959) (lf 1044949469739221040) (lf 16577781959) (lf 16577781959)) (lf 3227973)) (node (node (lf 26940786647049) (lf 9150548936441364922432) (lf 26940786647049) (lf 26940786647049)) (node (lf 53331750412365) (lf 1044957723861254236) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507124957392) (lf 990906274479308880) (lf 132507124957392) (lf 132507124957392)) (lf 3506559))) (node (node (node (lf 1384585) (lf 981902379597906006) (lf 1384585) (lf 1384585)) (node (lf 134153036513428) (lf 860280996711710732) (lf 134153036513428) (lf 134153036513428)) (node (lf 8120967253) (lf 1098955282677858316) (lf 8120967253) (lf 8120967253)) (lf 2072701)) (node (node (lf 14295408787) (lf 7084333443002902364200) (lf 14295408787) (lf 14295408787)) (node (lf 16980091037) (lf 134155384815652) (lf 16980091037) (lf 16980091037)) (node (lf 140752589668572) (lf 1099005860212703268) (lf 140752589668572) (lf 140752589668572)) (lf 3244301)) (node (node (lf 86441664369572614215221262) (lf 8855392014166615818286) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 860241) (lf 882810542942093372) (lf 860241) (lf 860241)) (node (lf 1117020816129425576) (lf 8560172056890246201400) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3424599)) (node (node (lf 1044936279962468488) (lf 1117009263874179148) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 63228026200147) (lf 747672308155727880) (lf 63228026200147) (lf 63228026200147)) (lf 16846315699) (lf 954855490918711336)))) (node (node (node (node (lf 1204357) (lf 1080959579020197934) (lf 1204357) (lf 1204357)) (node (lf 1540236) (lf 9298140914424935563348) (lf 1540236) (lf 1540236)) (node (lf 51132995625029) (lf 8560280116893024223240) (lf 51132995625029) (lf 51132995625029)) (lf 9298276040563618513108)) (node (node (lf 1155211) (lf 7822176177757792567324) (lf 1155211) (lf 1155211)) (node (lf 12416639145) (lf 860280997248581652) (lf 12416639145) (lf 12416639145)) (node (lf 68725987057755) (lf 8560226080294565445652) (lf 68725987057755) (lf 68725987057755)) (lf 2105595)) (node (node (lf 12416376969) (lf 7822284270745919422504) (lf 12416376969) (lf 12416376969)) (node (lf 565315) (lf 860288695306485802) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 8560226090190170095654) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326245)) (node (node (lf 1400995) (lf 9150566945342316298294) (lf 1400995) (lf 1400995)) (node (lf 42336231399437) (lf 1004417079401119814) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 8560181070686570725444) (lf 1957999) (lf 1957999)) (lf 3342701))) (node (node (node (lf 4630618117) (lf 1080969474624847936) (lf 4630618117) (lf 4630618117)) (node (lf 1369155862660497448) (lf 105014501302310) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 134705007206611) (lf 1044912086343614476) (lf 134705007206611) (lf 134705007206611)) (lf 66528306077753)) (node (node (lf 14026907785) (lf 8264979100320919928860) (lf 14026907785) (lf 14026907785)) (node (lf 102816351084699) (lf 1004418175557320724) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718491165) (lf 101158828245028) (lf 68725718491165) (lf 68725718491165)) (lf 8658067577)) (node (node (lf 14698111123) (lf 9150539916047970631720) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 12818677808) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 891820483057057840) (lf 1892455) (lf 1892455)) (lf 3391803)) (node (node (lf 8486322024707295297670) (lf 954868679756578880) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644900102929432590) (lf 990906280049344592) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974385) (lf 1098986069003436100) (lf 1974385) (lf 1974385)) (lf 3187075))) (node (node (node (lf 11208351879) (lf 1008919577168183374) (lf 11208351879) (lf 11208351879)) (node (lf 16443187379) (lf 1004413776705437704) (lf 16443187379) (lf 16443187379)) (node (lf 103367511432038389123694614) (lf 7453376395475658784780) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8389615675)) (node (node (lf 12013756563) (lf 8265096193911231774748) (lf 12013756563) (lf 12013756563)) (node (lf 12953559227) (lf 108864469516324) (lf 12953559227) (lf 12953559227)) (node (lf 794719) (lf 990899676335603748) (lf 794719) (lf 794719)) (lf 17248952545)) (node (node (lf 121506572230805) (lf 837765193303277614) (lf 121506572230805) (lf 121506572230805)) (node (lf 4765294601) (lf 122607492759602) (lf 4765294601) (lf 4765294601)) (node (lf 1908841) (lf 1099005860212703280) (lf 1908841) (lf 1908841)) (lf 3162443)) (node (node (lf 57727112224777) (lf 9298167925027583557696) (lf 57727112224777) (lf 57727112224777)) (node (lf 62128917192783) (lf 127556167499880) (lf 62128917192783) (lf 62128917192783)) (lf 1990771) (lf 783715955829489692))) (node (node (node (lf 2885902347) (lf 1117010366271782998) (lf 2885902347) (lf 2885902347)) (node (lf 65424767508531) (lf 860290892316508172) (lf 65424767508531) (lf 65424767508531)) (node (lf 51133398278219) (lf 1044916484390027284) (lf 51133398278219) (lf 51133398278219)) (lf 68727329235005)) (node (node (lf 1220741) (lf 8264925063722461151272) (lf 1220741) (lf 1220741)) (node (lf 516155) (lf 860288695038050342) (lf 516155) (lf 516155)) (node (lf 942187) (lf 936839987327270950) (lf 942187) (lf 942187)) (lf 3178773)) (node (node (lf 1826971) (lf 9150666020136072118318) (lf 1826971) (lf 1826971)) (node (lf 50033081294923) (lf 891820491177246788) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742795) (lf 936849884811231288) (lf 7315742795) (lf 7315742795)) (lf 3318163)) (node (node (lf 10994520702000933650442) (lf 1080981565829988428) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 102158438002440724053245970) (lf 828737101985349640) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 68727597867109) (lf 1080956280485314600)))) (node (node (node (node (lf 1335431) (lf 107214598144054) (lf 1335431) (lf 1335431)) (node (lf 61026049810471) (lf 8265123247394833252438) (lf 61026049810471) (lf 61026049810471)) (node (lf 46734814781461) (lf 747674506507878412) (lf 46734814781461) (lf 46734814781461)) (lf 16712130791)) (node (node (lf 5301985295) (lf 9150341751067296202780) (lf 5301985295) (lf 5301985295)) (node (lf 1515689) (lf 860288693830090772) (lf 1515689) (lf 1515689)) (node (lf 51133398294557) (lf 9002956945263654748180) (lf 51133398294557) (lf 51133398294557)) (lf 2105535)) (node (node (lf 12349259924) (lf 9150449844055423057960) (lf 12349259924) (lf 12349259924)) (node (lf 1614019) (lf 1098983323848310826) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 7231952432688632627242) (lf 7047258181) (lf 7047258181)) (lf 3244331)) (node (node (lf 10773348921001831055364) (lf 7822284280641524072506) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59928820162629) (lf 1044957722384859206) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927727) (lf 8117477227315245695044) (lf 7449927727) (lf 7449927727)) (lf 3457393))) (node (node (node (lf 9463472261) (lf 1135014321366990912) (lf 9463472261) (lf 9463472261)) (node (lf 63225878470707) (lf 105012487553032) (lf 63225878470707) (lf 63225878470707)) (node (lf 134704470319253) (lf 7231952416195958210572) (lf 134704470319253) (lf 134704470319253)) (lf 136905775554793)) (node (node (lf 13959790728) (lf 7822284264148849655836) (lf 13959790728) (lf 13959790728)) (node (lf 9224227824150620029082) (lf 1044957719029415956) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766869) (lf 127550328537124) (lf 139103053766869) (lf 139103053766869)) (lf 8658034801)) (node (node (lf 8043618171440365453450) (lf 8855401018067335692328) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 56630687948871) (lf 860290894866645042) (lf 56630687948871) (lf 56630687948871)) (node (lf 7986798631) (lf 1044942872669356080) (lf 7986798631) (lf 7986798631)) (lf 3375425)) (node (node (lf 22542605918217) (lf 8265069192104676802624) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405666967751) (lf 122609506025552) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129454063665) (lf 990900776921169990) (lf 62129454063665) (lf 62129454063665)) (lf 3416479))) (node (node (node (lf 13356032135) (lf 963886881576763476) (lf 13356032135) (lf 13356032135)) (node (lf 12685090965) (lf 1044940126038065160) (lf 12685090965) (lf 12685090965)) (node (lf 1108007568553853078) (lf 7748542315054057996300) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16980599003)) (node (node (lf 1220629) (lf 8265123215508996046876) (lf 1220629) (lf 1220629)) (node (lf 12685107357) (lf 114362027737124) (lf 12685107357) (lf 12685107357)) (node (lf 1843423) (lf 936859778536783908) (lf 1843423) (lf 1843423)) (lf 3162371)) (node (node (lf 121508719730829) (lf 7822284274044454305838) (lf 121508719730829) (lf 121508719730829)) (node (lf 581641) (lf 1004410481391730744) (lf 581641) (lf 581641)) (node (lf 8121032745) (lf 9002893911361545863218) (lf 8121032745) (lf 8121032745)) (lf 3359055)) (node (node (lf 57728185999369) (lf 963883575726948428) (lf 57728185999369) (lf 57728185999369)) (node (lf 7584096337) (lf 134155384815724) (lf 7584096337) (lf 7584096337)) (lf 8255332403) (lf 963877533110681628))) (node (node (node (lf 11476770955) (lf 1080983770423492698) (lf 11476770955) (lf 11476770955)) (node (lf 9076653869361651925142) (lf 909832137485139980) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139091) (lf 882786895388868628) (lf 138003542139091) (lf 138003542139091)) (lf 114852675792889672121417788)) (node (node (lf 14295474325) (lf 7822239234749645635624) (lf 14295474325) (lf 14295474325)) (node (lf 1564855) (lf 891817740720455718) (lf 1564855) (lf 1564855)) (node (lf 1990885) (lf 91266713255974) (lf 1990885) (lf 1990885)) (lf 3326229)) (node (node (lf 1564815) (lf 7822284278442500816950) (lf 1564815) (lf 1564815)) (node (lf 120410416439435) (lf 936856487451033668) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943819) (lf 8560172059089269456956) (lf 16040943819) (lf 16040943819)) (lf 3490145)) (node (node (lf 12550791339) (lf 1117015860944044108) (lf 12550791339) (lf 12550791339)) (node (lf 120410819158163) (lf 8560090965708674318344) (lf 120410819158163) (lf 120410819158163)) (lf 13724918087124272316500) (lf 819750800632234030))))) (node (node (node (node (node (lf 155653) (lf 107214061273134) (lf 155653) (lf 155653)) (node (lf 8633913991695749628042) (lf 8855401038958056620110) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206032956583854226) (lf 8117450172732132589576) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16443662549)) (node (node (lf 13624500363) (lf 1117024657037197347) (lf 13624500363) (lf 13624500363)) (node (lf 66524816023607) (lf 1044940126306500620) (lf 66524816023607) (lf 66524816023607)) (node (lf 8191345281055680184474) (lf 7748434233061047418900) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1153060609606975708)) (node (node (lf 1761431) (lf 7822257249148155150376) (lf 1761431) (lf 1761431)) (node (lf 96718788228421268288176160) (lf 990896932522786854) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1892547) (lf 8560118003799113007142) (lf 1892547) (lf 1892547)) (lf 3359007)) (node (node (lf 6510092321) (lf 963870381587398710) (lf 6510092321) (lf 6510092321)) (node (lf 8634058124478159274122) (lf 1044942878508122180) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930667) (lf 909830486070214716) (lf 68727060930667) (lf 68727060930667)) (lf 3309923))) (node (node (node (lf 1597587) (lf 105564055633984) (lf 1597587) (lf 1597587)) (node (lf 1071961176664227982) (lf 9298167939321234718810) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852433477) (lf 1044912086343516172) (lf 7852433477) (lf 7852433477)) (lf 16577781975)) (node (node (lf 11745222795) (lf 8855220867485170778140) (lf 11745222795) (lf 11745222795)) (node (lf 32439015923739) (lf 891817739512496148) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057749) (lf 909818389160312868) (lf 68725987057749) (lf 68725987057749)) (lf 2023663)) (node (node (lf 6107144219) (lf 1080956277062467624) (lf 6107144219) (lf 6107144219)) (node (lf 5704884293) (lf 107764957872176) (lf 5704884293) (lf 5704884293)) (node (lf 7852564549) (lf 882803388063301680) (lf 7852564549) (lf 7852564549)) (lf 3309873)) (node (node (lf 56628540153895) (lf 9298023806540972556346) (lf 56628540153895) (lf 56628540153895)) (node (lf 51132458639373) (lf 1004418179181199434) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194287) (lf 8117513256112264724548) (lf 16175194287) (lf 16175194287)) (lf 3228021))) (node (node (node (lf 13221666949) (lf 119859854393420) (lf 13221666949) (lf 13221666949)) (node (lf 12282388627) (lf 860285394489851912) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364932) (lf 7305793435686459179020) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1153058410315284712)) (node (node (lf 5570453523) (lf 954848888547278876) (lf 5570453523) (lf 5570453523)) (node (lf 68723839311931) (lf 105014769303588) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053717661) (lf 882806686598234148) (lf 139103053717661) (lf 139103053717661)) (lf 17249050873)) (node (node (lf 51131384569877) (lf 9150593959243499175976) (lf 51131384569877) (lf 51131384569877)) (node (lf 963883583311200390) (lf 936853737799548978) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15638257831) (lf 1044943972181000240) (lf 15638257831) (lf 15638257831)) (lf 3522881)) (node (node (lf 57728185999399) (lf 9150539929242110165056) (lf 57728185999399) (lf 57728185999399)) (node (lf 8781650092016033906830) (lf 1098993770618060882) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192074449) (lf 990902975944425546) (lf 132507192074449) (lf 132507192074449)) (lf 3383707))) (node (node (node (lf 11342520455) (lf 1117009266760155220) (lf 11342520455) (lf 11342520455)) (node (lf 134153036562610) (lf 860268902083624972) (lf 134153036562610) (lf 134153036562610)) (node (lf 8120967255) (lf 9002956940865608237068) (lf 8120967255) (lf 8120967255)) (lf 16846250171)) (node (node (lf 1243039678521843716) (lf 9298275991627431346204) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 16980123837) (lf 12818677796) (lf 16980123837) (lf 16980123837)) (node (lf 106390194929471084095471648) (lf 1044956066809085988) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3211529)) (node (node (lf 990895282651824268) (lf 1008901980485681198) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 860229) (lf 1044940129259290680) (lf 860229) (lf 860229)) (node (lf 1117024664621465828) (lf 7305793459875714990136) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3277139)) (node (node (lf 101166412513416) (lf 981901273039798348) (lf 101166412513416) (lf 101166412513416)) (node (lf 131956429430990) (lf 891787497707962376) (lf 131956429430990) (lf 131956429430990)) (lf 16443662515) (lf 864783498371137576)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963877534318641198) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1392780) (lf 9150548947436481200212) (lf 1392780) (lf 1392780)) (node (lf 5704933445) (lf 8117477194329896861704) (lf 5704933445) (lf 5704933445)) (lf 16712114389)) (node (node (lf 1207006482449645572) (lf 6715371533333206204444) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1515703) (lf 105013292859412) (lf 1515703) (lf 1515703)) (node (lf 1810525) (lf 882786898073387028) (lf 1810525) (lf 1810525)) (lf 1139548161054572732)) (node (node (lf 14429642887) (lf 9297996775047603634216) (lf 14429642887) (lf 14429642887)) (node (lf 140750441922748) (lf 105014501408806) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925283) (lf 8560172046994641551398) (lf 1925283) (lf 1925283)) (lf 3227941)) (node (node (lf 352291) (lf 9298113876334496874550) (lf 352291) (lf 352291)) (node (lf 44535388921869) (lf 1098986074036666436) (lf 44535388921869) (lf 44535388921869)) (node (lf 13429788193594314408036) (lf 7674737355146901635140) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3244397))) (node (node (node (lf 4630585349) (lf 963877535526600768) (lf 4630585349) (lf 4630585349)) (node (lf 62126769446953) (lf 105012756471820) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327672045589) (lf 8560036924712169029644) (lf 64327672045589) (lf 64327672045589)) (lf 2039929)) (node (node (lf 9597722761) (lf 9150404801462079504412) (lf 9597722761) (lf 9597722761)) (node (lf 103916399648939) (lf 936853735786283028) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057693) (lf 91266713174052) (lf 68725987057693) (lf 68725987057693)) (lf 1958079)) (node (node (lf 12550643867) (lf 7896161319033439420456) (lf 12550643867) (lf 12550643867)) (node (lf 125357547602052) (lf 120959097602096) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638241477) (lf 936849882931986480) (lf 15638241477) (lf 15638241477)) (lf 3326259)) (node (node (lf 8486322024707362447522) (lf 9298167921729048674362) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1695823) (lf 122609103372362) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 990899677409542212) (lf 16040911023) (lf 16040911023)) (lf 3252619))) (node (node (node (lf 4765048839) (lf 138551552344140) (lf 4765048839) (lf 4765048839)) (node (lf 8929061901273685835922) (lf 1004410478170505224) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1098999269653250196) (lf 8117450174931155845132) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1153058410315186360)) (node (node (lf 14161191059) (lf 1134992876326453276) (lf 14161191059) (lf 14161191059)) (node (lf 1423205656265465914) (lf 105015977410596) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1135030266232520860) (lf 891820483057057828) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 17249018097)) (node (node (lf 85837127663781805736280084) (lf 9298275998224501112872) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5436399685) (lf 1044940128856637490) (lf 5436399685) (lf 5436399685)) (node (lf 16577781927) (lf 114356457701424) (lf 16577781927) (lf 16577781927)) (lf 3260741)) (node (node (lf 57727649128485) (lf 9298122889031309770816) (lf 57727649128485) (lf 57727649128485)) (node (lf 62127843434573) (lf 122610311331932) (lf 62127843434573) (lf 62127843434573)) (node (lf 140753663541456) (lf 9003002015344788996178) (lf 140753663541456) (lf 140753663541456)) (lf 95668450910254))) (node (node (node (lf 1138699) (lf 1008923975214694486) (lf 1138699) (lf 1138699)) (node (lf 134153036562580) (lf 105012756086796) (lf 134153036562580) (lf 134153036562580)) (node (lf 991317) (lf 747678904554389524) (lf 991317) (lf 991317)) (lf 70926889558125)) (node (node (lf 14295408787) (lf 783718699239850024) (lf 14295408787) (lf 14295408787)) (node (lf 16980091037) (lf 860280998456541222) (lf 16980091037) (lf 16980091037)) (node (lf 1153045214564942032) (lf 801731996492890150) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3260685)) (node (node (lf 1269911) (lf 9150539919346505515054) (lf 1269911) (lf 1269911)) (node (lf 7047094281) (lf 945860937725395004) (lf 7047094281) (lf 7047094281)) (node (lf 1117024664621465768) (lf 882806689282687032) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3391835)) (node (node (lf 127555698237576) (lf 1135023662652096588) (lf 127555698237576) (lf 127555698237576)) (node (lf 50033483997203) (lf 6789149491433807593480) (lf 50033483997203) (lf 50033483997203)) (lf 16309182643) (lf 963862690173468712)))) (node (node (node (node (lf 1597573) (lf 1080971124630487086) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 9150593983432754987092) (lf 1433647) (lf 1433647)) (node (lf 64327672045651) (lf 7231790286609372577804) (lf 64327672045651) (lf 64327672045651)) (lf 8121147447)) (node (node (lf 10537246853) (lf 7895963154052764991516) (lf 10537246853) (lf 10537246853)) (node (lf 16711622839) (lf 105013292957716) (lf 16711622839) (lf 16711622839)) (node (lf 53332555816989) (lf 936830093601931284) (lf 53332555816989) (lf 53332555816989)) (lf 2105591)) (node (node (lf 12416360585) (lf 7896071247040891846696) (lf 12416360585) (lf 12416360585)) (node (lf 581699) (lf 882810541734133802) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 8560280133385698639910) (lf 1876069) (lf 1876069)) (lf 3162407)) (node (node (lf 1466531) (lf 9150593966940080570422) (lf 1466531) (lf 1466531)) (node (lf 59929625469003) (lf 1004418178912763974) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584211047) (lf 891820485607211076) (lf 7584211047) (lf 7584211047)) (lf 3285391))) (node (node (node (lf 2483200005) (lf 1080971125838446656) (lf 2483200005) (lf 2483200005)) (node (lf 1369155863667154984) (lf 107764958093380) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 121510330785941) (lf 76973062094860) (lf 121510330785941) (lf 121510330785941)) (lf 8121131065)) (node (node (lf 9530605704) (lf 9150422815860589019164) (lf 9530605704) (lf 9530605704)) (node (lf 138001260044443) (lf 990896931314827284) (lf 138001260044443) (lf 138001260044443)) (node (lf 123709890978005) (lf 107756703318052) (lf 123709890978005) (lf 123709890978005)) (lf 8658067569)) (node (node (lf 12550627467) (lf 9298113868637915480104) (lf 12550627467) (lf 12550627467)) (node (lf 5839118407) (lf 14966161456) (lf 5839118407) (lf 5839118407)) (node (lf 7047274567) (lf 909834881834975280) (lf 7047274567) (lf 7047274567)) (lf 3244349)) (node (node (lf 1384489) (lf 1008911876090331200) (lf 1384489) (lf 1384489)) (node (lf 114912858300615) (lf 1004423677142073424) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722695761) (lf 8117477228414757322822) (lf 62129722695761) (lf 62129722695761)) (lf 3219847))) (node (node (node (lf 13355835527) (lf 1080977173353726030) (lf 13355835527) (lf 13355835527)) (node (lf 12685041813) (lf 945860934235734024) (lf 12685041813) (lf 12685041813)) (node (lf 1108007568553951430) (lf 7748524300655548481548) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8255135803)) (node (node (lf 14161240211) (lf 9150539909450900865052) (lf 14161240211) (lf 14161240211)) (node (lf 1548475) (lf 122608834625572) (lf 1548475) (lf 1548475)) (node (lf 778331) (lf 1044942872669356068) (lf 778331) (lf 778331)) (lf 17248952513)) (node (node (lf 121508719730843) (lf 7822257252446690033710) (lf 121508719730843) (lf 121508719730843)) (node (lf 663623) (lf 1098983324385181746) (lf 663623) (lf 663623)) (node (lf 8121098345) (lf 7231952437086679138354) (lf 8121098345) (lf 8121098345)) (lf 3260747)) (node (node (lf 31339370061833) (lf 9150666030031676768320) (lf 31339370061833) (lf 31339370061833)) (node (lf 6510223437) (lf 127558314983528) (lf 6510223437) (lf 6510223437)) (lf 7852679251) (lf 878307490923020316))) (node (node (node (lf 5033517067) (lf 1117010368419266646) (lf 5033517067) (lf 5033517067)) (node (lf 30239992635415) (lf 882810539720867852) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961242) (lf 747678905225494548) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 68726792364093)) (node (node (lf 14295408773) (lf 9150368779262130241576) (lf 14295408773) (lf 14295408773)) (node (lf 516151) (lf 860290894061338662) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 945847186716229670) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227925)) (node (node (lf 1237135) (lf 837769591349788726) (lf 1237135) (lf 1237135)) (node (lf 58829979639883) (lf 1004411581708681284) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742763) (lf 7305793462074738245692) (lf 7315742763) (lf 7315742763)) (lf 3375457)) (node (node (lf 10994736881380318601250) (lf 1008926169741606988) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 102158438020455122562727954) (lf 882780298319101960) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 68727597867093) (lf 1080971124227833896)))) (node (node (node (node (lf 1597575) (lf 963870386754863158) (lf 1597575) (lf 1597575)) (node (lf 96218744414351) (lf 9150566962934502342742) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158293) (lf 76969035464716) (lf 64327135158293) (lf 64327135158293)) (lf 16712130775)) (node (node (lf 1171595) (lf 9297915703657241051164) (lf 1171595) (lf 1171595)) (node (lf 16711622825) (lf 860290892853379092) (lf 16711622825) (lf 16711622825)) (node (lf 68725718605901) (lf 1044916484659019796) (lf 68725718605901) (lf 68725718605901)) (lf 2056439)) (node (node (lf 12349259912) (lf 9298023796645367906344) (lf 12349259912) (lf 12349259912)) (node (lf 1630403) (lf 105015306240048) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 7453313361573549899818) (lf 7047258149) (lf 7047258149)) (lf 3309867)) (node (node (lf 10773348921001831055364) (lf 8043645209526441345082) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535388872717) (lf 108864469827654) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449731119) (lf 909834884116725828) (lf 7449731119) (lf 7449731119)) (lf 3482023))) (node (node (node (lf 10000343173) (lf 113262784528460) (lf 10000343173) (lf 10000343173)) (node (lf 11289668611578869858322) (lf 122604673597448) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 134705007206597) (lf 7453313345080875483148) (lf 134705007206597) (lf 134705007206597)) (lf 136905775456441)) (node (node (lf 1204243) (lf 8265006121918684200988) (lf 1204243) (lf 1204243)) (node (lf 9224227824150619963546) (lf 105013293449236) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733455517) (lf 7248150564) (lf 121510733455517) (lf 121510733455517)) (lf 8658034753)) (node (node (lf 1286173) (lf 9150548923247225389096) (lf 1286173) (lf 1286173)) (node (lf 47834057990151) (lf 882810542271004722) (lf 47834057990151) (lf 47834057990151)) (node (lf 6912794663) (lf 107759387836464) (lf 6912794663) (lf 6912794663)) (lf 3408193)) (node (node (lf 57727112241189) (lf 7896161332227578953792) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092566125297862) (lf 1004423677276291154) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225898279995991999184976) (lf 1044943972449714246) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3473789))) (node (node (node (lf 7305658333200028598407) (lf 981901280086278228) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16443220153) (lf 1044957718224109576) (lf 16443220153) (lf 16443220153)) (node (lf 9076798001593970114710) (lf 8117477196528920117260) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980598971)) (node (node (lf 46731190509587) (lf 9298140883638609985564) (lf 46731190509587) (lf 46731190509587)) (node (lf 16980091067) (lf 115461539381284) (lf 16980091067) (lf 16980091067)) (node (lf 1827035) (lf 990902974870536228) (lf 1827035) (lf 1827035)) (lf 3219847)) (node (node (lf 846763051944411276) (lf 8265006131814288850990) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 7047012361) (lf 909832140437930040) (lf 7047012361) (lf 7047012361)) (node (lf 108807751488355205487820840) (lf 7453376416366379712562) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3408207)) (node (node (lf 101716168335497) (lf 1008919572671742028) (lf 101716168335497) (lf 101716168335497)) (node (lf 132506252353743) (lf 747672307484622856) (lf 132506252353743) (lf 132506252353743)) (lf 7718199347) (lf 981891931620196380))) (node (node (node (lf 13624254603) (lf 1117012567442522202) (lf 13624254603) (lf 13624254603)) (node (lf 9076653869361651826838) (lf 1004413776973873164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439131) (lf 1044916484390125588) (lf 121510733439131) (lf 121510733439131)) (lf 139105067049149)) (node (node (lf 5838921751) (lf 8264961092519480180776) (lf 5838921751) (lf 5838921751)) (node (lf 1564847) (lf 909832139229970470) (lf 1564847) (lf 1564847)) (node (lf 1876163) (lf 1098969576328527910) (lf 1876163) (lf 1876163)) (lf 3375389)) (node (node (lf 1826959) (lf 9150449851752004452406) (lf 1826959) (lf 1826959)) (node (lf 1053962173398212802) (lf 945863686705791044) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943787) (lf 882808888305942588) (lf 16040943787) (lf 16040943787)) (lf 3514795)) (node (node (lf 11745452171) (lf 1135030259721961548) (lf 11745452171) (lf 11745452171)) (node (lf 120410953375891) (lf 8560117987306438590472) (lf 120410953375891) (lf 120410953375891)) (lf 13724936101522781798484) (lf 837765199141748782))))) (node (node (node (node (node (lf 548869) (lf 927837191689322542) (lf 548869) (lf 548869)) (node (lf 12684976269) (lf 9150593980134220103758) (lf 12684976269) (lf 12684976269)) (node (lf 8929206034056095482002) (lf 8560172030501967134728) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16980582645)) (node (node (lf 1155085) (lf 1117024662070427760) (lf 1155085) (lf 1155085)) (node (lf 66524279136297) (lf 105012756578316) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029675162) (lf 7453367392674450538516) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1153060609606975676)) (node (node (lf 12282159251) (lf 8264979106917989695528) (lf 12282159251) (lf 12282159251)) (node (lf 96718788228421268019740704) (lf 1044940128051331110) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1892515) (lf 828753598149492774) (lf 1892515) (lf 1892515)) (lf 3490079)) (node (node (lf 1335331) (lf 1008906378532192310) (lf 1335331) (lf 1335331)) (node (lf 44535388921925) (lf 1044957722250641476) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129722712141) (lf 990895279363031100) (lf 62129722712141) (lf 62129722712141)) (lf 3342691))) (node (node (node (lf 7158066364012550996100) (lf 107215269232704) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35737416622121) (lf 9298276025712291807322) (lf 35737416622121) (lf 35737416622121)) (node (lf 5704818709) (lf 76973061996556) (lf 5704818709) (lf 5704818709)) (lf 16577781943)) (node (node (lf 11745222791) (lf 7084369465202851627036) (lf 11745222791) (lf 11745222791)) (node (lf 67623924949035) (lf 1004411578487455764) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555767837) (lf 936839987327189028) (lf 53332555767837) (lf 53332555767837)) (lf 2023647)) (node (node (lf 6107389979) (lf 1116985074618302504) (lf 6107389979) (lf 6107389979)) (node (lf 97926681115943859833552900) (lf 122608700391472) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 1044932977064558640) (lf 7852564517) (lf 7852564517)) (lf 3162419)) (node (node (lf 56628540203047) (lf 1008908577555447866) (lf 56628540203047) (lf 56628540203047)) (node (lf 59928551661581) (lf 1004423676739420234) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943823) (lf 945863681135755332) (lf 16040943823) (lf 16040943823)) (lf 3277173))) (node (node (node (lf 1105927) (lf 123156241842252) (lf 1105927) (lf 1105927)) (node (lf 12550824083) (lf 860288693024784392) (lf 12550824083) (lf 12550824083)) (node (lf 990909030104334484) (lf 7453367388276404027404) (lf 990909030104334484) (lf 990909030104334484)) (lf 9445854497302812360888)) (node (node (lf 10134659219) (lf 981870486714155036) (lf 10134659219) (lf 10134659219)) (node (lf 68723570860061) (lf 12818186276) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232520916) (lf 891813885987192868) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 17249050865)) (node (node (lf 51131384569869) (lf 9298167911833444024360) (lf 51131384569869) (lf 51131384569869)) (node (lf 1035941177349128326) (lf 945860937054306354) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911047) (lf 936859778536783920) (lf 16040911047) (lf 16040911047)) (lf 3547567)) (node (node (lf 57727112241161) (lf 9298113881832055013440) (lf 57727112241161) (lf 57727112241161)) (node (lf 1712209) (lf 1099000918718709842) (lf 1712209) (lf 1712209)) (node (lf 1153054011731804368) (lf 1098989367538319434) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3441023))) (node (node (node (lf 1122437) (lf 1117009268907638868) (lf 1122437) (lf 1122437)) (node (lf 1098981675520901268) (lf 105012755988492) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 991319) (lf 8560280119092047478796) (lf 991319) (lf 991319)) (lf 16846119099)) (node (node (lf 10537312403) (lf 6715398561528040243240) (lf 10537312403) (lf 10537312403)) (node (lf 1548445) (lf 14966161444) (lf 1548445) (lf 1548445)) (node (lf 141302345474257) (lf 120953527566372) (lf 141302345474257) (lf 141302345474257)) (lf 3293449)) (node (node (lf 270351) (lf 1080959575597350958) (lf 270351) (lf 270351)) (node (lf 565257) (lf 105015709368376) (lf 565257) (lf 565257)) (node (lf 9150666052579048063144) (lf 7453367412465659838520) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3293523)) (node (node (lf 127555698237606) (lf 1008922871206674508) (lf 127555698237606) (lf 127555698237606)) (node (lf 1728595) (lf 990866690986508296) (lf 1728595) (lf 1728595)) (lf 16577880243) (lf 878307491728326696)))) (node (node (node (node (lf 1106053) (lf 981880387217866798) (lf 1106053) (lf 1106053)) (node (lf 12617859212) (lf 8265123246295321624660) (lf 12617859212) (lf 12617859212)) (node (lf 7852433491) (lf 8560199052099731406856) (lf 7852433491) (lf 7852433491)) (lf 16980549861)) (node (node (lf 9887797112474035109892) (lf 6862945485923151052828) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16711622839) (lf 122605478903828) (lf 16711622839) (lf 16711622839)) (node (lf 53332555817045) (lf 9002893894868871446548) (lf 53332555817045) (lf 53332555817045)) (lf 1153060609204125884)) (node (node (lf 14429905047) (lf 864783492532666408) (lf 14429905047) (lf 14429905047)) (node (lf 140750441922744) (lf 1098983323579875366) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990851) (lf 8560181054193896308774) (lf 1990851) (lf 1990851)) (lf 3260709)) (node (node (lf 417827) (lf 8265105215404137693238) (lf 417827) (lf 417827)) (node (lf 51132458688581) (lf 1099000917779185732) (lf 51132458688581) (lf 51132458688581)) (node (lf 13429734148749317144652) (lf 7748524331441874059332) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3260781))) (node (node (node (lf 1409392645) (lf 981891934036115520) (lf 1409392645) (lf 1409392645)) (node (lf 1369129474381430824) (lf 105013293342740) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 64327135043605) (lf 882782497342357516) (lf 64327135043605) (lf 64327135043605)) (lf 70926621122617)) (node (node (lf 14026924173) (lf 7084387479601361141788) (lf 14026924173) (lf 14026924173)) (node (lf 103916399648923) (lf 1004417076045676564) (lf 103916399648923) (lf 103916399648923)) (node (lf 51132995575837) (lf 1098969576328445988) (lf 51132995575837) (lf 51132995575837)) (lf 9445859000902036996286)) (node (node (lf 14698127515) (lf 8265096200508301541416) (lf 14698127515) (lf 14698127515)) (node (lf 1026937276495052932) (lf 122610311200816) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547845) (lf 1044936275599491120) (lf 16443547845) (lf 16443547845)) (lf 3277113)) (node (node (lf 8486285992611741450374) (lf 9298276008120105762874) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535523139655) (lf 1098989372571549770) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040714415) (lf 9003002007648207601732) (lf 16040714415) (lf 16040714415)) (lf 3424633))) (node (node (node (lf 11208302727) (lf 954876383787122766) (lf 11208302727) (lf 11208302727)) (node (lf 12685090995) (lf 891817738707189768) (lf 12685090995) (lf 12685090995)) (node (lf 1761367) (lf 882782500026875916) (lf 1761367) (lf 1761367)) (lf 1153058410180968632)) (node (node (lf 12013723795) (lf 9150512887853136592924) (lf 12013723795) (lf 12013723795)) (node (lf 1423205656064114716) (lf 107764957872164) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1135028616763703452) (lf 909834881834975268) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 17249018081)) (node (node (lf 85837127663781805736280076) (lf 7822239238048180518958) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 581701) (lf 1044957721042681906) (lf 581701) (lf 581701)) (node (lf 15503777959) (lf 1044950569250865200) (lf 15503777959) (lf 15503777959)) (lf 3293509)) (node (node (lf 31338833158153) (lf 8855446067257749012544) (lf 31338833158153) (lf 31338833158153)) (node (lf 6510223439) (lf 1098999268176199772) (lf 6510223439) (lf 6510223439)) (node (lf 1153054011731804368) (lf 1044950569519480914) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 107215269134371))) (node (node (node (lf 2885787659) (lf 1008923977362178134) (lf 2885787659) (lf 2885787659)) (node (lf 1499191) (lf 860285394758287372) (lf 1499191) (lf 1499191)) (node (lf 991329) (lf 81367081975828) (lf 991329) (lf 991329)) (lf 68727329366109)) (node (node (lf 1286293) (lf 7822203205952626606120) (lf 1286293) (lf 1286293)) (node (lf 1564735) (lf 105014500917286) (lf 1564735) (lf 1564735)) (node (lf 140752589668560) (lf 828753594659766310) (lf 140752589668560) (lf 140752589668560)) (lf 3293453)) (node (node (lf 1269903) (lf 9298113871936450363438) (lf 1269903) (lf 1269903)) (node (lf 860169) (lf 1044940129527726140) (lf 860169) (lf 860169)) (node (lf 1117024664621449384) (lf 8560181064089500958776) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3473755)) (node (node (lf 1400875) (lf 981902372551442508) (lf 1400875) (lf 1400875)) (node (lf 63228026216531) (lf 8117315064743311228936) (lf 63228026216531) (lf 63228026216531)) (lf 9224480056519836713138) (lf 981877088682983464)))) (node (node (node (node (lf 1138823) (lf 1116988376039227438) (lf 1138823) (lf 1138823)) (node (lf 26941189349415) (lf 9298167936022699835476) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132995624981) (lf 7453151215494289850380) (lf 51132995624981) (lf 51132995624981)) (lf 7986667575)) (node (node (lf 1155205) (lf 8264898035527627112476) (lf 1155205) (lf 1155205)) (node (lf 1581241) (lf 860285395295158292) (lf 1581241) (lf 1581241)) (node (lf 51133398294605) (lf 8117513229723985657876) (lf 51133398294605) (lf 51133398294605)) (lf 2105583)) (node (node (lf 101165137297544) (lf 8265006128515753967656) (lf 101165137297544) (lf 101165137297544)) (node (lf 614467) (lf 1004411579963850794) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 1044926380263669798) (lf 7315726437) (lf 7315726437)) (lf 3309863)) (node (node (lf 1315073083908046852) (lf 864793388137316410) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 51132458688525) (lf 1004423676470984774) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211023) (lf 7674755369545411149892) (lf 7584211023) (lf 7584211023)) (lf 3375473))) (node (node (node (lf 4630683653) (lf 1116999922857476160) (lf 4630683653) (lf 4630683653)) (node (lf 1466419) (lf 1004379691844468744) (lf 1466419) (lf 1466419)) (node (lf 134704470319301) (lf 7231925394598193938444) (lf 134704470319301) (lf 134704470319301)) (lf 8121032761)) (node (node (lf 13959807116) (lf 9297996768450533867548) (lf 13959807116) (lf 13959807116)) (node (lf 7010609527555859234970) (lf 1004423673115541524) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103322218715) (lf 114354578391076) (lf 139103322218715) (lf 139103322218715)) (lf 8658067553)) (node (node (lf 14698111115) (lf 8043744278822639026216) (lf 14698111115) (lf 14698111115)) (node (lf 6912860231) (lf 134153237332016) (lf 6912860231) (lf 6912860231)) (node (lf 7047274535) (lf 936856480001851440) (lf 7047274535) (lf 7047274535)) (lf 3277117)) (node (node (lf 26940786663461) (lf 1080969471202000960) (lf 26940786663461) (lf 26940786663461)) (node (lf 131405666967755) (lf 1044949475577888848) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129722695729) (lf 909835983628353606) (lf 62129722695729) (lf 62129722695729)) (lf 3375485))) (node (node (node (lf 11208417415) (lf 1135020368882270286) (lf 11208417415) (lf 11208417415)) (node (lf 16443220147) (lf 1004418174752014344) (lf 16443220147) (lf 16443220147)) (node (lf 999917328870719638) (lf 891789699281633292) (lf 999917328870719638) (lf 999917328870719638)) (lf 16980599027)) (node (node (lf 14161436819) (lf 9298113862040845713436) (lf 14161436819) (lf 14161436819)) (node (lf 12685107357) (lf 111063492804644) (lf 12685107357) (lf 12685107357)) (node (lf 778327) (lf 107759387836452) (lf 778327) (lf 778327)) (lf 17248821441)) (node (node (lf 121506572181645) (lf 8855274920576303972398) (lf 121506572181645) (lf 121506572181645)) (node (lf 7047094343) (lf 860290895269298232) (lf 7047094343) (lf 7047094343)) (node (lf 66528037642281) (lf 7305793456577180106802) (lf 66528037642281) (lf 66528037642281)) (lf 3293515)) (node (node (lf 57728186064937) (lf 9298276011418640646208) (lf 57728186064937) (lf 57728186064937)) (node (lf 7583965261) (lf 1099005865245966440) (lf 7583965261) (lf 7583965261)) (lf 7852679219) (lf 107212853313564))) (node (node (node (lf 9597722763) (lf 1135024766928781398) (lf 9597722763) (lf 9597722763)) (node (lf 7010591510958326464662) (lf 1004410478438940684) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357895706) (lf 8560036929110215540756) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 114852675792889672658419804)) (node (node (lf 1745045) (lf 6863008542915004121128) (lf 1745045) (lf 1745045)) (node (lf 1581247) (lf 882810541465698342) (lf 1581247) (lf 1581247)) (node (lf 1892581) (lf 990883183661023270) (lf 1892581) (lf 1892581)) (lf 3277077)) (node (node (lf 1564823) (lf 7822257256844736544822) (lf 1564823) (lf 1564823)) (node (lf 99740291179273090748661770) (lf 909834889686761540) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960491) (lf 7453367414664683094076) (lf 7449960491) (lf 7449960491)) (lf 3408225)) (node (node (lf 10994736874783047434250) (lf 1117012562409111628) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 120410953392339) (lf 990866690986606600) (lf 120410953392339) (lf 120410953392339)) (lf 112434676557187077582389332) (lf 1116985077504344104)))) (node (node (node (node (lf 1204363) (lf 878307492936286266) (lf 1204363) (lf 1204363)) (node (lf 855780147877691534) (lf 8855446079352376918102) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6241820741) (lf 882782497342259212) (lf 6241820741) (lf 6241820741)) (lf 16712130743)) (node (node (lf 1171591) (lf 6862972507520915324956) (lf 1171591) (lf 1171591)) (node (lf 2039993) (lf 1004406080929234964) (lf 2039993) (lf 2039993)) (node (lf 51133398229021) (lf 91262686642212) (lf 51133398229021) (lf 51133398229021)) (lf 2056431)) (node (node (lf 12349243528) (lf 954855485617045544) (lf 12349243528) (lf 12349243528)) (node (lf 1663171) (lf 105015708942384) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 7674674290458467172394) (lf 7852630117) (lf 7852630117)) (lf 3326251)) (node (node (lf 1315106069256880132) (lf 8265006138411358617658) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 59929625501773) (lf 122608834936902) (lf 59929625501773) (lf 59929625501773)) (node (lf 16175194347) (lf 9002920942854914785348) (lf 16175194347) (lf 16175194347)) (lf 3506545))) (node (node (node (lf 13221568645) (lf 116553870311459) (lf 13221568645) (lf 13221568645)) (node (lf 11289920815357227327522) (lf 860278797419986952) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 121510330671253) (lf 7674674273965792755724) (lf 121510330671253) (lf 121510330671253)) (lf 141303956283625)) (node (node (lf 3422724115) (lf 8855301932278463594524) (lf 3422724115) (lf 3422724115)) (node (lf 9224227823600260169882) (lf 1098983322371915796) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103322218709) (lf 134148203610148) (lf 139103322218709) (lf 139103322218709)) (lf 8657969249)) (node (node (lf 33537319477269) (lf 9298122875837170237480) (lf 33537319477269) (lf 33537319477269)) (node (lf 118211393151111) (lf 1004410480989077554) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040927463) (lf 1098986069003108400) (lf 16040927463) (lf 16040927463)) (lf 3440961)) (node (node (lf 31339370061863) (lf 8043735284817523802176) (lf 31339370061863) (lf 31339370061863)) (node (lf 8191291231262545068174) (lf 1044950575089516626) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279995991999184944) (lf 936859780415881290) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3506557))) (node (node (node (lf 1122313) (lf 1008922875703066708) (lf 1122313) (lf 1122313)) (node (lf 16443187349) (lf 122604674187272) (lf 16443187349) (lf 16443187349)) (node (lf 6510272597) (lf 909804097791148044) (lf 6510272597) (lf 6510272597)) (lf 16846315739)) (node (node (lf 1243008891726479364) (lf 9150593952646429409308) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 139100906021021) (lf 120959097602084) (lf 139100906021021) (lf 139100906021021)) (node (lf 1827031) (lf 1044946171204288548) (lf 1827031) (lf 1827031)) (lf 3285391)) (node (node (lf 990878240020267148) (lf 9150449847353957941294) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 663621) (lf 936853738202202168) (lf 663621) (lf 663621)) (node (lf 136905372803303) (lf 7748524321546269409330) (lf 136905372803303) (lf 136905372803303)) (lf 3457359)) (node (node (lf 128105521160359) (lf 1080977167783411788) (lf 128105521160359) (lf 128105521160359)) (node (lf 15101206735) (lf 74770012209160) (lf 15101206735) (lf 15101206735)) (lf 16577896691) (lf 783718705078321192))) (node (node (node (lf 13624270987) (lf 1135026965952036954) (lf 13624270987) (lf 13624270987)) (node (lf 9076653868811560468630) (lf 945860934504169484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139083) (lf 1098959680723877908) (lf 138003542139083) (lf 138003542139083)) (lf 141304224719069)) (node (node (lf 1237139) (lf 8855256902879259574312) (lf 1237139) (lf 1237139)) (node (lf 1581121) (lf 1004413778718703654) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 7231952430489609371686) (lf 1876131) (lf 1876131)) (lf 3391773)) (node (node (lf 999903581216882830) (lf 9298023804341949300790) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 981897982089117834) (lf 1004418178778546244) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846250187) (lf 9002893916859104002108) (lf 16846250187) (lf 16846250187)) (lf 3539297)) (node (node (lf 15772016811) (lf 1117024657037197388) (lf 15772016811) (lf 15772016811)) (node (lf 8929206034056162730178) (lf 7231970428395444469768) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 136905641320661) (lf 864786796906020910))))) (node (node (node (node (node (lf 90119) (lf 954858789453594670) (lf 90119) (lf 90119)) (node (lf 12617859212) (lf 9150666037728258162766) (lf 12617859212) (lf 12617859212)) (node (lf 1744981) (lf 7453376393276635529224) (lf 1744981) (lf 1744981)) (lf 136905641205973)) (node (node (lf 42333143932939) (lf 1135043458626453624) (lf 42333143932939) (lf 42333143932939)) (node (lf 66524816023593) (lf 122604942622732) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029609626) (lf 7748515297854340235284) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 9445872513900345000124)) (node (node (lf 14429642899) (lf 8855274917277769089064) (lf 14429642899) (lf 14429642899)) (node (lf 106115624304824) (lf 1044926379995160614) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990891) (lf 7453367402570055188518) (lf 1990891) (lf 1990891)) (lf 3178789)) (node (node (lf 303139) (lf 1116992771199696950) (lf 303139) (lf 303139)) (node (lf 51132727140427) (lf 107764958199876) (lf 51132727140427) (lf 51132727140427)) (node (lf 62129722662989) (lf 9003002003250161090620) (lf 62129722662989) (lf 62129722662989)) (lf 3211625))) (node (node (node (lf 872488965) (lf 927848738507571264) (lf 872488965) (lf 872488965)) (node (lf 62125695688745) (lf 9150666047623862812768) (lf 62125695688745) (lf 62125695688745)) (node (lf 7852433429) (lf 747674507178983436) (lf 7852433429) (lf 7852433429)) (lf 16577650871)) (node (node (lf 13892706439) (lf 819740899189112860) (lf 13892706439) (lf 13892706439)) (node (lf 94905178124558541550665754) (lf 909832138022010900) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057741) (lf 990883183660941348) (lf 68725987057741) (lf 68725987057741)) (lf 2023615)) (node (node (lf 10537361555) (lf 7896134297435675148328) (lf 10537361555) (lf 10537361555)) (node (lf 125358554259650) (lf 122609103093808) (lf 125358554259650) (lf 125358554259650)) (node (lf 6778560549) (lf 882806686598234160) (lf 6778560549) (lf 6778560549)) (lf 3227955)) (node (node (lf 88858040197222780681601030) (lf 9150539925943575281722) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59929625468941) (lf 1044957722653294666) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943791) (lf 9002956971651933814852) (lf 16040943791) (lf 16040943791)) (lf 3309941))) (node (node (node (lf 2617319431) (lf 131954482479180) (lf 2617319431) (lf 2617319431)) (node (lf 16308920467) (lf 860290892048072712) (lf 16308920467) (lf 16308920467)) (node (lf 1098999269653364884) (lf 7674728317161321299980) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1153058410315284664)) (node (node (lf 10403094675) (lf 1008892084881031196) (lf 10403094675) (lf 10403094675)) (node (lf 68723839311901) (lf 105015306240036) (lf 68723839311901) (lf 68723839311901)) (node (lf 1008927827197329564) (lf 936849882931986468) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 17249050849)) (node (node (lf 85835946946058649289785356) (lf 9150666016837537234984) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1035945575395639430) (lf 990896933328093234) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 111057922768944) (lf 16040911015) (lf 16040911015)) (lf 3178821)) (node (node (lf 31339370061861) (lf 8265105220901695832128) (lf 31339370061861) (lf 31339370061861)) (node (lf 5436465229) (lf 1044956072647655516) (lf 5436465229) (lf 5436465229)) (node (lf 140753663541480) (lf 8560235120479169036368) (lf 140753663541480) (lf 140753663541480)) (lf 3473791))) (node (node (node (lf 11342520453) (lf 1135023667417153620) (lf 11342520453) (lf 11342520453)) (node (lf 134152768077972) (lf 860278797688422412) (lf 134152768077972) (lf 134152768077972)) (node (lf 794709) (lf 990868891083964428) (lf 794709) (lf 794709)) (lf 9298289549712696230074)) (node (node (lf 1220755) (lf 6862972514117985091624) (lf 1220755) (lf 1220755)) (node (lf 2072765) (lf 134153237332004) (lf 2072765) (lf 2072765)) (node (lf 123709958095056) (lf 127550597431332) (lf 123709958095056) (lf 123709958095056)) (lf 3178765)) (node (node (lf 221199) (lf 8265096203806836424750) (lf 221199) (lf 221199)) (node (lf 7046995977) (lf 1098983324787834936) (lf 7046995977) (lf 7046995977)) (node (lf 1080992019110461608) (lf 7674728341350577111096) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3342675)) (node (node (lf 127554691580040) (lf 1080980466318344268) (lf 127554691580040) (lf 127554691580040)) (node (lf 50033618231379) (lf 1044909887320260616) (lf 50033618231379) (lf 50033618231379)) (lf 16846315731) (lf 92369916100648)))) (node (node (node (node (lf 1138821) (lf 1008901984982138926) (lf 1138821) (lf 1138821)) (node (lf 12617859212) (lf 9150566961834990714964) (lf 12617859212) (lf 12617859212)) (node (lf 5704933397) (lf 8560235080896750436360) (lf 5704933397) (lf 5704933397)) (lf 16980549845)) (node (node (lf 10537246859) (lf 7084306414808068325404) (lf 10537246859) (lf 10537246859)) (node (lf 12953526455) (lf 860278798225293332) (lf 12953526455) (lf 12953526455)) (node (lf 53332555817037) (lf 909808495837659156) (lf 53332555817037) (lf 53332555817037)) (lf 115457138689183988937637950)) (node (node (lf 10134659209) (lf 7600923341861002149928) (lf 10134659209) (lf 10134659209)) (node (lf 1597507) (lf 860285396771553322) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 8560199068592405823526) (lf 1990819) (lf 1990819)) (lf 3309861)) (node (node (lf 1368227) (lf 9150548930943806783542) (lf 1368227) (lf 1368227)) (node (lf 59928551710789) (lf 1004413780866187334) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788191944845590604) (lf 8117459212916736180292) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3309933))) (node (node (node (lf 2483134469) (lf 1008913531800387648) (lf 2483134469) (lf 2483134469)) (node (lf 11216124835161333678120) (lf 12818571300) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 121510330785989) (lf 909804095509233676) (lf 121510330785989) (lf 121510330785989)) (lf 8121131113)) (node (node (lf 14026924169) (lf 7822257242551085383708) (lf 14026924169) (lf 14026924169)) (node (lf 103916399583387) (lf 945860935041040404) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718556701) (lf 97859890708516) (lf 68725718556701) (lf 68725718556701)) (lf 2105473)) (node (node (lf 12550627475) (lf 8855392010868080934952) (lf 12550627475) (lf 12550627475)) (node (lf 1026937276495052932) (lf 127556167467056) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 134155989721284) (lf 1098979471933243440) (lf 134155989721284) (lf 134155989721284)) (lf 3359035)) (node (node (lf 8486322021408760414342) (lf 927847081589702720) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100949364644900102929465358) (lf 1099000918181838922) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8855513644349823500462) (lf 1044942872938086468) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3449251))) (node (node (node (lf 13355786375) (lf 963883583041880142) (lf 13355786375) (lf 13355786375)) (node (lf 12416606357) (lf 1004411577682149384) (lf 12416606357) (lf 12416606357)) (node (lf 5839151175) (lf 9002893890470824935436) (lf 5839151175) (lf 5839151175)) (lf 8389615707)) (node (node (lf 14161207443) (lf 8043735265026314502172) (lf 14161207443) (lf 14161207443)) (node (lf 1423205656265465884) (lf 122608700391460) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1135030266232471708) (lf 936856480001851428) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 17249018049)) (node (node (lf 85837127663780156267462668) (lf 8855256906177794457646) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 7047012421) (lf 105015306715186) (lf 7047012421) (lf 7047012421)) (node (lf 9076870068535266164902) (lf 1044956066809086000) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342661)) (node (node (lf 57728185999397) (lf 9150593972437638709312) (lf 57728185999397) (lf 57728185999397)) (node (lf 7583965263) (lf 1099000919389798492) (lf 7583965263) (lf 7583965263)) (node (lf 140753663492304) (lf 1044956067077619804) (lf 140753663492304) (lf 140753663492304)) (lf 756694358065217564))) (node (node (node (lf 5033271307) (lf 1080981571400237142) (lf 5033271307) (lf 5033271307)) (node (lf 31339772796967) (lf 860288693293219852) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 801722100888141844) (lf 1794139) (lf 1794139)) (lf 68727329366077)) (node (node (lf 14295474325) (lf 7895990182247599030312) (lf 14295474325) (lf 14295474325)) (node (lf 532543) (lf 860285396503117862) (lf 532543) (lf 532543)) (node (lf 942181) (lf 882796790993518630) (lf 942181) (lf 942181)) (lf 3326221)) (node (node (lf 1564827) (lf 8855446057362144362542) (lf 1564827) (lf 1564827)) (node (lf 1663051) (lf 1098983325056270396) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 909828287046959160) (lf 1925227) (lf 1925227)) (lf 3490139)) (node (node (lf 32438747488267) (lf 1008923970718318668) (lf 32438747488267) (lf 32438747488267)) (node (lf 50033618214931) (lf 8560036922513145774088) (lf 50033618214931) (lf 50033618214931)) (lf 2007157) (lf 1008898686447255592)))) (node (node (node (node (lf 1204359) (lf 1135002774548742190) (lf 1204359) (lf 1204359)) (node (lf 25841409253391) (lf 9150666041026793046100) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135158341) (lf 666609717912698892) (lf 64327135158341) (lf 64327135158341)) (lf 16712130803)) (node (node (lf 1286285) (lf 8855193845887406506012) (lf 1286285) (lf 1286285)) (node (lf 16711688377) (lf 1004400583371014164) (lf 16711688377) (lf 16711688377)) (node (lf 68725718605909) (lf 945837292856688660) (lf 68725718605909) (lf 68725718605909)) (lf 2105567)) (node (node (lf 10067542152) (lf 8855301938875533361192) (lf 10067542152) (lf 10067542152)) (node (lf 680003) (lf 1044940128319766570) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 9003056034351061729318) (lf 7852597349) (lf 7852597349)) (lf 3162411)) (node (node (lf 1315106069458231330) (lf 7600923351756606799930) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 59928551710733) (lf 1044943978019749958) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584210991) (lf 7748542345840383574084) (lf 7584210991) (lf 7584210991)) (lf 3408241))) (node (node (node (lf 4630814725) (lf 1135012667535679552) (lf 4630814725) (lf 4630814725)) (node (lf 32439284424723) (lf 860268901815189512) (lf 32439284424723) (lf 32439284424723)) (node (lf 117112149942421) (lf 7305712370893166362636) (lf 117112149942421) (lf 117112149942421)) (lf 113643749955258445950943288)) (node (node (lf 13959807112) (lf 864776895462899740) (lf 13959807112) (lf 13959807112)) (node (lf 9224227824150620029098) (lf 1044940126843371540) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709890977949) (lf 120952453464100) (lf 123709890977949) (lf 123709890977949)) (lf 8658067521)) (node (node (lf 14698373275) (lf 8265105207707556298792) (lf 14698373275) (lf 14698373275)) (node (lf 5302181895) (lf 860288695843356722) (lf 5302181895) (lf 5302181895)) (node (lf 7449927719) (lf 990899676335603760) (lf 7449927719) (lf 7449927719)) (lf 3350935)) (node (node (lf 31338833174565) (lf 1116998268757835840) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912858300559) (lf 1044957723055947856) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722499121) (lf 8560226107782356140102) (lf 62129722499121) (lf 62129722499121)) (lf 3391869))) (node (node (node (lf 13355901063) (lf 963886879429279828) (lf 13355901063) (lf 13355901063)) (node (lf 16443138197) (lf 1004423672310235144) (lf 16443138197) (lf 16443138197)) (node (lf 1108007568553951382) (lf 7674755338759085572108) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16980599019)) (node (node (lf 7748434236364146507923) (lf 8265105201110486532124) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091067) (lf 122609103093796) (lf 16980091067) (lf 16980091067)) (node (lf 778319) (lf 1044943972181000228) (lf 778319) (lf 778319)) (lf 9482761497348356702400)) (node (node (lf 121508719730837) (lf 864786791067549742) (lf 121508719730837) (lf 121508719730837)) (node (lf 860231) (lf 882810542673657912) (lf 860231) (lf 860231)) (node (lf 7584161833) (lf 7748515314347014651954) (lf 7584161833) (lf 7584161833)) (lf 3391821)) (node (node (lf 57727649128457) (lf 954876376337989708) (lf 57727649128457) (lf 57727649128457)) (node (lf 62128917192781) (lf 1099005867393450088) (lf 62128917192781) (lf 62128917192781)) (lf 7986896947) (lf 954870333855924252))) (node (node (node (lf 10403029131) (lf 1008926176385433690) (lf 10403029131) (lf 10403029131)) (node (lf 9076653869361651925158) (lf 1004411577950584844) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439179) (lf 828743699055116308) (lf 121510733439179) (lf 121510733439179)) (lf 114852675792889672658288700)) (node (node (lf 10537312389) (lf 819747496258879528) (lf 10537312389) (lf 10537312389)) (node (lf 1564859) (lf 1004410480183771174) (lf 1564859) (lf 1564859)) (node (lf 1925349) (lf 1044926379994775590) (lf 1925349) (lf 1925349)) (lf 3293461)) (node (node (lf 1826967) (lf 864791189114060854) (lf 1826967) (lf 1826967)) (node (lf 99740291233316286277107722) (lf 1004413780731969604) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7181262891) (lf 8117450201319434911804) (lf 7181262891) (lf 7181262891)) (lf 3473761)) (node (node (lf 10994736881380117200906) (lf 1135026961187029068) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 118211795902611) (lf 1044909887320358920) (lf 118211795902611) (lf 118211795902611)) (lf 13724936103172250681444) (lf 1134999476013858856)))) (node (node (node (node (lf 1335435) (lf 954870335869190202) (lf 1335435) (lf 1335435)) (node (lf 1071961176664260774) (lf 9298167937122211463254) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7852499029) (lf 909804095509135372) (lf 7852499029) (lf 7852499029)) (lf 16577880279)) (node (node (lf 1433743) (lf 7084333436405832597532) (lf 1433743) (lf 1433743)) (node (lf 16711688377) (lf 882810540257738772) (lf 16711688377) (lf 16711688377)) (node (lf 68725718605853) (lf 828753594659684388) (lf 68725718605853) (lf 68725718605853)) (lf 2056415)) (node (node (lf 1269787) (lf 963862685006004264) (lf 1269787) (lf 1269787)) (node (lf 1728707) (lf 105015977410608) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 8560226092389193351210) (lf 7315693637) (lf 7315693637)) (lf 3244337)) (node (node (lf 1368103) (lf 8855301948771138011194) (lf 1368103) (lf 1368103)) (node (lf 59928820162573) (lf 1099000917913403462) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194343) (lf 8560226106682844512324) (lf 16175194343) (lf 16175194343)) (lf 3539313))) (node (node (node (lf 10000375941) (lf 116561319460940) (lf 10000375941) (lf 10000375941)) (node (lf 11289920813158002606098) (lf 1004393985495842824) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 134705007206549) (lf 828739304498331660) (lf 134705007206549) (lf 134705007206549)) (lf 136905641238713)) (node (node (lf 5570207763) (lf 9150449837458353291292) (lf 5570207763) (lf 5570207763)) (node (lf 1548349) (lf 1099000914557960212) (lf 1548349) (lf 1548349)) (node (lf 123709890928797) (lf 882803388063301668) (lf 123709890928797) (lf 123709890928797)) (lf 8657969217)) (node (node (lf 33537050976269) (lf 9150566937645734903848) (lf 33537050976269) (lf 33537050976269)) (node (lf 127008023044231) (lf 891817741525762098) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577798375) (lf 909835981346619440) (lf 16577798375) (lf 16577798375)) (lf 3473729)) (node (node (lf 26940786663433) (lf 8265096213702441074752) (lf 26940786663433) (lf 26940786663433)) (node (lf 8781650092566125297806) (lf 1044957723190165586) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111225898279995991998988336) (lf 945866979670638666) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3539325))) (node (node (node (lf 1188972292462395396) (lf 1008922877850550356) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 16443220117) (lf 1098983321566609416) (lf 16443220117) (lf 16443220117)) (node (lf 712789) (lf 9002920912068589207564) (lf 712789) (lf 712789)) (lf 16846315707)) (node (node (lf 1243039678052057092) (lf 9298167905236374257692) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1581245) (lf 122610311200804) (lf 1581245) (lf 1581245)) (node (lf 1827023) (lf 111057922768932) (lf 1827023) (lf 1827023)) (lf 3293443)) (node (node (lf 990895282651873428) (lf 9298023799943902789678) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 7047094341) (lf 945860937456959544) (lf 7047094341) (lf 7047094341)) (node (lf 136905372803301) (lf 9002902918560800620594) (lf 136905372803301) (lf 136905372803301)) (lf 3490127)) (node (node (lf 128104447402121) (lf 1117005965339246668) (lf 128104447402121) (lf 128104447402121)) (node (lf 16174948559) (lf 828737101985251336) (lf 16174948559) (lf 16174948559)) (lf 16846332147) (lf 878297596123529256))) (node (node (node (lf 11476885643) (lf 1117015863829921888) (lf 11476885643) (lf 11476885643)) (node (lf 1515577) (lf 990896930777956364) (lf 1515577) (lf 1515577)) (node (lf 121510733373595) (lf 7231925398996240449556) (lf 121510733373595) (lf 121510733373595)) (lf 141304224522429)) (node (node (lf 1237127) (lf 9297978760649094119464) (lf 1237127) (lf 1237127)) (node (lf 35738222010417) (lf 936853736994242598) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925351) (lf 7305739406784581795878) (lf 1925351) (lf 1925351)) (lf 3490077)) (node (node (lf 4362346525) (lf 927841584031563830) (lf 4362346525) (lf 4362346525)) (node (lf 1053955576127045770) (lf 990899682979577924) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846250155) (lf 8560181066288524214332) (lf 16846250155) (lf 16846250155)) (lf 3162467)) (node (node (lf 12550758539) (lf 1135043453861691468) (lf 12550758539) (lf 12550758539)) (node (lf 8043744303020015894674) (lf 8117414143935113560072) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16712114419) (lf 878307492130979886))))))
set_option maxRecDepth 524288 in
private def p19690 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdd618a8374832f061c0cb41f1831607c2120c18d048108f60c6823c8e8b0bbc6e8430185de0c02192c31106490fc618b83f088eb134c23a43af89ae0eba3a1c7450e8505a63bd81688dff1dec37f475f8ef61d7a39bc77b0edd1c4639b87108ddf1cdc377472b8e6e1caa005c77100151bb63b886ec8ecb1dc43b247998f361e623aec79b0eb91da63d787688f4b1ee43db476b8f721daa3abc7b90ead1cc63dc87308f031f0c3c046df8f861b7a3acc7c30eb11cbe3e1872e8f271e4c3d247358f261cd2396c7930e591cce3d587328e3f1eac38f46e98f561ba23bfc7b10efd1b663d886d88ec31ec43b0468f8f8e1a3a3c2c7c90d1d1e0e3e2868e8f031f0434744f38f0213ca3bfc77f09e51c163c284f28e071e0c27941698e0a05a236fc70302d1002e36f800a8db31b640054e61808610f419742a785e20a9a154c2f1055111ce269847288a3135422843b189ae0ec21bbc31506ed0fce18b83f2992b109464a42b785ee0ada196c319065938ee0c78e3a9ba70c646e94e3189ba38c271cc2f71c7138f618f8e3c9c5715dc7154d4b863a352a6b7c5eb1add382e18e8e0a9be70c446f94e5f8a420672700c04f1c01351618e8d4486570c641954ded863237b210fc2fb043d0f0e26f83c28903136c240432986320ca2197c319065d0c9e18c832687070c741c1437d863a0df21bdc31d06f50ef626f83bc8777137c1dd43c189be0f0213bc2f904ed09ee17c827a84fb0be413e42bd85ee0af215ac2f7056906be0c781ae8357063c0d541b1831e06c2202c31f08090ffe18f83fe8353063c0d4434786360d1a22dc4dd08b5116626e845888af137422b427585f209d213cc2f904f1092e0c9824a84070644101434986360d221a2c31b06890d0618d834086870c6c1a1437f863a0dfa1c0c31d0701100e18f840288a71374229445589ba1152184c2f5061113a626c84e88913136c244448589b61212241c4db0905121e26d848689cf136427344eb89b213aa72bc31b1cad39561498e5487fb0c7c1fe4def89ba37ba6edc0411bb51e1e02187869cbb1e842fc4221835206bc2a382209bc7378c11f4e5b8bf21d343d34e598dee1e9a72bc0590a9a0d22051c0a50146009272ac2f90c3a040413c4e53897a13a2728c40d084e108c6434401863e10026f3c2fb013e379a727c17f05823936090814a9c9704d404d817c9c9306043be814b0e031d1438042b78cb60ada196c03d0659391e2a185688b3f167c2ce85109c8b0be408082748f5b1ebc3d64c5f871e0e9462f4c8d991a103c6d344018bd61002721c31f06321122720c6c50d0938fe26e8c611c76188c22c440181aa100215cc2f705711c7639b871c9c7b032c2014e3b809a06ba1fec4db09ba0ff24d3c54b0a8e1ab211fc18d047d234e46989a70582270a71cc65b057138de18f84008dcb1dc43724e35831e150c0d542bb85ee0aea719c12b02c1319e04b80b484470bec111430785ea0c1a62dc5ab0b4e1442186c6d50619312e62d8e3318960e3c6334e3398b638cc1c68c4c9c670e4c62dcc5d18b60e846224e318206115a370c3150aee1b847154e2f872a0e446d54e2d806238a2715c18b00e607da714c51f06491d363b8874c9c4f05ac08d4e25817e00cc20d8df11c471d4406f46f78ee21bda710c74f0df31cdc37c4e1f89fe14043334e1d89ee13e43334c618a9a31821dfc4d907ba02841df4e1b8daa0c2a3cbc7b70f721e5a364c6c90615386635b83009c2f1474337858e9c2b175421380bd01be08fc39286f09c27195436186ac9c230c6c26f84dd069136f636a84ec8c8318ec32086ac9b4301cc0fa47258f621c926cac0f5089535be06a84049a9701ec1be414989a2138c0a487750dfb1ee437e46578206046a32ac6570caa14420d6c18f0359351603d837e98c3063c6b74c579a960e3c6a24c4798ae36846238d9498af315c1c8838f18c1315e6de83a518ad383e17a830c9c1b048c23a4c47872e0e3c6234e0b80f60e023bcc7410ef61de2704c03f018a0092195c0430655066e28d819a9c0f01fc282850309fe080c3d9c12f00491b8e38487b30dc519362d185ca8c93193434986489c0b1e2c3854e0383960662700c4fb09ea0d126ffc66d085617ea0cec187005e06726fec187033937ee3a4878b8f561e2a6fcc66f0bf537de010800f065537d6087817c9be7148c01a842d064937c6292819c9bdf189c08684568ea31c3437ac7930de91b9e3a887b10dcd37b6020832a9bd716842e54de78b46088a276c4d909d9173e18e8de68b93172434a85ce9bd315c41c9858e9bcf1604041837e9bcb14442d785df0d59031606380c502f9378e39287b10f41377e17d82208d1b137c2d683c28d171a2c348868c800b00140008dde9bc3137c1df4ddd8f621d423c3c3191bb91c5e3d887168ec7040c0be46dd8dba1d8a36dc6db0f0d377e2b883748dc30dd4370871a9bbb14b4220832e9bb70c64295832a843b0bec10e475586320caa370c6e10ea91c4e3d887128e331eac38c4dd9820e042c0124109821204140124dd781fe03f4012430b85ea0c2a6b7c059035d0c0e39787c30f69019e177830280c7018c03380249acb375c6b783a51ac9375e1cb83911ad5375618e83191baa360c1d28d749bab0e5c1c88d7a8333061c0cc4dd380820cba64ac40b083a32526e8c1830601) (ReplayFast.packedGroup 6 0x28c605f80bd160220dc577495f958206540198dfd0e1e1bdc4af8aef017a109c4d1cac112fb00cc06f495f9582065441b877b160120de17b82f901ab03542f5824a8c5b14ac771459985ee0be42e885d3049603545804195958228c417b82ed05f20bec17a8a8f032a0afc12c825f04a62bc45868aef0a4a17545858eed05ce0b943168a67040a2bb457581c7032e1c3438587930f163bc441b89a312fa257c46085f70bf6163c15182a504e21664256814f8df6053a778cac1151e065412f8b0d0a4a0964578862d14ce2bb40e381970e161c7c5858ef10b1208ca778cac115e22bb40e381970e161e2c77682f50b1a16dc57f890d1d9702c40f1462d951e06545858ac104be2c3412c8af11cbe1c343968aed038e18cc14445998a4a061c31682850f02065c2cc8eca9daf18cc2fc4195832a2bbc17b82f90192092c2f58b010ba22b0412b8b0d0a4a093c5798b0b0cde3bc438687930bf6101c20b8ed69de32b0458685251dee065a776c5731de22baa0cac19502262bb45608b0b0a42065411a82f705f62bc413181c7032e1c2c3c58211041201e477882030b022bec776858d0b6e02c457f4eed871e3bb2374c6e9011506565768179016606541044efd87be02da0cacaf3158228f401481c9032a1c2c3c582f705f60bd403c8b0b0406148477884ff09ee3bf477a8f011dfe2402780c91b0b1618142d885649dff0bd41628673111e05545814ef596162bcc350869905ea3bd45864efd8532078a77dcaf305fe2bb277cc2831df1396672c80de9df3037c72c85f89def2bcc5788b0d0d421a6417c86a705ea2c2c342866f12fa0a1432389d49deb1a14337891a9de716d42c64ef185ee0bec2b785710406020c57d4ed79dae2bd2777c2a104811ba6374870a9ddb1e1c57a4eeb80661d4606f875103313b5e29581751dad3ba634c86a70c953b9e2ed80c307e13b966fe85f90f261c32771c03d0ea93b860e58aec9dbf07245764ed7865e3b5402181149dab14ac1964e3d8bc238f2752c29d1b4303d408c499f85f20bec4cdc04d035117a61ef8da085e30bc43288780843f06440c7821e8bcb17a42f246798ca219e24cbc24701ae178413348ad804a028c75246b18066065233ac6d107c213aa269c10309d21a4c22c436f8bde122c76b88ad0c16268476a899d097a12cc4d1899513361ac43278e9d133e162433a87bd0e6e134c1b78371132e0efc1ee8edd8d2a13b274ec3e11d393a2e04c8e8a9db7040c08b4ed98d261a8c2e34ed7897e267476ac60b08da2682371c6e303313b4e04d809d004904a636684e8824f04a40938ed180ca018401242a7824219441534ecf8c4a09f2766c295060d3b2e38887049d93073465c4297852e3b1e3678e0e9ce70b147394bfb97f63b1c66481c91a593b1e0eb81d119612fee5f88bfb03962f7a762c2df1d313ac61628eb09c1301e40c88e08860f0b7c1834a218aa6252a50dc46d08c2286c2488a209d87193c6f84ec198961ebc6cc83a51b85033e06980cf02f93a0e48389491d06225a75fc4a70952123c46d4ebd87860f8a75dc7430202094c08c4eb9894e12a425088d49d6f0b7c1854e3385c21b22513c0ef022d15b62b68a268e631cc439d4a0787b215b64fe83c9140d15ae2608e3281e715ac27a856c81d303a407980249d6b0fd422b4eab8b5a3aaa759c6d509d13ac62c48e729d5f3abc46e84b113f13abe25584a71191041608282749d5b043422c4df18d6a37c2241c31f063a120a755c0a904453aa6098817c9d4f39c40a64e7382421944739814c9d4b07ec6ef4e1581523852751c03d06513a8604d80b498af315c69a406780ce053474fc6ff0e813a7636884ec9d371b1432640e581ca056a74cc6d3061538b63638e2c9d2f07b4154c12105513a56093812900493a4e081845885530b141544e918ed61d6a747c3911a753a361b88e8b8b360eba2f2c5e50d593a2636c87071bf93a1e09082c102993a1616386b700cd3a0e09082a98ca20aa2740c6d109d51d8e26e87628083010419445bf8d7e16fa73fc4b509d1194e329837108e90ec604c83b09cfb19942444e7b812a02440124e798912121c1fa84ce9cef01a40594743820209e22dfce3f0e8616fa73ac5890d6612c4091864f06e219e472984749ce719e4738c7010f7d39be101820a9cdb027c6334e6b82e6045a734c10104f5399e02681ac9be337c42684e658a8606b2731c54d068d394e39b87bc9c9704dc33284869c7f05fc35f80669c5f027c6ef4e2d898213a20a0c14118f5386604f8e188ef31de42684e29820204622e0c7990b811e7e2ca833307611d0e3a1879e9c4b027c0fc8e198b46377a70ac5ad1bbd3836042820a9c071b743a544738c9e11ca667c391199d37fe0b9811a9be319e43d28774838b071465c430d85ea0c326e8c00b0e051e160b487849b4316841e04c8d8c9e134a3e4c6770a3a19e2110c18f04411f1e0c68e14829306040a447c5831e38fa3e1ce5119191f0628e8dfe8f7314946fc47b789b2394a3d8c4db1c951ebe1cb8e2e8f570e9471646e180e61b823cdc2ef1c311dee0c38e248ee30c4471445778aee3682269c4d31c191dbe0198df089c714946fe419b830e066a182c51b1c0508ee0c6823a832b061c0ca41f385de0c120c5c18b03e507de0c581f683eb062c0fa44d189a2138a0d3c189034d)) (q (ReplayFast.packedGroup 6 0x8ca117c04700bd06c620d85d31bf1018e0f28aef0a0e094c03181b114e507a610a82ff045906c6396820880c7093c09f803700c61ea43888199019306d40db8b1c80c7093c57785d104ae20dc0318a7d151229bc20b8ed680c7094c1278aef09f2141c28080c904ae20dc11a819303d20a24242862b0e5a06c403186331621018e031863316a9018e31580370a1a13e4280813f0312138c383871711a60854117857716c62d6c2b4807b00c5234e3198b1c845f04fc17d82f505fe085407a8958836300dc09f8bd503622dbc58c81b703321c2c38f85630b622cd417f8215045d1cb617b82fb1581121641b8257051200dc129824f15de141c2e8813f0d4205bc57d81b703321c3c3a683250bf22dbc3968485179a382c1c68bac8e5b055407a82f70d321a9c17a864711a50a26211840b178507a601b8253049e2bbc27c85d10a02095c41b8903033207a4386872d15f62bfc580841716d60a2417f8b28960300dc48181990e1a1cb45b7828905fe2cd257fc6990d4e17e45ea864715fd2bee1278aef0ba208d40d88afb0bf1240e09f81b7037229120f4c62b04a6093c57784f90ba2140412b883715fe04fc0cf82f7177a2f545b681e9082e17ec58080f50586240a57fc13f033e2bfa580c2f501ea244257fc1e30ad12bee1278837046a06c420b8b5e83cb0d8c0f246318c6229f2533c24b0176037a318c0bf0832037a0f2c13f0376065c38687090f261b6c5c38a67170e04fc29a81bb0aa2067c355869905ea156c3188b8b04aa09445b48b570b8e2c8c0f282ff122d1ee610a8b228c6320dc5bd86310ba62d5c126824f16d22a7c20d87b895f311c41bb4af5832e38142c64a79811a127c6f44a6994d2293453c4af38b6a156a0d9c0bf01bd06c65b38257166d04fe09f81b3036100ae01b802b14712bc605f82f705f220dc12585e31785077605e80bf158e20dc56d41b385f20bec71a81dd03be05d408d41b1827e06c40d94aef85ee0be4064824a93130a044c44aed884a2a2a533c5b5164506ce53381b317052b0603c8202836706cc1a68b96951f01b40454a6783660d8c1ab8b70949b0bdc17d85f78b02020c10141b1827e17dc29582fb05f213d40d8804d036629341ac836d172d2936526835714b11d5637b80e08023004419745f78bee1d52214c517085128f605e80de94631bd406f45f7808600f419545998a3602f43a844298baa17da195c175022d0b26125826683670be417d854d00b206c209fc13f15ea06cc54782c9160a14ac19542c99582146c214870d0f2604fc57a8a31160606cc5478787161a166420f82c888532b042148a671cbe2c2a214c1b3151e04fc57a8787161a16645608ddb160a146c5188b03083e18bc2fc87a90e2210a40148a3d01ea3a8a214cac10a363b840cc413f94622c0c09f83a1161504fe5188b0303662a3c09f8aed08522bc2576cac115d700dc29383250e9e1c446fe4a3195d62bfc518835d15e928c60d98a31151d2bae0d98a8f15d62c145768af515de0d3457c4aef83662a3c5758b0515da2bd4577804f06ca28f2577caeb160a06cc5478aed15ea04fc577842315e32c3412e825f1df62bc2577caeb160a15041a283b315f606cc5478ac115da2bd401b85271bfa1c3c3a68325071e2c2a576c52b1cc12bae0d98a8f06c62bd4518c043087a0ca2193c043065106ce0d9832715d5268e23b8e0a8a27013c1a343278366101c2128af50a5a0c9a0d9ca31158200cc71181b2859f1bdc06f41b3958200cc6fe85130a4e2bd47718a3d15823b7c35841959c4637f209fcac1032a2c1428d81b3006637f43868793134604fc5798195160a2b04355869905ea096c57881cf059d2bae2138b0c93472c342cc85f78c5e109c2fc42c98c5e17e209fc2bf042204fc57785f7161a2b040ca8b050a3606cc0198dfd0e161e2c17b82fb05920a84575807904062c2c576856f0b0216d457d858d07260e3c6e942c9836604fc57785f7161a2b040ca8b050a3600cc6fe870d0e6a1c1c3928a3105ee0bd412082c90bb6050c5808b030862257c7808998827f20dc58089a315820654582851b036600cc6fe870f0dee28c4533813f01b9268e2fb8b0d15820654582851b036600cc6fe870f0dee28c44d180e1083210546e9caf512be2c0a4d1c5f7161a2b040ca8b050a3606cc0198dfd0e1e050c58189a308322bd44afc52d1de117de15f8ac1032a2c1428d81b3006637f4386879301b217bc2cc8269106e2c0420d87b9161506ce0ca8b05151e257c12e8b0d0c5e2b040ca8b050a36374c0d981970e1a1e4c547895f04ba2c342cc825915e617dc3378b0a9ba72a3c4af825d04b23bd40ca8b051dc22b024afcaf11582065458281cf0d561a6417a82cf859e2bb44af85c7122d257e2da8b0a859f07940cacac1032a14845854195958206540198dfd0e1e1c3439a895f161a14a477b89a31dfe374c16782e715e5374e2038ac1006637f4385878b1dda2bcc09f8a671ba63c062128af49ddb1a045858b031dda12b42c749a38dee268a77bc6691dee3bfe4af8b0d0a522b040ca80331bfa1c34396870f0dee28c4203842515ea03746e98a67080e14a40ca8ac1027e2bcc12d8af1081e10945808af50bc218443158289039a3b5451e4ef7958206540198dfd0e1e1bdc51880de9de310ec6e945998baa166457749a39346) (q (ReplayFast.packedGroup 6 0x2a441508953034b085454941698a4e00dc5268aa7157603066fe838f0e1e1d341924073884a2a52001c063159a29940d381e915962b2456380731516097457385230baa108c0018ac3149a1cb456a8ae30ade0e3c3378e170bf61e4c3c640039592097457384230baa148c56586a105ee1a6415081a5000603040618adb036217ec3d087a70e4a1d3411e832502d2055407c8687135105a656582a11592097451786a105ee1a640b4843315ba1a1c27488b5095226aa0b4c13f05ee0bec17a8953133222bc10a821702fe0a740b441b185ee0bd43388add02aa10cc45782c71331069615085d504821c943d085fb0cde2b8a039cacb15922b1c0b780d9017a00d413481a50276057c14e80dd0de21bcc39281f300e6101c21881b115b62b0c2ed8eee83e71e2c399866915c60dbc56182a1059901ce20b8ae30a3e00d405e8311027e0624150857303e6184427a84f70a522b8429a822d0bb62b6c4d18ad5071e01cc71586e10e360eac005804500960d14568422d84821cac38241f3806a02f42e885e104822b6c39484190ea9069621281a482d304fc1768273034205a43a0829905ee0bd448089090d7607ca0d2c0bd159604fc17b82fb03622b0c15081a50bb62b6c562821512a62274218814315b9069656580bd03622b0c1508035062204fc0c482f705f20bec12087290e4e1cac37b8719045a03847158adb02862b5456e84770862382c4ba895315c615bc0d2851f0e0906c6526872d15aa2b8c2b7838f0a3e06c2116c74f0ece0fc41f9846f15c61dc41cc838f15b22b546a583b3089e2b420f4c063159a069c564831114ca2b1c09f818903d208b456d85db0186096412d8a8b15ce00d4291820515c62b0c2b982470e9e1d9c382877107e214c429d8399071e11345688ad915aa13ce1d98340845b07a412c825b15162b9c2ea8523006a0c44532813f031208145718ac30ae608b43e08add048e1d3c38283250a760e641c78ad115b22b541d9807b08ee0df2123c0bd048d08b601a80bd1cb107a612c825b151610b457341a794ca069c5768ac7027e09bc11681e908162b6a20bcac30e5a13dc283861086df147c526872d15aa15bc1c7858e83d3101c0f485e10196100c571815508ee2b5412f838f15960bdc17c82f5114e25dc1608972845b108c57341e9883a2b720d3cac7034e0d74545813f04de299456c827f027e067c17c80b1158a078c0de80f511f1069e06c81e880c7018c0d38ae704ae09440f241b1806a0bdc17a83250e9e1d2437c878b01c2163c0a182c7058a2b741b78998834f018c2c68a65106e2b6c56681a715de2a2c1168ac3149a081456a8acb15c606c41c787a70e9a37ca116c063045a2b8a123c6f901bd08b6031883715b6174c2c68a65159a105c0d38aef15160bdc17c824b0176005c11685fb006a04fc0d88acb049a2b2456281bd042a28c4390874b046216246f9422d882e174c188813f03121e843c987170ec20fc41f9844d08de08b47058ad50c6215da116c13f031215bc27f84f3068e14ec56841a7834e2b8a0eec2f705f60bd44ab82c312a1069e283872d158620dc56d84170ba604fc2b981a7001207745458253159619bc2fd87a10e2e18c40fa41a78a0e1cb4561857309f2140441b8adb082e174c0d38a8b04a62b2c33785fb0bea1e8c3b2878b07e61ac470b41a78a0e20dc56d84170ba608b43d381a70bf508b62e988d2834f0364283872d1586091c286883715b6064c09f81750cde2b2c1268ac9158a085411681a700720452116c72d158615cc2e9806b03ea234c38d41a7827e1cb45618215037a00d420b85d3004a011446987150e46069c77c822c8beb0c4409f81890f1e1e9c381858b0bea14d42d8862b0ac62b82469c4190eca1d341f98df30d6311bc1c78e0b15a918c610a8ac48b1b018c566851f15c5018e41b813f00c6149c2928b7b1716094412b8b57153e06dc01988d30d621c3c37b84e3881e037a17fc1b514d5032601b8199019204fa119c325045f37ec2c641e984fe07960ba8118800f001c0d34063846600dc0318837027e0bfc0db81e5155e298c0f48abd082e174c0cc870f0e1a1c2c549874d0f261c7c19285fb045e08145488abb042a1624118422f84fe09aa0f4c837155e04fc0db803704aa066454d870f0e161d3438f840b064a2a4c0f48a91149a2a9c1c78aba83cb04fc17f81b7046600dc0f281990e1e1c3437b86e50f2608bc2718631084a234c09f80370ea306dc3a848d381762bc2318c837085a18c40d98a528c6310b441b88d30ba217e4315863103662ef2469c42d05ee0be4533463181621aac34c80690b9603ca271c13f006e06dc0cc870f0dee20dc31842ff846600dc03181e5106e0bfc2718a7d14c629bc46982511511138e01b8837090a138c4818a4511a60d945294a4584a228de1b28a5e92070d9452244e3890a02c4271835d16b9138e01b883704a2138c5de88d317a9138e0ba86990d4e078422b844909da138a469c2890331138e212892b08c224b2242c365146e02c41ae8aaa85ff04fc0da8a93027e06d417f8b3504a22c7217fc13f036a00dc41b8dfd05122ca2119c063106e04fc5398b7b153e00cc1198289033206d45914289883602fc7114233806604fc5c5825104aa2d5c5b481b703321c3c38586e50e3e08bc52480b116462de417f8b870b6e) (ReplayFast.packedGroup 6 0x137426d84df06fa0dec00e850708090dbe26c84db09890bfe26d84df010616041c142ed8d021322166c289089e0b345cc42dd89ba137c1b28343009e296a167c4dd09b6085a166c4dd09b6137c1a0834309fe00541c142cb8d12096c341427381f2057a120c24107b209ca152c69f0d2e055c3c3868485130a24151c6a90d2e171a144c2a309b2137426f82a5140227bc1e58288854b0a8c1ec84d909be0a22151c4d909ba137c50e8a0313e20f24144c3e3176d09ce26f84dd140613641e68a1c848f0bac344424189b2137426f8a01079e287211ec5c10e7d08ee06584048433137426d8218846717841fe422d82b6131a10cc0cb07fd085e18f8d6e83ef055c26441f3809e0d0a0f8c8d50922233a0f7c5710a3e08ca0f4c29f1c1d06ce02c8e6283630b5c71c41a7886a0cb20d2c6cb0c950656037839515f1062e2a0834482d31bd4375414387ca122c0a1414f8cb212020a1c48108e20e544f1413d84160844169820281c701bc1cb808a81c301bc2b8839706e903267118e5e8183040c22a40718c1a1a12024c2dd0ad5001e70183248007000c0318049080e053c01b8527000e09a40388a6d14c629c405e8dfd0e0e1c3c38587250dee1e2c0708143027a29fc12084310bb629f2038c0370a4e37f438786f700e212142038a3c80e3149c01b840702ea1a9c17a8a95167237f4387870d0dee1d3439a83250c16183c03880c102860b141608b4713aa10c422b84651395030654a840701c501c659c8a95080e0bdc34c816f00e2038416680bf168a10c40af8b4709d2129c4584071880e050c5a3843103662d12003c14f0092000c03180c104ce149c01b8169040a01c454a8007152101c601b80c90e1e1bdc383871700e208145878407027e2d3c58d8573042a07d400480de8193149c0644071817a00dc0384169880e04fc5368a6314de02f43a840c18006053c024840700c605a453680c114c505a6001814f0092018c1028527006e0c44203813f031205d4353825b02d22a545488abb157a15cc2ea8dfd0e0e1c3c3bf874d0a6214ec1928aa307320e3c5558aa700f60ecc1be8eb5068105a612d8527006e101c0d88527006e101c09f8189169e2d4c3b782890e1e2d143a6832507420e641c78b4716862d0423b8d4b07660d3459f414f8092000c0318a9f0066053c6fe8521170d053e59d8a9f017a00cc038c4071c4501260018071009229cc1028b1300c62cec54f80bd057e04fc0c482fb05ea05a40a781e5032a256412d8b8b05ca0b9c3b78b87114225b4383817f0cda1c940c54195840a2c4c3dc813e829f2a7c0ba8427029d05a60ba85d5029f2e2c039c25b02310126038800300c601cc531842500c629b40248a690a4e00dc09f814f05fe06620a7c70f0e9a0c941c78a84809302f45158527006e0c44212804914de030612d81691511012609f818905ee0bb417c82fb05ea09bc0db8975129a25e40cc82a3042a085c0f782e505ce1c3c00588a9131601240bf8e850dbe1ce2039c0c100e603040a78425000e108c55e40078a4e00dc09f825b1bfa2a6455d8a930e0e09bc0db8573042a1c5c389800703e9019e0bf8066829f08142128a90818308140608a91040a065458740c1829e03041b18b4b034a0d9452141a5963604fc17d81b5042a23b40f08266829f03040ca814e831708fc120826f0546053474f879a82d300dc09f8189034e1dba0a7c527006e0c4415f813f03120bdc17682fb145a2af42ea8dfd15762a4c387870d0e2215cc10a874d0f261c144a982e5064a17ec29c853705460a9445083a10cd61e040a740c182d2062c2938037018105a60b48527006e2d040d88aa682d305a40c5cb4f027e0be417d8b31042a253412d826f16c905a6293803702d22a540c587070e1e1d843a6832507422acc0ac8681099a11bc23b8aaf01bb030c06e418b8a4e00dc6fe41698a4e00dc0ba86990d4e096c6fe870f0dee1d3419283a102d2056434084cd099e0d8c1a6847709da115c51e8b4b167e15042794169827e0be417d8b4716c209bc4a68215165503762ed83f280e3000c031807116d22a6c01b8527167202f40b480dd0e1d05a609f8199036a2c7a06ec425059d01c6001806301ba29cc5368a63006e149c6fe87070e1e1c3438586f70e9a1e2c1308a850e4a1c5c515807114d20e3c2128324827b0a8453482c5150a0e3c2b8858e81bb000c0318169153e00cc59d8a33027e0984134813d170e14846fe87070e1e1c3438587090e2e1c9437b878b0db601c4589872d09ee141c5918611036a18ac31f8b830a6a2bca038c735017a04fc150857300e208ec0c581a101b904f654f86690c1a18145c38033146614846fe87070e1a1c2c38b87250e6a1e2c0388b130e5a15bc27f8b230b1616d42d88563170501c605e813f05da0a842b9818b03ee090416582cd0476162c10c821700e2175c2ec86bf027a09cc3c2416984c209a40b48a95034a07b410441a5806e149c6fe870f0e9a2c3c2128a4d064a2d041c78b4e82d300dc2938dfd0e161e2c38387250e2e05a421281a5152229343968aa7157615bc27b850715260e3c2c78ef30cd22adc31f8610834b0a840d2818b03e213c40048240834b069409f40dd85ee0bd406e82c7053224020b4c527006e05a40d8cdfd034f02f47114195817a149c01b819482d304fc17b82fb02d2)))) (q (q (ReplayFast.packedGroup 6 0x167a1f6c50309f6158a1c1c5450689014e029817c83b3074c0ec8ec886e706e4371805e86df04fc0dc81b514810cee26f80a102f90ce619c83a1071e360219ccd77072635d2196c5a50a210c96040847f07010c5e3d88ed109b63aa218ac60b0c9108ce2078427084a2e341198b7c860b06040a542ed82fe3a1a16ec389075a2772152c5d5047d05162968ee30f0e0512144c44f1dcd091e2f0840483e307c4468418986ae062211dc49f11ad08be05e85d51bc610a2008c011045e10942138b8c845f103c0088407046610945be40118312004420384f907fa14b411d8ea3048d0046203832d080e062426e84db045e091c00883fe848f0d6c52a841b048e298211dc23b179e106c5dd423b885610545e2422f880e08bc1198421084e2f3a117c421081e2eea0c4c22f06da0622117c41706d22e442a8823a845b2a3c58a41f7817e138a0edc41907e506760aa84c68313137426f8a4f1cae28fa0a1c1db1c7502362478a24808b10c41194027804e0bfc7064027800a136426d80450286009c0c3851b005e0bb40c4870f0dda0c140ce8bab03ee131c34f869700de0dbc342813b011a08b415241f789b2136c117419d800a061c28d802f03121c2436d81cb0b6a0a240ce82dd03ee2eba182c43d06c62ddc1448b8885db01140a18027005e001428d8187164e2ccc72f8289872e15c4037815d05da101c21e843f064907de317855a831300bc1824027831200140138a3b082e0d5c569418995ca050c0228189010a2ba41448210831301140a1818915ae001428a84d909b615c41cb83150dde1e442c78e171de619a40fb8b20862b0e5c03784d909b6023409d84c6845f055c2634189800a01140a1843d031215c41b18b76831301140a1843d080e001428a815d03122e8c5938b77062e16d41d2822f0f55062635285ef0d2e01140a18643087a1aa42e3800502ba0c541cb83630a2a2df40c48b250ba618bc77985b50f12220c3bf4325862a1c1c387874d07e62df45c681890ba61dfa176c4d909b61c3c38586ed0f1602342c7813b0cd2132216ec289087e05745d1870f0e9a0b741168b7685bb0c5c20587aa854b0e445c4428982ae136426d843f05d908661378af682bb10cc10c4143808a2aa40a1815d15420d3c002415d84760572123c4d909b610ec152822c84771aa434b84d909be0a220aecaad07160eb426c84dd09be27644ed844f1562117421789d6828b05dc08b4143954a05dc20b8116808b02140b8804502862ad4554815d072a2afc002869709b21a94321862f05ba232424989f8828701140a181450476091c1ca83830d2e1a9426d8643064a0ce42388409141d0ce65e2841f13d10c9626c82dd13f203bc24988c885bb136c4fa4247828601140a2823b072a0e0c002862f09b2136c5e2847113e6137426d846313d908ee002836d06ae294420b8b8e833b137426f85350a662bf472b8b8e8313137426f85350a662bdc72b8b72828b050c02280050d2e1a94321837716ee2e3420f862f04760b7457b814515ee05dc26e86a509b6283c43d84431ade2cf413e8113132209bc5ac41458a6a0624317841f0a2e0c542388b7d043205140ce85d1048d0b7626e84df1cae0d5c5b942478efe397211dc00506da292a0cdc1bb0335067626c84df06e6281424980ef1199051626e84db0475050e002836d14ae105c1ab8b94808b00140a2819d0f0e091c0a18b81072200c4002851904662eec037831509ba136c26f816113c2278c4eb883d064a0fb41f783730e8e1b643bf804506760b720b0c23308162eea0a1c2470d3e058428c8143083a0ce20cac4d909b612640ca433984660ce45e041438822050a0b0c3950466021434f84d902e2136c5be8471028627cc25184a513ee23141758160848f08cc5d18ba516ee10441d1869f0d2e136426d89e313ca124424989eb048e230a0cec233010a05c426d8ab5155205745588471033a1024467419d95522ad41198ab108e20e5434f814309b2136c0cac4a513e505160028195156a2aa40378395080e104c3b08a8d0a3600bc0ce870f0dda1d340468325028a2a8454e843504aa2ac406e8a9688271c1c546819d8a36067206ec47101b90ce61d38031064a1d1c3a787491bba1bbc3c5833885bb14c47088b94832b10e4220840705ba0ddc5be8b77170211c42b881950ea61b7406e825716790dde1b18004867301bc2b8837700de29e216ec00517562f2c5e08b89072211c428c8031064a1d1c3b080dd04ae2d42116c95f09b205c426d878704590a9634084c48513171c1f1418d89ee3b8a002c2dd09b2136c1448005098a131c152818c859b1a7c34b84d909b6131426381590d0900161448005177e10dc5eb8bd3059a2e9c34f869709b62f24341841308e219b45084289800a2efc21b8bd717a60b345d382890d3e1a5c26c86a509b6190c0c6843d17921a0c238866d144a118c511418d800a2efc1448177022e113c20b8b98800b2f4c21b8bd70a3a0c641668ba70ae20c54144817709ba136c6b78383169a2ae40c685d5017a11bc203842f1792045c1c987c1082e1e843d38b991bba1dfc37b8339000a037a237c4db09ba0ffc1fe84f9002110de21b8bbf086a08ca21bc28902ee113c5cc84170f0e045a20bc4dd09be07ca16ecb8505ba0d345cc43f387220c921c1c43704310b361668bbf06eb) (ReplayFast.packedGroup 6 0x389c24447df91da2444114892e8f83089c11587fc839b07345f4451f88261f0228cc51f0a32339a3cfc51b0a42149c6d7442789721e7a1dacd3d084e31e20e2c1c517ee0ed45ee41c58fbe071464e47df83a206e467b460197ee073c5ee43b583a206ec5f4407183d601c41da85ab8a7a1a74173857b1c82169e3028568876b01c429e81eb0af6159a038ce3303d61a7434a85a70b3a17241f080ad076a22d417380971c821a24038860f098e183c30285a3113a1cac3a5853b044a22cc40a84651011169e45a809501221a7434a81eb1c660b9c34286050c1e18042bd86a30fbe169c2d584130a221b8c460c8bb10ca117c43948bb88ca11ac42c47df8d3a1a5417386850af61f7c196878f1bae1e8445bc25d022d0cb62d4832c914f16b42d48509114d22d6456857b1bd9204e4e6822712b51fce48382c1112d1f964a0822911e11f7e3ef87e51066089c3ff47e58456089440947df8fe61f7c11487e486e7011c1b940718b420c6c1c1801900e122ce30688b280e31a7434a868500e222ce300859e8b7316e44a347e98fd21fbc23487f48a7714ec232846d126d1bb625e84ea8cd71fbc1ec87f08bd715642ab89fc8a63064c33541eb8d3a1a540f5859d0b42168c74e82e70f26024404b82090d0a1a246a281910406183c2f584c7063e14c20f5c29900d21a5435186f903d615ec37648b19162350c1a68d3891630d5c1b18d30915b22b45fb83651a7122b61b6836317e522a61c483991a650d7e454835f1a720d2c6a148a99a6a35041a78d4885971a7434a82ca914f15ec196423d8d7e08f471f48a18926278a44ec6ab0ec611ec22d4883819e0ffa43dc12309260c121afc35506be34c2428c6950d461814322484583f60244105483d907a0b0c16388b0907b26ac16088de824b126c09241f983f20b4c10447c18d3a1a54342857b0c02316a3bcc1310ef10b2616482c3058e22ca164c8e3058226b2135c2c904d51ebe6258ec10f5e0e9c1d18d9a824b1adc16181251ca619e23dcc191040d058e07c81628f6f1cbc74b47ab8b1219e2181c30305511e9e56082088f4712c424e84ad14210aee16982ba8cd719ac01245eb8d3a17ac2bd859e8f43375c08d42c985a60b222bdc2e700e10cb6355869d0d521a5435182e704121a140c88601065a15ec6f2405b867a016a3cfc4050891039617280e488b71a74351845a8f270b9c108466b8d561aa4066866a8f230b94108478981420f7405a476780fe1d9a046c08d0f111e3e282850b0b5d142618d85088f1b22ec4ce82c513a11e267578a28811b3abc4ff8eaf01191a1e30786868f0f0e4464547798ef21222284c31d0a121e1605083bc8eff22dc2c488c08ef3121c1fc84ce8eef027402d476f87ee115a3b5c76b06c60db45fe476b9af20d9460047678af6080a3aac09701651d4e2a283408bd70b9c3008e40878f209c1e388248493064c28882491cf5178e2f185ea8ea30644105474b8e921d2c440474988da1d220f5c29903d51cce14c811a8e571cac23287328e971184439474988ca21b23a3c4b1093e27ca284c5030a111d162bc837e80ef01dc03a817c8e87156448b473588da23c229dc94308c224ea271c4e30a751cce22f89c28e57272423589ba8e33375c38c80248e4f37fc05b45eb8bd61122391c72307a60f344d7472393720f1c4d943c9905e20941e4882686070c0c33c414989520522390c53d0acd1c6e00c8344852301a4080829102351c6607381148e2b063c0f1471382e602da384c17301691be630286468a1314242d746f38e821bfc72746ed8a7a158a196c5a906591bae64b840b19151b8e18f831b08a517ae0c9831f0bd61442370c28b0e85104e0c8818f0439074e20981d317f51b7e0928e910131116e244816b08b51b7632781230cee39c40a546db839606d45f746d98db233840da8d108db3072c0e08ca48d63075c0df81c919511a0e72484d08ce3334c0e48c048cdf1b043bc84368cdb0f74276466b81a205f2329c3571b2518c621485b71a2a085469045fb9aca30fc61c838f187517d609b812f080517b60bf85e9858e1e6a2f0c3e3016917663b5873a8baf0d3460445d186ca0d646c940718d3a1a5403845c18b0201642d683828b73245c14188fc8b3307540de8ca88b1b01540d7458b99aa30941c88cde8a6714cc66f8cd5071a33922c0c059035915de5ed81c117cd15be2b785b90b6e326a2b7cc930b6a32422b5c6950d46192a2adcc71038231aa2a8c55117c20d345f1455186b20d94665453b8222116229cc34d19ad14de0b980b28a6b1bb407145338a6633441c98ccc8a670e3c1d08cda8a6304dc2444523809e062a10ec09f043914763bb87990b75145e28b8ccd072e307228bc3a5071e307a279c16d016513c66d88dc5072231a21dac3b51a89138e027834486e700a41b944c58a422bd2064c02f0191121610f88ac83b700d40ed41ef871e07ba23bc4911d8511c6019859888df0a2c75d4463805e06621f9c03107e5026604c8e8c824b04943294443879e1e7a119c407046506562568194834f14b40d342a7858a0a9a21dc17f1d0910e636387b686230c443d544378d821d1221ac4391c7910ce05085e888630624584442b831e0644214cd1f042a344220dc16d0169105642883c71089104e5fd81c703aa2f9a1fec6271d590fbe351869d0bda)) (q (ReplayFast.packedGroup 6 0x171c2da8955129e0a841378b6916ae0964001405f80be00240f081e280132e1c5668521005208240ee800300c62cec58985731646063409f8b5704de065c383825f0e2e1c945c581f500120a920f1c02904120774001806316762c8c0c6813f05f20bec472826f04b22d5a0eec0291c1906661d98522805300a402fcb23027e06d45664047834225da014c02914e60bec17b85f716ea2e1c5668463005e14d43874029970e0bec17b85f716ea15c4591813f010a08145b48acd000606d429081970e1e1b940cc81dd07122de40588a49008e00a402f41dd964604fc0da8b870a42065c385878b05ee0bd4262858f045219a43398b7f02aa1dfc162899483332c8c09f8acd036a08145b48b870a42065c385878b05f60bdc2fb8b750ae206640ee858e83332c8c09f8acd036a08145b48085170e14840cb870b0e3e000c39684f709fe0bec17b85f716ea067c17a839307122dfc5bc8155120602c40f181e7046216c414d8562831b04fc10a8b1282d31bac212840f1b49058614081a119d902f646189eb09562792005c00b15bd00460b480de8017136426f8011017a002c0028161172a105c1b58a5682c3002c002801109b2137c1aa80bd87c62eca02ec4dd09be26ba008c2a3001700445c08ddb00150046008836114ad004600580b1059d002e540800b170205845e583a515d5002e02e8a57001618b44e3400b80ba295c26d84df06ce2e040058ba5031a0dea005c05d14ae0d9c5c0800b0a3618b4002400b950201bc02e8a5706ce2e0420b8b95062600bc0c381990e1e272c05e800b00961d3420380111daa00124e5c62d004d1d3605e8eea86cf2a04017852703321c3c3a6836702c3101c2118161179d0d9e1888bca80bb01740bd80b286c3137426f836706a200144d78b94859f137c5d9836306960d840028b950a46295a05ec0bf017a0b3a4e3c00503962cb2167cb49059e2eea337c3d70cdd00d601b803518dd04c609880d68c0f160405480588bfb181c2fe851080e7097c03949af8a820d024d1c135135d0dfe01c89a280fb01f41bf43099d4e19da14fc29f061126ee2a08512937313f42878610935f04c401249ad814237824d5ce9f0601198609b8e7c8cbb19743308510878302841e0404380860cba4d1c07b00491ba601786e91cbd01e603c8024933b032c01249978c3638c211fc5db047d0ffe23d840307fe187c74946bd80c2046a337c6bd09a1060e0c1866e8a9b040c18b80b680b301642a646238abe1574288454d8a9a0d1222cc62308b1264e27f84f70ad1264606784489317149477245df8a8606ba2eec5df0bba1ab243dc2c710f5193636883e10c99185e30c86170a21261e14e829901e50a4e1498e688dcf186c32140e181c61b9c07049738da217324afc37907851f960508c66839f186c22c4067844a0b1c03341c38fca262c0e781c319391d4e1a08753119b1524356488d8366088c2d68752843f087c01280a3009a088a444cd4d18f635443bd8cb890cb06d40e38d02848f112c123844490a31434287899700491c6e282871a907b117c43247e59a5a25cc658479d9a6e0d9c5fa40f79262154c49740e582da025c0ad80e501ee3b4a3c7c57d06f51e3634e86910b951cde2af855d0ca906260c480048ddb1b3427644758a4e106405f8eea875f15042b3416786e2165435985890936193c2dd879d0e6e1d7c23a8167075d15ee44488970452223a29ec0bf017a355a284c2c3111905060a08c30865b223c48d82c512010b2e41e878c83d715dc3f240718f261a5434e82e70d0a183c34481eb0a7a01c4032857b0d5602ac4538097012202c427684c705961424196878f0a3f375c18b42cb83d60b2c173853d10a21a5403880b10dda13b43518e930e96147a376c1eb05ce14f403888a70af60c6c4a6851f0659169e479822912310aee0ff82ba8a33149c28c459b8d8e1bb21d8c59b0761118e2908462859b257c16645818a9a160229ec69d0d2a14f42d386848c1b23344c3860d136d261e1408287130d183614289768b4f18342d3498b99ee06dc65c45c18a8e17024bac7091b410ee61dc838292e706ec67648eb845608a44754965988e0e7e4b28399073e0e2462246358c6a25cc1cc839f187125ce61e83a51acd18d66b88d6b073630fa2d5c6330c6a3542165c07103d60b2c17385ab12d21722453c0b10b910b2e038869d0d2a0b2c173868512d2183c3028111114e1a544b484ed0d46253474986ab041208440c880ab012e131c3a5831692df06ec67c496d88f604e21dac3b50846109463e4969816208424b2c96507160e6c6cd4965989a0e1462e495392a6362c1ab8d9e92a70d8c1a68db691ef1b6447b495181a204e24a6c04f070525061a6836306ba36da3e1c7c31ca210942058c98927708944b24907893a12a4506490391ce222416088e891fb30841c28c1e857704cc15d48fb986206ec61348f9844a08ac4b448f7996a35240dd8cf080e301c43c948f1850623e2471c281050e264a46ec9c708ca273a46bc8d108d62372469c09f0165147e173851e9027151c0d5457790260894115896e838b15dc0e247e58fca245228ec6bd0a3a13423f9c7f3122d2336492890d050623da464c3cb140922d629b811a916714dc08b489d922a23ec14189428db715642ab8a168d63103c2108dca8aef1ac436d85769013) (q (ReplayFast.packedGroup 6 0x1d8c18b8e1f0db21eca03ac03d0b91018e01e807500c61d0c1f0897280c701d417e803d082e013c18d835504560894408806307720f747008ee303e60d140f185490419018e1aa82fd0456003c1128971102201d4027831b00c607cc1a284ff0a92139c718846b0dd610bc03e81e280c70d541158225102201d4027831b00c50d5617e8075009e0c6c39283d3020f0f74031c78906aa39ec18d80651bae0f74050804f0cda1a5434c8107062e018a1e9c2fd03c61c9403a803d082e013c18d81f3068a0e0c27a84ff0a920ece771807d041b02c40578e310a02040c1d980cf062e083421c8402876700241b18bd1074a2a0a106c0b1015e38c427f810300ca033c18b802506f61b6427287ae80fb13b434c807d016a041c73d407d815601f44b240e188da249203ac075007a03843a185c681c30bf400781eb01c211b4075c5a7128d0386115822508da25c203ac2fd007a160434986950d32147c0f580eb016202440f183d301c201d447b872480eb02ac0588de100ca105c18d80750116033c70584ff1c62144a070c0ab082e013c18d871b03e6038473d40eb85fa147c00786d700ca105c027854d015e0f8c1d981e301d60d1c27a8ee3086a140434c820d02fa37d407e87af0cfa109a106ce070f5e19fc10640eb8a9a019434c80af0d26105c027831b02061d8c07584fd08ae033c01284a180fe082a075c54d0a3e003c17e86d707c6078c1d98417009e0c6c075443585fa10d40f5448f891e12a425088ce81d73b8c34c80af0ec6040c03287510f5e0c5c74a867d0cfe131c106807f01d600922a6c51f001e1a4c032804f063602d4050809b0e3607cc01282fd0e1207ac22b83f7086b119c21a454181420f7c05a451f807a229c34c8065009e172405783df03e60d143b18e07041514660818da0886b10d4498846d125910d617e82250dca11b44b343af80ee066601280e1819e38c2045c0650a3d00f6007831b01e6150429189930e86144c2b480a10ae20f7c27e85cb0d3200f42a68e0a807b028405a400f8a3202bc058874d01c200f42a08523075e066428983dd09ee14a429584351d8e078c4b4820b0f5e191c34886990d86156c00781030115156e16c82af1cf2132a21ac297007a1d341d7852b0a3215042898199016202bc0f1820b00ca040c089808b0693000c00483a507222ea20eac4ab030237c201ec03d053a03843a68519015e105c027831b00ca0a5c39281d503e61c2c1ee846103d507564cb8103086a0462045c191082e022c0be40e18a92186c289408b882e013c18d8e0700fe144c01280cf132d00f628c80b10b02192c0d3808b007a038433941a78b1e16642cf40e18a32013c1d981f3068a02c40578065041629347038762811700bc01681130ab500f62c08519016202bc01e808b0d9d00f62c0864b009e00f4088825d01c2082c1d5834903e60d1422b8e07034e1d8c34c86e6811702c4325806f0722022c377874f0162192c1c881d50ee209723b7c6cf0ce60e44325c76f036a192a3b7cc2b039630623a6c04f0a320f7c2918349053a069236cc7630d5a04cc70f45198db20a5c28c46d98d961d0c36c85cc8e8716844a646d98d9637ac2914519809e146405a80a1068a13d427f81e300fa3b8c4b245198dda07ac2c081e307a61d3428c84fd075e23da28cc74d0dda07ac0f183d3012e02440558039009e105c18d8e7b1bae1b6428987430a32128437546d98b02150436c474d8dda07ac0f183d309c21c9420b804f063600e40558091012e39ec6eb857b09521d0c230870a8e87265c28c83fb019e131c5d847258fe21f7411487e2803f00e400e801f00e9092613b827b04921c22387c2590421041e08384dd019e1c3c2764075809e0c6c012837f00e91c7e6e683991b8d146630d876e8a2b1e7c28c8cd50a2a334a38bc0e702311c3e349845680f3033c03c80b48e1724e4477822912251c1e1fb84488693152430d834880f30644027831b007201e212ec25d0382072c655425d99ce06d468a41d5884a108c383870b03aa072c2cf8c6b04ba32b2385c707195231d468b825d0b1d1c1e0de81c1036a167c638825d19d11bae47c8959044e2702372c96b044a270a367c6cf1942070466946cf839606d468546738ce6072c0da8d0e8ce733740e08ca28c970704611407d814201f203ac0751bc1167e2c78c9f038233222c7c1cb10c903ae07589908ae7027c1114571814216841ef8de08acb186c22b41678796059a2b1c5530e8514d6080858c8a37157c30b447f889e355223ec47d0f1d054623f8151098d13162068d588527187414944358c96192434c8435134605f2231c4b106d61bec3db820886d70484162814c801f003c01c8e6e86cf140427c856886c30f7c2e7435580f63b741df403b80762672167c13f147206fc562429f8d9e0a7a152c6b30f550a863698e0e853706dc0dc8bf0839b0734676423f904a208c0124231818608fa0f3c1e7199e33620f3c38b073633320b0c22502c1078e0f1890d12ae089c4da41e391d624ec49140cb8dc6115c0be80cb1da50776205842318c5065e28284fd0ac9063604b879080c70d0c1a383bf09fe0e0202fce9502b500a62cf85c680132c8c09f806300be29240df81dd0052000c10482590011018e0ee806316762c8c014818d16262e1c09f82f70d561a6417c82fb1706) (ReplayFast.packedGroup 6 0xbc0378e8882c70c7c18c814f81ea111204cc5970b2a200c198883a810f1a6c348864680931b0c37c4021834e070a00dc28f003620e4044882d104a0c6c18e814f0132006c41c8825078a0f841ee8833104e008404387d28043026400d8839011220b441280130ffe1304024881d0dbe0bac0104099810a025c00d8839011220b441287d3093a006c41c8089105a209418d831d0132053e3c2859b104e0a944144099803620e4044882d104a1b1c00987ff078a0f74413809906e21d6c3ab83a90646053c25e8828804312540b1882880370a3c00d87d306b620b44128021097e20a411f816d104e0a961b8830e847f006c3e98021097e209441985891052006c3e98319063e075607681688043209401086751066162400d87d306b620b424d831d1b860dc41ee88268043006c3e9835b105a209424d831b063a13ac740869510660eec2c48db9104e37241d68dc280370c6c00d81d5004210cc41941d5905e060435a88250962004c3ff831d063e209c1e484d10ee61dd43ac86fd0f4a0264745882d0cc220741b5839706a9008600d882f03021ad441284b1027619a400987ff06320c6c18e831f0b2e16241eb866f0a3a1dd43d28355103a19842658db9069e36aa00dc31b063a0c7c00d82c5103a1984010882d104a12c400987ff07560dc4646876d0eba0f1c04c401b904a006c74e883282db0c6c18e85a107b60eea00dc31b063a006c010c82707ba1e1200dc0130ffe16242cb86b309620c7418f8e75079620b4330881d054a1ef43dd875f0f320ec41ab85ba80270c6418d831d063e0cc41d983351d9a209c3e98839075e20cc35983370026207432888250962162473a83cb060620b40ea81ed105e05b471784b308b620a441583230666364a009c337066a0ecc7668839075e20cc19888270fa6008c00d802100260c7418f8661047e20b219bc3b3066a3b3441c87d3058a07e440e423f9cea08fa19acecd051e1b1c2748331104e2094044882d06e212f4414830f904a209c18c831b063a0c7c1c0414f86320c6c18e838309d636646d980b106a2302a044c4b5029d021e3e6830f06320c6c18e831f070612f425a8829105a0c8c1b88d891b36365c6228337066a16142c383e907d602240438dd087673b341d980970706130414743b39d9a0ecc4168839075e20cc198882706320c6c18e88250b120dc40b38db5069e366a1d9c3af1cda0cc41ad83e2875f3b34326828e87070c6418e87af104903e618c831f01f211120b6c31d063e120c240816d0d3a377a0a7c31d063e053a1c0c3231b120ccc060882a86b712dc096428f905e0a3c2368834851f1184147882a86ab0b1433c43318b5a0c6c18e80a907850a3e30d86e2841b0c6c18f80c083330c7c233846b08be22044cb886c825b04b4241415f9b52300c1ad8d8e821b02a4346410781da057a075c4f50a02157401440e18a2e162a065c6d3051e383a03ec0e1124101e603a894308d624b203ac46d08ce24c2031c46d08ce270a00fc2c50605003e03181b318c2043400f800f00b238542e08607082e0c6c22b82fb00ca05f4067807f043d018e007804f1d560e0c2b9403d87be172200fc5490c4e144a007c04f0636018c03e801f001e3b343fe810712b5003e236800e803f003c00f807d00ea018c1138ecd007a11b42bb403d9062013c18d8106801f003c0318075003e3b341aa401f9d9a01f400f83dd00ea003c075846d03d5007e03e80a100ea018c01e800f009e0c6c05a8079068e15146f0801f0a0a13fc05080b50702022c17a813f0e5a23a40758563042a2c5a03cc07d014202d403a8063007a003c2c0804f0636040c03c86930d461a9c6f0801f0ec6028405a80650fca032c0978137004a142c70540cb89da17dc0cc80cb0fea250c48c88f311320c5c1ec830b1c6618c40c0893f057e252c2da847683333adc48b40cb8aa618c439a4079820601f405080b500ea018c032803d001e160420b804f0636032c03c84f709fa066417a83ae833302d447480eb1cf6158c2148bb5158204bc3b140cb8196245c1ea81e28197028417a8103016a01dc6de80650cd6066203cc10300fa028405a807500ca00f40078417009e0c6c03c82f500ee38c406780250fe21fd43ee8553085501e603e80a1016a01d4031803d001e160420b804f0636245c47480eb0ac6078c7718429176a367c03c8e090ade1c7c23a8ce080fb01d40318065001e013c18d871b03e60d142a4807d015e3b4c10680cb01d611ac71883f71221032e0f9804f068a152403e871b02f205b420b810300ca032c14a8118841b3b341aa846d0aee139c0c68e3109da0fec1fb86c7099901f602783450a920e0c0f9871b00ea018c01e800f082e0c6c106807d06623b34236835593a6089c4ae407d89fe13d403e83b303c50cc676681ea841b013c1a2854903e60e0c38d807500c6003c20b83310636083403e806505ea040c71880cf004a01dc2f0407d85ea1b5470d84e900fa19ec356420d922e23a4075890f0ac61ae42cb83cf07621d643ca85bb08d611b448881eb0872246c2c481e280eb00f4027831b00ea0f7c700871b068a083428086d300510836027807507be0d1427f81f302061c6c7008ee307c202c4057874300c6019401e800f0636171c34c86c50ec60c5c74a837b09961ebc4d9846d136d01f608180650d5a))))) (q (q (q (ReplayFast.packedGroup 6 0x4ea00dc2c70956060400d887b060a1fec406811f027507760c9819105ae0ada0edc01303b601847688e7b1d41076e00980b9016e027473d41d593f2277c1e8856c839b150c0ef8e3a834f028477e41998fce1fc42c487f682db06ec23841678c32153a0b2c327022d058e0b1886b08be21720b1c46708c2215a0acc0130cbe198c3114155884610346d1414f883e10742048da6829b126425784a5144504ee0c981910cca0af2096cc2f1a660e946a340fb8d9607a207cc29b0399037632d82db1c81030e03885ca811313c462f8d9d072e313a043c3391b0635ec1c68d84804701c42e3401b858a3932009c20d010e069c0118013010e04a442f845f0035021e00d80890026058a011c4610037004c18c831f0036053c42c401b80461f64009850d09f60c7418f840708ce21b475984e9003604a435786910d8e05fc439848110ea184443482c7095e17cc35886dc8047004c18c831f025a008c0438129018621a442c886d091a03b464a8c89081e368a061c0ed002604a40968319063e030c22e8c9510ee0f9c64384211b45030e01180130252076a043c8c1004703e4009c20d00261184011820d01f5008e74e820d00260c6c043802307da022425e8465110a221c2c482fd05c20d346dd408988ca20f2011c087041a004c011831906361b3404484bd09661bb433680b101ba030c43e8879066616242e88c0881bb0c6418d833105fa17442eb40c386360c741b88255066604ea044c6cd010e08340098023010a122c18d831d0dda030c17580b1052e006c0bf80dd10c20a9435f833301120b541b8825502770d946034089863a0c7c3308089103e3ac443340dd841a117c00940c3841a004c22f80871c5a0834009835b02760a7c366886110ce162417081670549021e043820d0026117c0d3883e810f212410684650025012617384ca8027012400d801305c6012400d86c90027021c00980490036008c04280c303ee21b443a86b50fb20604245831d063e210426585890cc239cc41040c380920b7c00d40138092004c405801b091636f436a8841078a3a74719830b10de21d415f82d10d6616242cb882105c219e43cb85ba810f021c01181590092006c11f874a810f008c0ac80dd0093008c042848b0186012407a81a7097a12cc72184bf10e621d443485ef0fb21aec091864f02fe0b1c1844049860621640618023053a1bb40248087029a3a740ea414d90ea2104042831d063e1f64266817f0cc23a74410830f08c5021e0118319063a0c7c3e1808702aa1334058880880930a7436680490c0a1a6c173868481871d2443981a704ed008e061816d0046113407dc74b0332069c42f40c388c205b204cc3691b21008e0b6802303ba117c04c84bd107d026611a845f08ca135424582b5097e12cc3ea88491086212c3668e550dda048c3278819078a0bcc07d86151d3a19b4423883b01321acc19987810f061a3c37d87390f6a1da43ae845108860ec406185db02ca200c00982c70bda00bc01a87c9029a00b477c42b588be20fa152c66d109907760b6831906360ad40ee8255072e0a942278c42866321542c4885284ab0c6418d831d063e09520eec3a5071e077215ac31b056a0bf41c8834d18a90bf618c831b063e36942278d9285c30c6418d83630ca50a9618c831b063e314c1a68c48853f1f6c25f82d483bb0c6c18e831f18a2113c62c416d841a0c6418e831f05c2216417e886d03ba1f641ad8869108207540b6884f06e20c8c6cb840f01da32120eace2d10ea210418c831f03aa21ba0eec2fd10da0b8442c8023046a11ac439829f1d3a210442c832303ba375442c846b10e613ec18c8503063e0c3c3e1825905490c3e437885906320c7c12f868110ea16240b441dd86320c7c0ee8c411892097c2078c1285fb0b842338858853f0afc14f801b058e21d4302829d04c50b8610882e1034e1d2c15f84bf09661f64434884110ea0c6418e8e9d10de39d44b283dd109d0b8615f848b06320c7418f8681098612f425c84490fb221b4434884101b20604091839f0d061b04170801a847f0bf4315823e860722ec43942eb88be1f5a16ac45f10b507562c481d4856b0c6c18e831f1b7e113c6da41a786320c7c30581a6854b19242b3828f80d222d20eec319063e0774624840d189d008e011821084ef066442c42559b2e113c6c4423f80360a7c43941f79d3221ba06ece1b003500d60bf8123029500be32786b70ced008e06e802f004603d4129820d10b200d418d831d063e11941a68d5b1982357461b8d5f0a4e174c72d83f2806b0c6418d831f08fe355a011c02f01ba0afc721802304ce09fc17282e705a60b7c3eb8867103e006c0bf879b0e620a9a011ce4305ce09342868023063a0c7c714803483b7118442f40358496198416a84cc805f037412f825b04aa0c6418f823f006a113c0ed8cbf186a31fc6a9802f0a7a07dc378876107e213bc77581c71a45076e11f834d006b0c6418d831d1ab635546608c81186e00d429381db1c4207da11fc31906360c7c6ab834d1ab9037618f80dd0816109411f825f04aa320a11fc0dd0846102c18c831f0f86094c6b040dd86320c7c06e87c304a60c6418f84c51aad037618c831f04be095463f840f1aad00de0b886ac800f00dc293838d000e03720e1c61d04ed069e07a8448825704ac15a4187830e) (ReplayFast.packedGroup 6 0x2632064c14517120514119801b001601145be80bf01922b3a0aec04517250176185817b00ba29840bb88b680bb05dc08b8a3b0a4a017400d800b02ba29542e9840d061e17e43d48711063228ec00d800b059a28d472f8a5c861f006c005815d14aa10340b8405d8036002c0bb805d061e292a02ec32100b90c66525805d869a017218bc01b001608cc18b8b8d157e102c0ae8bc4862f08cc00d800b08461034550815d16f90c3e21e811682f705ec1b68359000a01746ed80b2861705dc08d405d8462001402e8a4f06ca2dca118c363061d08665ac81770d4a09e459e81cd043208c20f0c4d909ba0d6452581e1061614ea187c35709ba137c5b9836d03e6292a185c1b5164909ce2a9855711310656143898882e3136426e846d00531194504401b80360b9c172830a8037006c2458171005209cc18540298d3e1a5c343401b891605c40ca801b0052136426d830f13e627ec24b89e4861f0c3c251848d13ed0c3e4f5849113c50c2e01484d909b60c244fd89f3093e231a184c305119612444624305892612ac4fb41958052136c0ca8303860612944504303918a123446140298052136c26f830306f500a601484d909be0f8c18440298d521a5c2e3830f09be136c014837b060a376c1858baa861f137c26d802906f60e4c1c682a3060a376c5c440298d2e0c0c182802906162eac1c68b8886170e841c98b7686130c241ce839317410c265d58387177100a627b850b0a0e376c0144305860a2a1c1ca8baa860b0e9c1c98a7a860713dc26d84df1a960df46fb830317120e9c53a430387420e8c543419589b2136c0ca88d1118e125446c419589b2136c0ca810713c90c0617b84d90d8e196c045427b851609ea17ec2f10c8d0bce253818285e318242ff822e806b064c0c780348247127c0914057846e045a029c05700a50bbe1458e2885db05ac0ad808f012608da091c12308e617642f642eb8a0a13f42b442e98abe056416a813885670b54159813885c7196434242e18a86077c2b3408b8a8a2332009c013011503ae00980ea85bf004c28d403b802600ea16dc0130bf90b66009837e85ab004c32e4029802600a2168c0131345017e009805e843f004c10f40e580260392167c0130e6d0af60098616856f004c31142b580261e82153c0130a610a960098718853f004c18b429b80260fba14bc0131da1049e009812684ef004c242427180263b4a074c01301d1098e0098e0884ab004c62d4249802639ea11fc0131c2508e600986548213004c08442378026375a11ac0131bb100960098024845f004c288420d8bce11e420241f5841a063c0108181045e09640fa422f831e00840c0825918e508361068001032608d40d0822f006606ec69287c71aa108be0c98cb9195e08bc65e42358326063c64e8cf719d633ec019862f03d108360c780ed004107d663681bb18f507a62ea898a83bb0e5c1d28d068387064c0c7828d0385068e0d1846d08c221c20d1c87f08ca21aa0c8c28b1c89061609f843102f9055634e85cc806f05bc01b412189f204820a5c41f02a9001e208800680db01b43924147836a0a6a09dc36f059d04ae07f86bc8147004c10980010145048628085e2820f12b448340ed84b6060206fc4fd0a0a159a036c001044a089c41840018826000201ace450fc100be08181ce80370ba408340018302200415f8001006a006c40786d107c20b9c40b82d30ff6004c3288ecd0ffa1adc000802f0fa205fc177801909fa142c0c785050ea237ac2e58085100a1a8c2c882ed09ae1bec37e872f0f021cec153830104fe09c412487f88037006c1738816803700d415f802f0fa23b343fe82d30ff61d4404282ed0dfa1c0439d801b04fe10da01ac02f0fa2000424584a90cea203a017c2e50301000600080ed0fa1000600081dd0ff604ac76687fd10221afc0c9817f02420b04173826904c6036413f83010e821bfc0174001902e3b343fe80ed0fa20b1c0bf812b0326052c2f487410dfe000413480d900da1fec09d880d093e00d2036cecd0ffa0b1c0bf8121005f051c04287b88003205c76687fd01da1f440bf814b0bd21cfc3cc87390e5e1d0437f873d0f5a0b1c09588110d7e1f2c0c2818f05a61fec09082a7055200bc14c828b053a1f740cb87f9102a1f042aa82370472184c31b85f30be20644000859303462c1c17840018e061c1437b871d03ea000403680df028d06462ba85830b7900be76687fd02fe17a43a086ff0326099c06c802f1c9d052e07687d1102e04ac0c9827f04c6099c16987fb0242036413f8ecd0ffa0b1c0bf8193031e03d472288070ff212bc1418281029620543ee87010036203c3768ecb0ea103b6095819305ca03b4134412b9d9a1ff40fb881703220b1c16187d102561fea0c8c19103d21f441728097040d07a640881f7102e17bc76687fd0d7e05fc106880d0246127c32781e8841b3b343fe817f102207dc40b85ef0d7e04ec3fd81210ca200bc0f4c1e9061104ae0c9819105b204aa0fbc2e7030107a6042875083030644104402f8962200200dc18109561df435a84d10f7e064c16381e90e821bfc00d80d904ce17bc0178677101a194409d87fa83d30b1c0c981e90ff604ec406802f0bde0b4c13141e9887617b416383c50326063c1aa86510b6e19dc40886330b9220542b081c30fba0a043fc413b826e)) (q (ReplayFast.packedGroup 6 0x244124800300760a7c1318e3109961114019407b9d8a01ea0d0c07f040501ee128829d00c201ec29181cd1bce18b40898111057e264c270827f04b60a241e280af041604f403f805d0d4e04fc74980330a76112c245818308da25740d0897a8513379c175899303b6007409e41b98672076a0b8c17117ea33d40dc8cb684a309fc1288289031e06040e282bf0b921fdc3f383c505e63b143f1428986b603d41448091012a08dc1288116851309441ad80b30a6e026c04e828882b70b940ad41bf89c23ae40df4375835613fc28085f504050d6e128829d1db20d6c6308e9300650da629b870f022d0d6e0e2807484a30a742708111022617241ef80af04a213f40c0871b1dc60d6c0d18e930d4e017412d815286b7094414e846708da218a128c5c9015e02c41ef811302220194030829d09c23b6416d829f00ba049c265825102860b5c3e284e30416379c703414381623b8c105825709ea13dc03f81431bce080a16bc445019e091a128c1110066115c27180cf0a02100a10ccb2f16362a4c0b68ac48067119c236803282c7058c058875082c7044c08881810a0a08642e581e10ea21aac27180ab00ba054c0b1420d841a112a0dfc0bd0946129446540e58eaa0b9407241b1815e01720d6c6c505ae196c720868904a2183c0d88137098d015629a805503b206b20a3c0f919622f7c0df8c9e81f303e40a381c9038e2faa1acc07f03850cc666181b519f901ee17580a10ae210cc1ef8541137637ac349869900f508ce1ac8368810302041be4159846605641ad417186622fb40da8be4826704cc3b1412f819e100a01cc13f02e1009601c812f004909060b7824086db129c1b642a788021f0a09ac1350266199a0f3c1e7054e30720a9c44b0892054c23d84ca86e30c0c4f989e50932231a181c48f0605014e0298bfa86df195c29d436d89622252118c23108da11844c78281139102664a9894106a60262153c1e711f90a6e1538025019e0a6a1b5c8fb18350da66a0834d1a690d6e65a8cf1036e34aa1acc35d06a634c21aac89911160a0c4474351891a236a1a7c0c5019e11221a2c07f0ec50c7618e82b48673039c08b428d84b2045a0e1c237004a031408c40eb851a070c36580eb1db2171c322859d05e10cde4908461123d0c9e07a8326866b23fc48d8283129508361068448834b3b640d240c38d8a030a116c22d07360e14617433386d234e2198c1c9037e329a190c713022d0c7e7238ece863b00fc08e431b84e202da152c0f105490c6635186950c8d00ee01d8003019d04be11b812e80f700e403d82d9046a033c22b40238d8a008a0bcc179016505563488154862f01540d44313857a01dc09c42bd815a0172006c01500190a2607481168427168c109800105f61b2c15e80c8801b00341444311846e2142187c30f19960d5c669430f86c614e2185c0cf1c6d0c263c38c8e85ff304c60b838f182900160028344845f1894310822e85d315f406442dd85f608dc0ec42db8d321aac2e342cd859a35e41ab8d72859b0d341b18d7e855f346c68c83851a390a8e2e78964825f04bc02e4289802e087a0a2c2bd028909e61ab8d3e84df3b1c15080f284c71a4c35185ca84af082c157821084831a84243423f998a33fc0da8d2880630b6c0184233998e34ac0da8d0082b306f40e38ca48033005c00c80150aba0ba2071c659027101be17b8159019100b603786e8802300b400880e28463238c46e4187849a0842025c3130096061a116cc2d1a6a0e2c69942198b92376c31680b883df315c4548d47070a34ea0f0c3df1bd5077e17c810100b9076604f805c83ab1b1c73f41d3916e046a0b2cea302c9015602a805100b9022e03f8138800b0014045419d800a220a03bc00500ed066e00285dc831300143a9417d800a37d20bdc0050bc905de0028262819f00140674171800a269a0aec0050c810516002823e818b001406240c9800a1ab202ec00502f9014e13f81d903a61802022c17f058226ac7274031857a191a00dc00500a60d12005cebf06110016005835d0009002e005834d0009002e002837700ba137c2918b910016001426f805d0a46006c53b803109b20f8c2d88b9d074a0c440f7874f171e1bbc17f822c803702c402e400b800a0c8400d800b062e102c0ae4027809a077c7324005808a032402e84170c5a001401383571721009e022805d0c5a1a5c01386a50c861aa406485c5000a136426f81450b662f6431781d5140e23220a2c04500ba18b434b80270d4a190c35480c90b8a001420b84d909be15b43178b9f17b20b745d783750482113c5e240c980ba136426f862d05460f8a022c04501920a74118800500ba0114064828b039a2bdc26f84dd03e62dcc0f08ace819305dc6d040bf8a0213e42b34045804e0c5c05f829d09b213740b88044817f009c18b8b8d0d2e136426e86a516b2191c3198045942600ce2308a0a804f006c005817709b2136c0a2802714ea00cc08c843f033900ce00d800b008a05145be805d02262b3c55080bf046600cc4be86f50e1a03240a2805d02262a841198acf0036002c0228b7d017e25f4378876109be148c5b9828904a22cf2064c00503360622013c01b001601140a28b7d00ba05dc26c84dd0d4a137c0648aa1004e148c5b9844f04ae044c10c8279167a2d6439481cd0eca2bdc144826f08ce) (q (ReplayFast.packedGroup 6 0x376c09d85510aba1b2c4d7818b0036186c00c803680c701cc01dc6cb006202c42e5859d0d56098c055803b03c200342ae8091000e0a842918e35010e0bf43f78e9300c5021e0ac872305023a4c03a881b08c2105201dc03b001a38d40038147007600c403ec091000e019e18e865700cd01ce0038726807700c436580b10b961674006800700e600c404886cb03c202c42e58745001a148c71a8ddb000e081401d800100fa03b43f3407d855e07bc10a8d011a0a0e6467e403b80621b2c00380b10b96167401d800c80e7060401d403d8a6e00f2018c031010d01ae0fe8e18808b3a4c118853a806300c4108403b8aba1b2c07d4031801a001c150806b00620b941698751039a379c01d80af008a264c1058073027a0d141184073827e06dc0de8ac48063001c150800d039a00c436581e10a461574035862d0ea2082c2e781150b8602bc03e864705e215fc064817500e504563848115028500c6006862d0d96078410585cf0f5e157c2ae8751000e04e426784cb00620b543bc8201052d04e631686cb03c2082c2e78965015e170c3d78751000e055c03e8647027215fc1a480c882731b2c15b81e5033501f600386a705be080403a406b801a18b4003820b027200340a983df0a46055403e81cd00d5055629181cd00d600bc19b406b80d60d3411f4153800e082c09c81cd1bce1c240a981550a4603b403e41558ae20b4c2fb4153839a001c36581e10a4603b40a1c1cf066d03b60ac80ed00d504e631a83610bf504560ac81150e460a044c283cd12fd04560f381c7045903ee16f82fc81db0d2c11f406b8662349a006c00d00d6229c048800703020c72006c087001a01ac076820703fe060417b80af000e01d6030807481db106c035800d02aa0ae40c0824503b501ae169800c80a722fc14288a4801b0034035800700a60dba006c8a70019039604d820280771c2401d8118801b0034043403d8166045404d809d0549009601e8024810f001c45a406f920223d41418908801b001c03782fb082638642d1809f001a07ec03ac065038501be3c8806b000e0a844cd8021008b14ec081811901b203d403a8945120a248448a8895113a1adc1b6804480d7001c0d240678fde018e23087ea807b0cb416382c11215009644d8509111d004e25684b11429001e14c8e9d000e1b1400981810186009404b8091012a02c402b823703a603d434582e3098d0096108801385ce001e74e806304fe001c00981a7004a060474c80e50422024404a805701b200f405685c31bb608242e7806b132603d4267806700de38d471282cb010e27ec46389b3134a279435b84af008901be74e84cf1bce01bc7258ac080cf24844a2889500ce2452037c4cf02e2235c3d1837080d7084404a81810122015c0728e991d3a157431d855f00de0bec0fe82dd04260314159403d8026009410880950302024402b803b81ce076a012c007004a0a74175402580260094048809504a1009600980e5017205e40a14013800e00ec009821101621e340558091022601940308025037218fc2af81ad02b900ee74e82eb01da1b2c0a94013800e07346f3811300ca018474e806302b600f40428091016202ac1248ddb000600ec00982630272132c16b89bb1d8a08cc12d87c3137e24b41128966807b00f400385410a4618b4105815b039a379c089829d05a6050c4c980030012080c1a6806b17362b441d286e8807b150400381cd1bce018c05a809b007a03ec146403d8a4618b41058e9d0b9e259401e823282b7044c04b812702b5054e31d8162807b24844d9822512c5001e0a98091012a08d40c088a700ae0c9c0a985c9012a024411a8181046e0b6c15e803d114e3a6404b8e9d00c608242e780070b46204c3b381c5026e24844a28895122a132c033c2c7010d001e0a9803d046a08242e785c9012a02440c0823705b60af445380571d32025c0428e9d00c6171c35780f5049e001c71282cb0ed5001e267811f000e27ec4f288c7124226cc4b184af00cd001e0438533115a001c4a28895058e2452003c1c5039607241ba8bf9182230346078007180908d604a80911d3a018c453823504a3096402b41538ea2054c10840298052284a0a9c2e50b920b6c0a1c2591166150410585cf04b6096474e8063022202bc02e829f028601fc0a984cb052e1ebc06782508537006415e406f83021b2c0378ac1059615fc064800906ca291a128c7c313c908d60c781c50fdd018e14c80628373021416d8ddb000506b6355829a827308d422b402d872e00b2031c4e100c61b141288097012202540dc818100460b3c0d682f31bce0b7472385df0a52005c171813885e70b3c4c984e1035a1e9a167c181059e18fc72042898162030a128c21103730b9c031407b85ce181401182cf1c81018e14481b904a20f1414e82eb0122025411b82f3012e01ec74c84e104fe045c07a84cf037e0ce4712846d00c60b240c143399c6a05c403a41b984a20a7417582890122025411b82f303710a2614482f3853a01ec128811305e600961758061012202ac04281cd1bce18b44c98003004a1e9a179c07b12d2094414e82eb039a076c00e8de7051b264c09e407b84a20bcc14e82eb0122025411b807b05190bce03d828984a20a744c980b311a6026c09e407b84a20a7417584e100c20444089862d00f6021405880ab012e) (ReplayFast.packedGroup 6 0x67c223806900c2013429d81a30376023412083f9149a0b64105404d800e261c145829d033e111c088804d034606f4046404d888e01a403280610a76013404fc09f0356338c0da8d128357072c0e08ca6809b38ec2a381ab0099064e0c98217037b0fe43d88296837704fc56e81bb178d04c63d88131052d02360468a1b08ca287c11d8a188373165c11e419f888214b46f68ee3116505c63428171032104960cf8670808f1dec6a6400b808e002c46388df09362362086c93f1232252c4948925024a2422023c047021901ee209807a836f122c3d741a5800e1fc20a6c50f062100e60f8814d007104363a381a480a33184086805081f30c3c07c86ce835b025c02ac2e500a906ae4cf81a90436033c13b404f809e0ee2054cc6d15d631e2052c88d014a02a41a141a78f3a353a0d2c9fb093a288a0d0c0ad1d79067e0eb81cb17c1041e6598d3903a22fca033c30300ce041a08ac06b058204543f9822512a9045611581148147028c6ef419b84e202ca028c5810352204c02883c282b3030c2358158832b00241b2836314b1029e19280a6817b065405e414f94422522071c14f01c5041e181810706e1065620e841f1af9052e5ff83651aed038e0a58dad0816372a05ecd87084635da033c371092a12b446c403991be125c46c4013802602f2014c033005100560d580390cb6067c09f81ab03520c5c01c8015002e038a029c05306a9006e00d806680a7014c14382811155057e191815e832308e4342418b845e39a20bdc8b9137a127c4e2410b88ca247a053c3b700b9016e08580a700b505c634d854e82c7030c165846902b1010e295804282b30b240ac416182060ff422c81ae82bb057449b845f1259057623084671255056e6f78c6108a611542a5858c829b0534251835082b305644d082c513a9030e0ad80c3138a0b144cc415b81860b1c16089a8820f041c4684159859222fa0abc3bd07821694192415585a212220a9c8f704ba0e24339410584f20e2406e40cd85f2041401bc0cd006d051e339825d072e192a07cc34d036a343203ac07501f1051617f8309072e0e94642413982720dea0a1c04d043904f62f589230aa62492096c4cb048d01ce039812c8277349c2128c76827315e4174412783e6144c2d489ac824304841998d3482430d741b18d48821304246b4834d1ad90456480822911cd04261ab83631ac503ee0ee8c2880eb156403a89d281f301d448b40ed8aa62422039c0731d1e30ca039c38f01d901ae039806b045615ea076c397185903ae27f84f70acd039637587de81bb25bc65d407380e622f2068c91112660b1c44840cb98e633bc20c8cf280db104c03640c3915e235416188b8813f33d46a781bb196d021e13988e10ab2225a03ec5ab1a5a18bc697407b84aa088a03ac5570aa62462039c57b044a228a035c57b044e227a026c99f009a266c04f822080c7112c22484b30809017e20382a680ab060402f404789520c12022c18105d900f6283812080770bec0ec4039833e00e2018c0d307fd008e4ab80471219004e0df801311a1006e0ca8979050a270a00cc449089612ec20240079d3a001a006c1611361001e00380191caa003400382f9020200ec003801904c61b82006c007001a006476c86e0801b0064006800705f2006c2798537004613d402a819080470c7c2b4401b801a001c00d80af1326077c011820b04ae0682011c00d00360bac00380af03be049c1ef810105f20a7c04080650196170c1e2862d1c32379c0fd821f1c8e034c062852904220afc08c87c3089209fc26387af13ca26c41b8818280370064384800704c6003417c827d0a86106c02a4019804600c400d800705f2187404b80ad0122064c04a810900ba034412480eb0d96170c00c80c88063001c00d80eb0046001c00d861d0d96064c17c85c3019205ec15b857f0415006e011800702020be400d8031000e040417c802300770af4058828b1c4d00c601e8ed90046001c080800d05f2082c01d803109fe13cc02a827a807b008c00680071326040417c803d0037006c15e82ad0562082201ec10103260be401d82bd01a20924145812a8077082c01880b311a60392018c193015e06c414f807f024e2542011c0070326090c0ed401b84160aac108400d8522001e00680070036024403487150639006e0068007051d0036003800d00c60b9c01181810036379c01881cd0079006e006800701860b9c0c0801b01220254039401b801a001c150801b00c6008c06182e703021b140f0803d0a4602bc01d804480cf24c4478891080c700340fb807b001900c604b86c505f6386474d8e251bce08142ef85430b1a391c00b852905c60c4a00dc06700c6024400d800700620bac18e403180c602c40184067803600342ae855f00ce0bec20985a300d60512033c01b1c6a00340318091000e0a240a3806680c71e4c006403b93260d9c353853f0c5215a4294820b01ba0d1410140318186003200dc023001b00c40488063001a170c355801b0075018e003801b00620254048800d00c602c417582b480e702c415a40638b961a64018800d0036024401dc00705d61c9c0558074806f034402e401b8062025c00686cb0aba157c00d82fb0b46379c03585cb0bbe163414d82128037006c018803b00f9006e0068031012e1b2c0f080630b8600ec0038e3501f2)))) (q (q (ReplayFast.packedGroup 6 0x3940358059064614cc2568c0306e63422009c0ad012a02440c08057041205dc0738001002607e418981d5002b05643b5401389ca074c29782bd0302000400381e301ca1dac1918051002601c400b8055002a0cfc0b84013899a04dc012400b86d20254048800700020a64008818100ae0a7414a823703a60af4056820902ee261c1f1800b0d16004c09b81f900ce00cc0d3401380b6030c009814a80670004003804903d60cf40194011930e0a5412c802d00ad002e1b4800707c6024404a80ad010a261c14a8299078a000426784c700e20b9c0c08209046e015c0bb82bd03a6036408f815108f60b8c0d0800b0d5e029400888ac80b7058c05e4055830214bc0c840538a6e0592028c125020d01160448073008a0512026c03b122223b4448892f01a206e2024c0e500d6078c256815e802f0f7400a877706820c0400b401b81e600ec00d80e51a59011621680e480771b6c07b403780020a7c0974019800e0f8a001c06900021fa414f4001800603bc000806100ca06b2000c00301de0124049808f00ae289c07e80011db6011408e850f04b6006201ac06500c20be40e1818f00d209b40668021006a0a5a008c1e303d6052403540038022001c0018181006e0194034803b01e6024411b8ea48077004401b80b100d2000401e4037802202440018181012a03d402b400381ea00dc183803700220214000800701220254001811d00c201a405580b10232070c07e81030a0a13f4036803b0ace0d7a01dc0b10a26049c28282d8806f03d401d402b801200ac1b280368077004404880850002000c01d81110156017412d82d31b2a0d3c4b68448807b0484007809880770a5414c829d0002004404a8091000e015c0cb802d80da22b200bc3430312005c32c8312802300ec0088181007a05cc04d809d005900f601d804d016600ec008800101ea046407e81030302019411b803d0c06083c13081ff049500f61068265057600f4125404d82023682008c055002202bc02d40118076004402a80690002001c28c804d01ea3a9430580fd062a02fc031404d8ea200443c4804d03be00ec02a830d087201a40328061000207cc07a82d3023208dc00fc00701e6082c42281ed010606a4010810900a60cd42dc860d00de1acc2c481b7003d004602a804d007601440ef803b00aa0044028c06102e6026c08c875101d1004601d801102ea3682008c055000e02d41f1875100d20194030804d007600040d8817d0ec6070c07e82e70022014403a83150c1602fc1354075800e03cc010853a80b700ec4ba4055807622d2026c16b00763682023c0a91aa2011c65c403b84220a5412d82bf000e000402480690222044c225844900aa10e4259820b009a1e242e7803b053a0a2c4c3824d05a6266c02d82a303c6048202dc049022200ec03481130002101c00380af036206143538219001e078c749876f0119015600080490226112c2458449057e001c034811104fe101c105804d007601541e281b10d4e04fc4cf8837053a261c10c800f03d63a4c0c1853b00ea03e202ac751000201a400380b503b6028438382a303e6078c119404d8416095c23d80d30115012607a88b2806f290c52f81e9147100461f18379025900060088001033e03d477184f905de046407e826a805b03a408c40118022000408d80ff01fa00b41244011916a000600080970022019400080ef00c20152008c0010022023c04980ef00ae00b627e8dec8023000407788b2800303d40004005800a3192005c15b00b500166718dcf005a3702000c005022e03f4000818101fe092429b4001800a045c07f80fd080e001c14e8299052a00040058249032e01b40fa400185ce0a5414c82bf000a045c07f80fd1cd6001c0058249016e000403681a50f9e1f8c0cc83c50b2e16fa005c8b3000b00140cf82691dc613dc0c08211041225a40ed80ab0e5a00da002c00b085e01940308111002238c406086930d361a9c002833b0cda3b8c27e82d100910046173800b057e0a7414a804d049a01a4316842f00ca01840888407002205bc4cf80d7049204fc35082f70d560bec00382190416078c2fb81470a7605541df808c8023002c217819f080e0b4c126811102620a2c14a829d057e001c034862d00c23b8c26584f509ee06bc1a380110d2a13942b9807706f6023447b8087014e0d4c6a140a7820a04f2043c15303c500460308ee309ea0d1c14584f9053a18a403481af022204c470e84f7052a001c316827f09da19b406480b1027216bc105884503da0a5c05d8011011a0dac444813d01ba0e5c13c4011800e021c046864b04ba19cc008802d18e1023604680a708ca224c49e8927126a39d449c40a79296251c2c4810c811b042c4924087827a051c03a8087029e05fc3cd87390e5e3a0c15480ec80ef0cec0508157014e0f0a026c4fd1dc5002e0328111033e111c145800b030201341fb8271052e09a441b813301a901360cf844704d220dc0c9400b800e261c14a819f088e0f94088827f080e093402683f507ee01dc1738069000e048c005407789ce0f742698e011dc5002e005808d00ed048e03681f50f9e1f8c3f681230fed023609f8add168e2acc0b68bc680ef0a5c03282710ec601dc250404d833e111c088808d05ce0132046c4e709d23b8c057869909f213f4067829f080901360038987053a) (ReplayFast.packedGroup 5 0xdc2b24005802202bc002812b00ca001c034800301be070c13780eb017e03cc0008ed5016200bc18580130a5218e431e82e10e42062c03d80c90c0a04d40be80150cce002c4af8019025211f4039800f130224740068960801f003c00b401585a607fc103400b802201a40038003002614a417080af017e01ec002826f00d60004072812b00ca037c0e180eb01e618e4390863d0192181409a817d005e0c2c76a80b10cce257c005812903c611f40a281690646038420780db0a4203ec6c68c490096365a009c01100d2001c00180f3015e0014095806501be070c00e80bf01620c6413b8027052609ac250817c801f04ec065802308be0a044c1400b81ca119c0f54003800a002c0818119002202bc3b180c70006013c034800f0162019409583c50002001c13b83070b020364010802505a6097c173864900fa01344a589191132242425786f30875002e0088005000600040f983dd036601a4010815c800700440578069000a04ac00080130206073c3b1800b02c23a4c0608119018e008430f80030805004e00880af01620194002812b0026043c0be80c5004a094c00f83270029007e0348065006a11bc13a807f0d4618940518e66802b0014095801100ca02c4057801302fa0094173825f003e0052012c18106b2081a00fc06900ca04ac2098024802b001432480110026043c18380690002001c00d8029002202bc000829f033a1334071401380220194002800102320bbc07e8013065e13e4296826a8027001408c80fd05de0c1c00880af016201a4032812b000e004c00a856b04ee266c0b3801f005301b4458401f83860bc4100820a802b00140008011060e02bc058806900ca04ac003801f0302081c0e181fb03fe005200fc0050022004c1778307015e02c403480650256000416982e71372007c0e14013823203f40b582ef060e01a4032812b0002001c324826b04ce053402f80130035009600981c2802b22c439581150599004e0fd81428023001408d80fd023a37fc09580070022005407880df0025005e22f891e802b00140958dff023603f4008811d0002001c18380f1065222d40168248802709240cd40119cee1c541244005800200147518001000a0104029400b89a600c40604005800e261c00580af0222001c0588751053e0174089829900020a741458295041601fc14b80cf12d21e4c12d87c3007600441ee8081099a00143d7817b123a279c11580468023132401480790f8a030404f800f028200e2005c00705320a741458295130e0da404880950022060411b800b115a08241ee85cf03a60004009868b002e07e400a40178a2a0004003804903c6)) (q (ReplayFast.packedGroup 3 0xfc073831a8013000c12c8320800b0c84001c00302ea001c005800500d203cc004863f0232097c4b4400980d2001c07986990d4e261c32340058016000c0ba8001000e046c195824f0086002400281d301e618ac0158423146d002e001817505f20bec17a8001000e002c03280690162003408c8ee90036004400783290011003e211800e8023097c108400f86c62f52006c00b00ca0004194800b022602c403480030422096c003820b149a002417d82f5000201140c3800d027e0ed410c400d800e078a005c00302f200040208194800b05d43994003800e004403480af000603cc05f80df001626ec002400b8206) (q (ReplayFast.packedGroup 1 0x40018007000a01a406f800903b603f438b40098002001c4c34001800a0004751800500d2000c01e4005800a000c39340058012060400180b9000a) (ReplayFast.packedGroup 0 0x31a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19690 : (runProg 6 (evenMask 217) (s19690,get4 s19690 0) p19690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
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
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h36 h44 h72 h76 h82 h86 h88 h90 h100 h102 h108 h118
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s19690 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4334 u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 Z1059 86),Z5824,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2133,Z6836,Z2133,Z2133⟩,(R u90 Z2998 90)⟩,⟨⟨(R u65 Z238 65),Z4716,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1399,Z6088,Z1399,Z1399⟩,⟨Z2342,Z7098,Z2342,Z2342⟩,Z3222⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5247,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1629,Z6270,Z1629,Z1629⟩,⟨(R u113 Z2531 113),Z7336,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3458⟩,⟨⟨(R u15 Z762 15),(R Z5618 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1922 u102 102),Z6556,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2745 113),Z7708,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4492,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1179 u88 88),Z5862,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2149 44),(R Z6910 u82 82),(R u44 Z2149 44),(R u44 Z2149 44)⟩,(R u127 Z3057 127)⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z5095,(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1452,Z6132,Z1452,Z1452⟩,⟨Z2359,(R Z7178 u82 82),Z2359,Z2359⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z621 15),(R Z5281 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1712,(R Z6360 u88 88),Z1712,Z1712⟩,⟨(R u49 Z2548 49),(R Z7486 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3548⟩,⟨⟨Z922,Z5661,Z922,Z922⟩,⟨Z1941,Z6604,Z1941,Z1941⟩,⟨(R u127 Z2840 127),(R Z7752 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4600 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1260 u26 26),(R Z5974 u88 88),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2182,Z6982,Z2182,Z2182⟩,Z3115⟩,⟨⟨(R u1 Z423 1),Z5147,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1503,(R Z6170 u82 82),Z1503,Z1503⟩,⟨Z2390,(R Z7218 u82 82),Z2390,Z2390⟩,(R u63 Z3274 63)⟩,⟨⟨Z689,Z5307,Z689,Z689⟩,⟨(R Z1812 u100 100),Z6418,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2623 113),(R Z7532 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3618⟩,⟨⟨Z977,Z5735,Z977,Z977⟩,⟨Z2028,(R Z6668 u118 118),Z2028,Z2028⟩,⟨Z2884,Z7812,Z2884,Z2884⟩,Z3880⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),Z4664,(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z6028,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z7020 u118 118),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,(R u127 Z3164 127)⟩,⟨⟨(R Z484 u26 26),Z5190,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1539 90),(R Z6222 u82 82),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2454,(R Z7275 u82 82),Z2454,Z2454⟩,Z3326⟩,⟨⟨(R Z721 u80 80),(R Z5474 u102 102),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u36 Z1831 36),Z6478,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2691,Z7622,Z2691,Z2691⟩,Z3697⟩,⟨⟨Z1016,(R Z5796 u102 102),Z1016,Z1016⟩,⟨(R u72 Z2076 72),(R Z6754 u82 82),(R u72 Z2076 72),(R u72 Z2076 72)⟩,(R u113 Z2946 113),Z4202⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4346,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z5839,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨(R u44 Z2137 44),(R Z6854 u118 118),(R u44 Z2137 44),(R u44 Z2137 44)⟩,(R u90 Z3006 90)⟩,⟨⟨Z265,Z5058,Z265,Z265⟩,⟨(R (R Z1420 u12 12) u26 26),Z6098,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2347,Z7133,Z2347,Z2347⟩,(R Z3227 u118 118)⟩,⟨⟨(R u79 Z555 79),Z5256,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1654 u88 88),Z6284,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2535 113),Z7358,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3489⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5636,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1927,(R Z6564 u118 118),Z1927,Z1927⟩,⟨Z2767,Z7733,Z2767,Z2767⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4528,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1191,Z5871,Z1191,Z1191⟩,⟨Z2153,Z6922,Z2153,Z2153⟩,Z3068⟩,⟨⟨(R u79 Z346 79),Z5120,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1471,Z6140,Z1471,Z1471⟩,⟨Z2363,(R Z7185 u82 82),Z2363,Z2363⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z646 79),Z5290,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6378 u88 88),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2569 113),(R Z7503 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3560⟩,⟨⟨Z964,Z5692,Z964,Z964⟩,⟨Z1946,(R Z6622 u118 118),Z1946,Z1946⟩,⟨(R u127 Z2849 127),Z7763,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4616 u102 102),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1277,Z5990,Z1277,Z1277⟩,⟨(R Z2186 u108 108),Z6995,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R Z3121 u108 108)⟩,⟨⟨(R u65 Z440 65),(R Z5163 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z6186 u82 82),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2397,(R Z7235 u82 82),Z2397,Z2397⟩,(R u127 Z3294 127)⟩,⟨⟨Z693,Z5311,Z693,Z693⟩,⟨Z1817,Z6436,Z1817,Z1817⟩,⟨(R u113 Z2634 113),(R Z7549 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3635⟩,⟨⟨Z982,Z5741,Z982,Z982⟩,⟨Z2032,Z6692,Z2032,Z2032⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z7828 u118 118),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,Z3885⟩⟩,⟨⟨⟨(R u76 (R u72 Z184 72) 76),Z4676,(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z6042,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u44 Z2254 44),(R Z7036 u118 118),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3177⟩,⟨⟨(R u76 Z489 76),Z5211,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u90 Z1545 90),(R Z6232 u82 82),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z7291 u82 82),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3375⟩,⟨⟨(R u15 Z741 15),Z5491,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z6494,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R Z2697 u100 100),Z7649,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3719⟩,⟨⟨(R Z1020 u82 82),(R Z5800 u102 102),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2089,(R Z6765 u88 88),Z2089,Z2089⟩,(R u113 Z2956 113),Z4226⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4358,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z5846,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2141,Z6878,Z2141,Z2141⟩,Z3012⟩,⟨⟨(R u86 (R u72 Z276 72) 86),Z5066,(R u86 (R u72 Z276 72) 86),(R u86 (R u72 Z276 72) 86)⟩,⟨(R u76 Z1428 76),Z6110,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2351,Z7155,Z2351,Z2351⟩,(R u127 Z3248 127)⟩,⟨⟨(R u76 Z599 76),Z5261,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6302,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2540 113),Z7380,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3496⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5645,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1931,Z6576,Z1931,Z1931⟩,⟨Z2806,Z7738,Z2806,Z2806⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4542,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1205 u8 8) u22 22),Z5891,(R (R Z1205 u8 8) u22 22),(R (R Z1205 u8 8) u22 22)⟩,⟨Z2168,(R Z6956 u88 88),Z2168,Z2168⟩,Z3086⟩,⟨⟨(R u72 Z392 72),Z5134,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1490,Z6148,Z1490,Z1490⟩,⟨Z2368,(R (R Z7203 u82 82) u88 88),Z2368,Z2368⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z657 79),Z5296,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1765,(R (R Z6394 u88 88) u118 118),Z1765,Z1765⟩,⟨Z2594,(R Z7522 u88 88),Z2594,Z2594⟩,Z3591⟩,⟨⟨Z969,(R Z5718 u102 102),Z969,Z969⟩,⟨Z2002,Z6638,Z2002,Z2002⟩,⟨Z2859,(R Z7768 u118 118),Z2859,Z2859⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4634,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1318 90),Z6000,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2215,Z7001,Z2215,Z2215⟩,(R u63 Z3128 63)⟩,⟨⟨(R u65 Z449 65),Z5174,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u86 Z1528 86),(R Z6198 u82 82),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7253 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3298 127)⟩,⟨⟨Z704,(R Z5445 u102 102),Z704,Z704⟩,⟨(R u36 Z1822 36),(R Z6444 u118 118),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2647,(R Z7565 u88 88),Z2647,Z2647⟩,Z3661⟩,⟨⟨Z986,Z5749,Z986,Z986⟩,⟨Z2038,(R Z6702 u118 118),Z2038,Z2038⟩,Z2912,Z4130⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4686,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1345,Z6058,Z1345,Z1345⟩,⟨Z2300,(R Z7050 u82 82),Z2300,Z2300⟩,Z3196⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z5218,(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6246,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2518 49),(R Z7313 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3412⟩,⟨⟨(R u79 Z750 79),Z5506,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1873,Z6534,Z1873,Z1873⟩,⟨(R u49 Z2706 49),(R Z7671 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3756⟩,⟨⟨(R Z1044 u22 22),(R Z5804 u102 102),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2107,(R Z6794 u88 88),Z2107,Z2107⟩,Z2976,Z4242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4436 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1142,Z5853,Z1142,Z1142⟩,⟨Z2145,(R Z6901 u82 82),Z2145,Z2145⟩,(R u127 Z3049 127)⟩,⟨⟨(R u15 Z320 15),Z5071,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 (R u76 Z1434 76) 90),Z6122,(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨Z2355,Z7162,Z2355,Z2355⟩,(R u127 Z3252 127)⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z5266,(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6346,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2544 49),Z7424,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3521⟩,⟨⟨(R Z887 u22 22),Z5656,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1936,Z6592,Z1936,Z1936⟩,⟨(R u63 Z2824 63),Z7744,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4552,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1248,(R Z5962 u82 82),Z1248,Z1248⟩,⟨Z2172,Z6972,Z2172,Z2172⟩,Z3099⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z5141,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1496,Z6160,Z1496,Z1496⟩,⟨Z2380,(R (R Z7212 u82 82) u88 88),Z2380,Z2380⟩,(R u63 Z3269 63)⟩,⟨⟨Z669,Z5300,Z669,Z669⟩,⟨Z1782,Z6406,Z1782,Z1782⟩,⟨(R u49 Z2609 49),(R Z7528 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3614⟩,⟨⟨Z973,Z5728,Z973,Z973⟩,⟨Z2009,(R Z6648 u118 118),Z2009,Z2009⟩,⟨Z2878,(R Z7792 u118 118),Z2878,Z2878⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4652,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1326 90),Z6018,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2240 u108 108),Z7010,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3153 127)⟩,⟨⟨Z459,Z5183,Z459,Z459⟩,⟨(R u86 Z1534 86),(R Z6206 u82 82),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7265 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3317⟩,⟨⟨Z717,Z5457,Z717,Z717⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6456,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u36 Z2667 36),Z7596,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3680⟩,⟨⟨Z990,(R Z5790 u102 102),Z990,Z990⟩,⟨(R u36 Z2047 36),(R Z6712 u118 118),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u49 Z2930 49),Z4168⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4700,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1390,Z6070,Z1390,Z1390⟩,⟨Z2327,(R Z7085 u88 88),Z2327,Z2327⟩,Z3201⟩,⟨⟨(R u90 Z504 90),Z5240,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6258,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2527 113),(R (R Z7318 u88 88) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3420⟩,⟨⟨(R u79 Z754 79),Z5601,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1912,Z6542,Z1912,Z1912⟩,⟨(R u113 Z2738 113),Z7694,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3762⟩,⟨⟨(R u86 Z1051 86),(R Z5812 u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2116,Z6815,Z2116,Z2116⟩,(R Z2989 u26 26),Z4318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4336 u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1075,Z5825,Z1075,Z1075⟩,⟨Z2134,Z6844,Z2134,Z2134⟩,(R u90 Z3001 90)⟩,⟨⟨(R u65 Z239 65),Z4721,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1401,Z6090,Z1401,Z1401⟩,⟨Z2343,Z7101,Z2343,Z2343⟩,(R Z3224 u118 118)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5251,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1630,Z6278,Z1630,Z1630⟩,⟨(R u113 Z2532 113),Z7340,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3460⟩,⟨⟨(R u15 Z768 15),(R Z5619 u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1923,Z6558,Z1923,Z1923⟩,⟨Z2755,(R Z7710 u118 118),Z2755,Z2755⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4518 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1180 u88 88),Z5865,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2150 44),(R Z6914 u82 82),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u127 Z3061 127)⟩,⟨⟨(R u79 Z340 79),Z5099,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1464,Z6134,Z1464,Z1464⟩,⟨Z2360,(R Z7180 u82 82),Z2360,Z2360⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z622 15),(R Z5282 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u36 Z1723 36),(R Z6362 u88 88),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u49 Z2549 49),(R Z7491 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3550⟩,⟨⟨Z926,Z5662,Z926,Z926⟩,⟨Z1942,Z6608,Z1942,Z1942⟩,⟨(R u127 Z2841 127),Z7755,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4604 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z1264 90),Z5978,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2183 u108 108),Z6992,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R Z3118 u108 108)⟩,⟨⟨(R u1 Z426 1),(R Z5158 u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1504,(R Z6174 u82 82),Z1504,Z1504⟩,⟨Z2393,(R Z7228 u82 82),Z2393,Z2393⟩,(R u127 Z3291 127)⟩,⟨⟨Z690,Z5308,Z690,Z690⟩,⟨(R Z1813 u100 100),Z6422,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2624 113),(R Z7536 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3619⟩,⟨⟨Z979,Z5736,Z979,Z979⟩,⟨Z2029,Z6670,Z2029,Z2029⟩,⟨Z2891,(R Z7813 u118 118),Z2891,Z2891⟩,Z3881⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4666,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u90 (R Z1336 u82 82) 90),Z6030,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R u44 Z2248 44),Z7026,(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u127 Z3165 127)⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z5192,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R u86 Z1541 86),(R (R Z6226 u82 82) u118 118),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2478,(R Z7287 u82 82),Z2478,Z2478⟩,Z3352⟩,⟨⟨(R Z723 u80 80),(R Z5477 u102 102),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z6482,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R Z2694 u100 100),Z7643,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3703⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R Z5797 u102 102),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z6755 u82 82),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,(R u113 Z2947 113),Z4210⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4348,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),Z5841,(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨(R u44 Z2138 44),Z6859,(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u90 Z3007 90)⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z5060,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z6102 u82 82),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2348,(R Z7135 u118 118),Z2348,Z2348⟩,(R Z3228 u118 118)⟩,⟨⟨(R u79 Z556 79),Z5257,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6286 u118 118),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2536 113),Z7359,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3491⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5637,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1928,Z6566,Z1928,Z1928⟩,⟨(R Z2775 u22 22),Z7734,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4532,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1200,Z5879,Z1200,Z1200⟩,⟨Z2155,Z6929,Z2155,Z2155⟩,Z3071⟩,⟨⟨(R u72 Z380 72),Z5125,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1478,Z6142,Z1478,Z1478⟩,⟨Z2364,(R (R Z7186 u82 82) u118 118),Z2364,Z2364⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z647 79),Z5292,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6386 u88 88),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2570 113),(R Z7505 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3561⟩,⟨⟨Z965,Z5704,Z965,Z965⟩,⟨Z1977,(R Z6624 u118 118),Z1977,Z1977⟩,⟨(R u127 Z2850 127),(R Z7764 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4620 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1287,Z5992,Z1287,Z1287⟩,⟨(R Z2188 u108 108),Z6997,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R Z3122 u108 108)⟩,⟨⟨(R u65 Z441 65),(R Z5164 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z6190 u82 82),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R Z2398 u102 102),(R Z7248 u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u127 Z3295 127)⟩,⟨⟨Z694,Z5312,Z694,Z694⟩,⟨(R u36 Z1819 36),Z6438,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2635 113),(R (R Z7550 u88 88) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3637⟩,⟨⟨Z983,Z5742,Z983,Z983⟩,⟨Z2033,(R Z6696 u118 118),Z2033,Z2033⟩,⟨(R (R Z2909 u88 88) u118 118),Z7839,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z3915⟩⟩,⟨⟨⟨Z194,Z4678,Z194,Z194⟩,⟨(R u90 (R Z1340 u82 82) 90),(R Z6046 u88 88),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z7037 u82 82),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,Z3188⟩,⟨⟨(R u90 Z495 90),(R Z5213 u102 102),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u86 Z1546 86),Z6234,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R Z2504 u80 80),(R Z7307 u88 88),(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3376⟩,⟨⟨(R u79 Z747 79),Z5492,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1837 36),Z6510,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2698 u100 100),(R Z7650 u118 118),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3735⟩,⟨⟨(R (R Z1022 u82 82) u88 88),(R Z5801 u102 102),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2090,Z6767,Z2090,Z2090⟩,(R u113 Z2958 113),Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4360,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1129,Z5848,Z1129,Z1129⟩,⟨Z2142,Z6891,Z2142,Z2142⟩,(R u63 Z3025 63)⟩,⟨⟨(R u72 Z284 72),Z5067,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u76 Z1430 76),(R Z6114 u88 88),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2352,(R Z7156 u118 118),Z2352,Z2352⟩,(R u127 Z3249 127)⟩,⟨⟨(R u76 Z605 76),Z5262,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6310,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2541,Z7392,Z2541,Z2541⟩,Z3498⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5648,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1932,Z6580,Z1932,Z1932⟩,⟨(R u63 Z2811 63),(R Z7739 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4544,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1208 u8 8) u22 22),Z5915,(R (R Z1208 u8 8) u22 22),(R (R Z1208 u8 8) u22 22)⟩,⟨Z2169,(R (R Z6957 u88 88) u118 118),Z2169,Z2169⟩,(R u44 Z3087 44)⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z5136,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1493,Z6154,Z1493,Z1493⟩,⟨Z2375,(R (R Z7205 u82 82) u88 88),Z2375,Z2375⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z658 79),Z5297,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u36 Z1770 36),(R (R Z6396 u88 88) u118 118),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2597 49),(R Z7523 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3601⟩,⟨⟨Z970,(R Z5721 u102 102),Z970,Z970⟩,⟨Z2004,Z6640,Z2004,Z2004⟩,⟨Z2871,Z7772,Z2871,Z2871⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4640,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1320 90),Z6006,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2236 u108 108),Z7003,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u65 Z450 65),Z5176,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z6200 u82 82),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7254 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3299 127)⟩,⟨⟨Z707,Z5447,Z707,Z707⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6446,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u36 Z2664 36),Z7568,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3666⟩,⟨⟨Z987,Z5750,Z987,Z987⟩,⟨(R u36 Z2041 36),(R Z6704 u118 118),(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u49 Z2920 49),Z4148⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4688,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1355,Z6062,Z1355,Z1355⟩,⟨Z2318,(R Z7054 u88 88),Z2318,Z2318⟩,Z3197⟩,⟨⟨(R u76 Z500 76),Z5220,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6250,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2524 49),(R Z7314 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3415⟩,⟨⟨(R u79 Z751 79),(R Z5589 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1885,Z6536,Z1885,Z1885⟩,⟨(R u49 Z2707 49),Z7688,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3758⟩,⟨⟨(R Z1045 u22 22),(R Z5807 u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2108,(R Z6796 u88 88),Z2108,Z2108⟩,Z2977,Z4244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4446,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1167,Z5855,Z1167,Z1167⟩,⟨Z2146,(R (R Z6903 u82 82) u88 88),Z2146,Z2146⟩,(R u127 Z3050 127)⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z5072,(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨(R u90 Z1435 90),Z6126,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2356,(R Z7170 u118 118),Z2356,Z2356⟩,(R u127 Z3253 127)⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u108 108),Z5267,(R (R (R u76 Z616 76) u80 80) u108 108),(R (R (R u76 Z616 76) u80 80) u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6350 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2545 49),Z7426,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3524⟩,⟨⟨(R Z888 u26 26),Z5658,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1937,(R Z6594 u118 118),Z1937,Z1937⟩,⟨(R u63 Z2826 63),(R Z7746 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4592 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1256 u26 26),(R Z5964 u82 82),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2179,Z6974,Z2179,Z2179⟩,Z3106⟩,⟨⟨Z406,Z5144,Z406,Z406⟩,⟨Z1497,(R Z6162 u118 118),Z1497,Z1497⟩,⟨Z2381,(R (R (R Z7213 u82 82) u88 88) u118 118),Z2381,Z2381⟩,(R u63 Z3271 63)⟩,⟨⟨Z671,Z5301,Z671,Z671⟩,⟨Z1783,Z6410,Z1783,Z1783⟩,⟨(R u49 Z2610 49),(R (R Z7529 u88 88) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3615⟩,⟨⟨Z974,Z5732,Z974,Z974⟩,⟨Z2024,Z6660,Z2024,Z2024⟩,⟨Z2880,(R Z7794 u118 118),Z2880,Z2880⟩,Z3877⟩⟩,⟨⟨⟨Z139,Z4656,Z139,Z139⟩,⟨(R u90 Z1327 90),Z6020,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2241,Z7012,Z2241,Z2241⟩,(R u127 Z3154 127)⟩,⟨⟨Z466,Z5186,Z466,Z466⟩,⟨(R u86 Z1535 86),(R Z6210 u82 82),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7268 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3320⟩,⟨⟨(R Z718 u80 80),Z5460,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u36 Z1828 36),Z6462,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2669,Z7597,Z2669,Z2669⟩,Z3682⟩,⟨⟨Z1004,(R Z5792 u102 102),Z1004,Z1004⟩,⟨Z2064,(R Z6748 u82 82),Z2064,Z2064⟩,(R u49 Z2932 49),Z4172⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4704,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1392,Z6072,Z1392,Z1392⟩,⟨Z2328,(R Z7092 u88 88),Z2328,Z2328⟩,Z3213⟩,⟨⟨(R u15 Z531 15),Z5243,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6262,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2528 113),(R Z7319 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3451⟩,⟨⟨(R u79 Z755 79),Z5606,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1918 u102 102),Z6546,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2739 113),(R Z7695 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3763⟩,⟨⟨(R u86 Z1052 86),(R Z5813 u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2122,Z6826,Z2122,Z2122⟩,(R Z2990 u26 26),Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4338,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u86 Z1110 86),Z5833,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2135,Z6845,Z2135,Z2135⟩,(R u90 Z3004 90)⟩,⟨⟨Z247,Z4724,Z247,Z247⟩,⟨Z1403,(R Z6094 u118 118),Z1403,Z1403⟩,⟨Z2344,Z7129,Z2344,Z2344⟩,(R Z3225 u118 118)⟩,⟨⟨(R u79 Z550 79),Z5254,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1631,Z6282,Z1631,Z1631⟩,⟨(R u113 Z2533 113),(R Z7341 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3465⟩,⟨⟨Z811,(R Z5621 u102 102),Z811,Z811⟩,⟨Z1925,Z6560,Z1925,Z1925⟩,⟨Z2756,(R Z7728 u118 118),Z2756,Z2756⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4520 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1187,Z5868,Z1187,Z1187⟩,⟨(R u44 Z2151 44),(R (R Z6915 u82 82) u118 118),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u127 Z3062 127)⟩,⟨⟨(R u79 Z343 79),Z5116,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1465,Z6136,Z1465,Z1465⟩,⟨Z2361,(R Z7181 u82 82),Z2361,Z2361⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z634 15),(R Z5283 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1737,(R Z6364 u88 88),Z1737,Z1737⟩,⟨(R u49 Z2550 49),(R Z7498 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3553⟩,⟨⟨Z935,(R Z5676 u102 102),Z935,Z935⟩,⟨Z1943,Z6616,Z1943,Z1943⟩,⟨(R u127 Z2846 127),(R Z7757 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3847⟩⟩,⟨⟨⟨Z88,(R Z4606 u102 102),Z88,Z88⟩,⟨(R u90 Z1267 90),Z5982,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2184 u108 108),Z6993,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3119⟩,⟨⟨(R u65 Z434 65),(R Z5160 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1510,(R (R Z6178 u82 82) u88 88),Z1510,Z1510⟩,⟨(R Z2395 u102 102),(R Z7229 u82 82),(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u127 Z3292 127)⟩,⟨⟨Z691,Z5309,Z691,Z691⟩,⟨(R Z1814 u100 100),Z6426,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2632 113),(R Z7539 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3620⟩,⟨⟨Z980,Z5737,Z980,Z980⟩,⟨Z2030,Z6672,Z2030,Z2030⟩,⟨(R Z2906 u118 118),(R Z7817 u118 118),(R Z2906 u118 118),(R Z2906 u118 118)⟩,Z3883⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),Z4668,(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨(R u90 Z1337 90),(R Z6034 u82 82),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u44 (R u36 Z2250 36) 44),Z7031,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u76 Z486 76),Z5209,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R (R Z6228 u82 82) u118 118),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2494,(R (R Z7288 u82 82) u118 118),Z2494,Z2494⟩,Z3357⟩,⟨⟨(R u15 Z728 15),(R Z5478 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z6486 u118 118),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨Z2695,Z7644,Z2695,Z2695⟩,Z3704⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R Z5798 u102 102),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2083,(R Z6760 u82 82),Z2083,Z2083⟩,(R u113 Z2953 113),Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4350,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z5843,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u44 Z2139 44),Z6860,(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R u90 Z3009 90)⟩,⟨⟨(R Z272 u22 22),Z5061,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u90 Z1424 90),(R Z6104 u82 82),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2349,Z7136,Z2349,Z2349⟩,(R Z3229 u118 118)⟩,⟨⟨(R u79 Z557 79),(R Z5259 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6290,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2537 113),Z7367,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3493⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5639,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1929,Z6568,Z1929,Z1929⟩,⟨(R Z2776 u22 22),Z7735,(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4536,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1203 u8 8) u22 22),Z5883,(R (R Z1203 u8 8) u22 22),(R (R Z1203 u8 8) u22 22)⟩,⟨Z2156,(R Z6949 u88 88),Z2156,Z2156⟩,Z3084⟩,⟨⟨(R u72 Z383 72),Z5127,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1479,Z6144,Z1479,Z1479⟩,⟨Z2366,(R Z7187 u82 82),Z2366,Z2366⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z648 79),Z5294,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1762 u100 100),(R Z6388 u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2575 113),(R Z7509 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3585⟩,⟨⟨Z966,Z5707,Z966,Z966⟩,⟨Z1978,Z6626,Z1978,Z1978⟩,⟨(R u127 Z2852 127),Z7765,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4624,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1315 90),Z5994,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2189,(R Z6999 u118 118),Z2189,Z2189⟩,(R Z3123 u108 108)⟩,⟨⟨(R u65 Z446 65),Z5170,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z6194 u82 82),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R Z2399 u102 102),(R Z7249 u82 82),(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u127 Z3296 127)⟩,⟨⟨Z695,Z5436,Z695,Z695⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6440,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2636 113),(R Z7554 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3639⟩,⟨⟨Z984,Z5747,Z984,Z984⟩,⟨(R u36 Z2035 36),Z6698,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R Z2910 u88 88),(R Z7840 u118 118),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3930⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4680,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1341,Z6050,Z1341,Z1341⟩,⟨(R u44 (R u36 Z2259 36) 44),(R (R Z7039 u82 82) u88 88),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,Z3194⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z5215,(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨Z1553,(R Z6238 u88 88),Z1553,Z1553⟩,⟨(R (R Z2505 u80 80) u108 108),(R Z7308 u88 88),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,Z3378⟩,⟨⟨(R u79 Z748 79),Z5493,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6522,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R Z2699 u100 100),Z7657,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3738⟩,⟨⟨Z1023,(R Z5802 u102 102),Z1023,Z1023⟩,⟨Z2095,Z6775,Z2095,Z2095⟩,Z2961,Z4234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4362,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1130,Z5849,Z1130,Z1130⟩,⟨Z2143,Z6893,Z2143,Z2143⟩,(R u63 Z3037 63)⟩,⟨⟨(R u86 (R u72 Z285 72) 86),Z5069,(R u86 (R u72 Z285 72) 86),(R u86 (R u72 Z285 72) 86)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z6118,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2353,Z7159,Z2353,Z2353⟩,(R u127 Z3250 127)⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z5264,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6316,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2542 49),(R Z7395 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3505⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z5654 u102 102),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1933,Z6588,Z1933,Z1933⟩,⟨(R u63 Z2814 63),Z7741,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4548,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1235,Z5956,Z1235,Z1235⟩,⟨Z2170,Z6961,Z2170,Z2170⟩,(R u44 Z3091 44)⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z5137,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1494,Z6156,Z1494,Z1494⟩,⟨Z2377,(R (R Z7208 u82 82) u88 88),Z2377,Z2377⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z659 79),Z5298,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u36 Z1771 36),(R Z6398 u88 88),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2598 49),(R Z7524 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3602⟩,⟨⟨Z971,(R Z5722 u102 102),Z971,Z971⟩,⟨Z2006,Z6642,Z2006,Z2006⟩,⟨Z2872,(R Z7774 u118 118),Z2872,Z2872⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4648,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1321 90),Z6008,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2237 u108 108),(R Z7007 u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u65 Z452 65),Z5177,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1532 90),(R Z6202 u82 82),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7255 u82 82) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3300 127)⟩,⟨⟨Z715,Z5451,Z715,Z715⟩,⟨(R u36 Z1824 36),Z6450,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2665,Z7588,Z2665,Z2665⟩,Z3668⟩,⟨⟨Z988,Z5752,Z988,Z988⟩,⟨(R u36 Z2042 36),Z6706,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u49 Z2921 49),(R Z4156 u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4692,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1388,Z6064,Z1388,Z1388⟩,⟨Z2319,Z7065,Z2319,Z2319⟩,Z3198⟩,⟨⟨(R u90 (R u76 Z501 76) 90),Z5235,(R u90 (R u76 Z501 76) 90),(R u90 (R u76 Z501 76) 90)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6254,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2525 113),(R Z7316 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3417⟩,⟨⟨(R u79 Z752 79),Z5591,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1894,Z6538,Z1894,Z1894⟩,⟨(R u49 Z2713 49),Z7689,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3759⟩,⟨⟨(R Z1046 u22 22),(R Z5809 u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2110,(R Z6802 u88 88),Z2110,Z2110⟩,Z2986,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4472,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1176 u88 88),Z5857,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2147 44),(R Z6907 u82 82),(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R u127 Z3051 127)⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z5090,(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z6128,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2357,(R (R Z7174 u82 82) u88 88),Z2357,Z2357⟩,(R u127 Z3254 127)⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u108 108),(R Z5278 u102 102),(R (R (R u76 Z617 76) u80 80) u108 108),(R (R (R u76 Z617 76) u80 80) u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6354 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2546 49),Z7427,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3525⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z5659,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1938,(R Z6596 u118 118),Z1938,Z1938⟩,⟨(R u127 Z2834 127),Z7747,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4593 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1257 u26 26),Z5966,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2180,Z6975,Z2180,Z2180⟩,Z3108⟩,⟨⟨(R u1 Z414 1),Z5145,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1499,Z6166,Z1499,Z1499⟩,⟨Z2386,(R (R Z7214 u82 82) u88 88),Z2386,Z2386⟩,(R u63 Z3272 63)⟩,⟨⟨Z683,Z5302,Z683,Z683⟩,⟨Z1809,Z6412,Z1809,Z1809⟩,⟨(R u113 Z2621 113),(R Z7530 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3616⟩,⟨⟨Z975,Z5733,Z975,Z975⟩,⟨Z2025,Z6662,Z2025,Z2025⟩,⟨Z2881,(R Z7801 u118 118),Z2881,Z2881⟩,Z3878⟩⟩,⟨⟨⟨Z141,Z4658,Z141,Z141⟩,⟨(R u90 Z1330 90),(R Z6024 u118 118),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u44 Z2243 44),(R Z7014 u118 118),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u127 Z3162 127)⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z5188,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1536,(R Z6218 u82 82),Z1536,Z1536⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7269 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3324⟩,⟨⟨(R Z719 u80 80),Z5462,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6466,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨Z2678,Z7599,Z2678,Z2678⟩,Z3684⟩,⟨⟨Z1005,(R Z5793 u102 102),Z1005,Z1005⟩,⟨(R u72 Z2065 72),(R (R Z6750 u82 82) u88 88),(R u72 Z2065 72),(R u72 Z2065 72)⟩,(R u113 Z2940 113),Z4194⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4708,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1393,Z6078,Z1393,Z1393⟩,⟨Z2329,(R Z7094 u88 88),Z2329,Z2329⟩,Z3215⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5244,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1606,Z6264,Z1606,Z1606⟩,⟨(R u113 Z2529 113),Z7333,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3452⟩,⟨⟨(R (R u79 Z757 79) u80 80),Z5607,(R (R u79 Z757 79) u80 80),(R (R u79 Z757 79) u80 80)⟩,⟨(R Z1919 u102 102),Z6548,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2743 113),Z7696,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3764⟩,⟨⟨(R u86 Z1053 86),(R Z5814 u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2130,Z6829,Z2130,Z2130⟩,Z2994,Z4326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4342,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5835,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2136,Z6848,Z2136,Z2136⟩,Z3005⟩,⟨⟨Z256,Z4732,Z256,Z256⟩,⟨Z1412,(R Z6096 u118 118),Z1412,Z1412⟩,⟨Z2345,Z7131,Z2345,Z2345⟩,Z3226⟩,⟨⟨(R u79 Z551 79),Z5255,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6283,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2534 113),Z7354,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3488⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5623 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1926,(R Z6562 u118 118),Z1926,Z1926⟩,⟨Z2765,Z7729,Z2765,Z2765⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4524,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1189,Z5869,Z1189,Z1189⟩,⟨(R u44 Z2152 44),(R Z6918 u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u127 Z3063 127)⟩,⟨⟨(R u79 Z344 79),(R Z5118 u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1470,Z6138,Z1470,Z1470⟩,⟨Z2362,(R Z7184 u82 82),Z2362,Z2362⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z645 79),Z5286,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6372 u88 88),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2551 49),(R Z7502 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3557⟩,⟨⟨Z938,Z5691,Z938,Z938⟩,⟨Z1944,Z6620,Z1944,Z1944⟩,⟨(R u127 Z2847 127),Z7758,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4612 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z1271 90),Z5986,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2185 u108 108),Z6994,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R Z3120 u108 108)⟩,⟨⟨(R u65 Z437 65),(R Z5161 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1516,(R Z6182 u82 82),Z1516,Z1516⟩,⟨(R Z2396 u102 102),(R Z7231 u82 82),(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u127 Z3293 127)⟩,⟨⟨Z692,Z5310,Z692,Z692⟩,⟨(R Z1815 u100 100),Z6434,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2633 113),(R (R Z7544 u88 88) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3632⟩,⟨⟨Z981,Z5739,Z981,Z981⟩,⟨(R u36 Z2031 36),Z6690,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R (R Z2907 u88 88) u118 118),Z7820,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3884⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4672,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z6038,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z7032 u118 118),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,Z3175⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z5210,(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z6230 u82 82),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R (R Z2502 u80 80) u108 108),(R (R Z7290 u82 82) u118 118),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,Z3372⟩,⟨⟨(R u15 Z732 15),Z5490,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1834 36),Z6490,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2696 u100 100),Z7645,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3706⟩,⟨⟨(R (R Z1019 u82 82) u88 88),(R Z5799 u102 102),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2084,(R Z6761 u82 82),Z2084,Z2084⟩,(R u113 Z2955 113),(R Z4218 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4354,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),Z5845,(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨(R u44 Z2140 44),Z6871,(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u90 Z3010 90)⟩,⟨⟨(R u72 Z275 72),Z5062,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u76 Z1426 76),Z6106,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2350,(R Z7150 u118 118),Z2350,Z2350⟩,(R u63 Z3247 63)⟩,⟨⟨(R u76 Z593 76),Z5260,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1659,Z6298,Z1659,Z1659⟩,⟨(R u113 Z2538 113),Z7374,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5641,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1930,Z6572,Z1930,Z1930⟩,⟨(R Z2778 u22 22),Z7737,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4540,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1204 u22 22),(R Z5887 u82 82),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2167,(R Z6951 u88 88),Z2167,Z2167⟩,(R u44 Z3085 44)⟩,⟨⟨(R u72 Z386 72),Z5131,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1481,Z6146,Z1481,Z1481⟩,⟨Z2367,(R (R Z7202 u82 82) u88 88),Z2367,Z2367⟩,Z3264⟩,⟨⟨(R u79 Z656 79),Z5295,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1763 u102 102),(R Z6390 u88 88),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z7511 u88 88),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3589⟩,⟨⟨Z967,(R Z5717 u102 102),Z967,Z967⟩,⟨Z2001,Z6628,Z2001,Z2001⟩,⟨Z2855,(R Z7766 u118 118),Z2855,Z2855⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4628,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1317 90),Z5996,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 Z2191 44),Z7000,(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u65 Z447 65),Z5173,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z6196 u82 82),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R Z2400 u102 102),(R Z7250 u82 82),(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u127 Z3297 127)⟩,⟨⟨Z696,Z5440,Z696,Z696⟩,⟨(R u36 Z1821 36),(R Z6442 u118 118),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2645,(R Z7561 u88 88),Z2645,Z2645⟩,Z3641⟩,⟨⟨Z985,Z5748,Z985,Z985⟩,⟨(R u36 Z2036 36),Z6700,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z7849 u118 118),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,Z4122⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4684,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1343,Z6054,Z1343,Z1343⟩,⟨Z2295,(R Z7040 u82 82),Z2295,Z2295⟩,Z3195⟩,⟨⟨(R u76 Z498 76),Z5216,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6242,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2511 49),(R Z7310 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3380⟩,⟨⟨(R u79 Z749 79),Z5503,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1871,Z6530,Z1871,Z1871⟩,⟨Z2700,(R Z7665 u118 118),Z2700,Z2700⟩,Z3739⟩,⟨⟨Z1037,(R Z5803 u102 102),Z1037,Z1037⟩,⟨Z2096,Z6776,Z2096,Z2096⟩,Z2965,Z4238⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4366,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1141,Z5850,Z1141,Z1141⟩,⟨Z2144,(R Z6899 u118 118),Z2144,Z2144⟩,(R u127 Z3045 127)⟩,⟨⟨(R u86 (R u72 Z287 72) 86),Z5070,(R u86 (R u72 Z287 72) 86),(R u86 (R u72 Z287 72) 86)⟩,⟨(R u90 Z1433 90),Z6120,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2354,(R Z7161 u118 118),Z2354,Z2354⟩,(R u127 Z3251 127)⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z5265,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6338,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2543 49),Z7396,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3517⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z5655,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1934,Z6590,Z1934,Z1934⟩,⟨(R u63 Z2815 63),Z7742,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4551,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1247,Z5958,Z1247,Z1247⟩,⟨Z2171,Z6962,Z2171,Z2171⟩,Z3093⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R Z5139 u102 102),(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1495,Z6158,Z1495,Z1495⟩,⟨Z2378,(R (R Z7211 u82 82) u88 88),Z2378,Z2378⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z660 79),Z5299,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u36 Z1772 36),Z6402,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2607 49),(R Z7527 u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3613⟩,⟨⟨Z972,(R Z5723 u102 102),Z972,Z972⟩,⟨Z2007,Z6644,Z2007,Z2007⟩,⟨Z2875,Z7779,Z2875,Z2875⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4650,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u90 Z1324 90),Z6016,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2238 u108 108),Z7009,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3152 127)⟩,⟨⟨Z455,Z5179,Z455,Z455⟩,⟨(R u90 Z1533 90),(R Z6204 u82 82),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7262 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3316⟩,⟨⟨Z716,(R Z5455 u102 102),Z716,Z716⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6454,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u36 Z2666 36),Z7591,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3672⟩,⟨⟨Z989,(R Z5789 u102 102),Z989,Z989⟩,⟨Z2044,Z6708,Z2044,Z2044⟩,(R u49 Z2927 49),Z4164⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4696,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1389,Z6068,Z1389,Z1389⟩,⟨Z2326,(R Z7083 u88 88),Z2326,Z2326⟩,Z3200⟩,⟨⟨(R u90 Z502 90),(R Z5238 u102 102),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6256,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2526 113),(R Z7317 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3418⟩,⟨⟨(R u79 Z753 79),(R Z5599 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1896,Z6540,Z1896,Z1896⟩,⟨(R u49 Z2719 49),Z7693,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3761⟩,⟨⟨(R Z1048 u22 22),(R Z5810 u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2113,(R Z6803 u88 88),Z2113,Z2113⟩,(R Z2987 u26 26),Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4488,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1177 u88 88),Z5859,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2148 44),(R Z6909 u82 82),(R u44 Z2148 44),(R u44 Z2148 44)⟩,(R u127 Z3056 127)⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z5091,(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨(R u76 Z1439 76),Z6130,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2358,(R Z7176 u82 82),Z2358,Z2358⟩,(R u127 Z3255 127)⟩,⟨⟨Z618,(R Z5279 u102 102),Z618,Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6358 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2547 49),Z7471,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3547⟩,⟨⟨Z917,Z5660,Z917,Z917⟩,⟨Z1940,Z6600,Z1940,Z1940⟩,⟨(R u127 Z2837 127),Z7751,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4596 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1259 u26 26),Z5968,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2181,(R Z6980 u118 118),Z2181,Z2181⟩,Z3112⟩,⟨⟨(R u1 Z415 1),Z5146,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1500,Z6168,Z1500,Z1500⟩,⟨Z2387,(R Z7217 u82 82),Z2387,Z2387⟩,(R u63 Z3273 63)⟩,⟨⟨Z688,Z5305,Z688,Z688⟩,⟨Z1811,Z6414,Z1811,Z1811⟩,⟨(R u113 Z2622 113),(R Z7531 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3617⟩,⟨⟨Z976,Z5734,Z976,Z976⟩,⟨Z2027,Z6664,Z2027,Z2027⟩,⟨Z2883,(R Z7806 u118 118),Z2883,Z2883⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4660,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R u90 Z1333 90),Z6026,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u44 (R u36 Z2244 36) 44),Z7015,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,(R u127 Z3163 127)⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z5189,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z6220 u82 82),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7270 u82 82) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3325⟩,⟨⟨(R Z720 u80 80),Z5463,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u36 Z1830 36),Z6470,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2684,Z7604,Z2684,Z2684⟩,Z3686⟩,⟨⟨Z1006,(R Z5794 u102 102),Z1006,Z1006⟩,⟨(R u72 Z2066 72),(R Z6752 u82 82),(R u72 Z2066 72),(R u72 Z2066 72)⟩,(R u113 Z2943 113),Z4196⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4714,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1394,Z6086,Z1394,Z1394⟩,⟨Z2330,Z7097,Z2330,Z2330⟩,Z3219⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5246,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1617,Z6266,Z1617,Z1617⟩,⟨(R u113 Z2530 113),Z7334,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3456⟩,⟨⟨(R u15 Z761 15),(R Z5617 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1920 u102 102),Z6554,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2744 113),Z7702,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3765⟩,⟨⟨(R u86 Z1057 86),(R Z5816 u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2131,Z6835,Z2131,Z2131⟩,(R u90 Z2995 90),Z4328⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19690 ok19690)
