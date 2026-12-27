import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s33991 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 1044943972181000204) (lf 57349)) (node (lf 10773348921001831055364) (lf 1008892084880736284) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 120960038027460) (lf 16913105020) (lf 120960038027460) (lf 120960038027460)) (node (lf 13429788193594314408036) (lf 12818677802) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 40134926016521) (lf 3539297) (lf 91266713174052) (lf 40134926016521)) (node (lf 8929043885775664726162) (lf 1008911876090232872) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 118211661586583) (lf 74773166129160) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104933028021) (lf 1004418179181199434) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5570453523) (lf 13691543592) (lf 9003056034351061729318) (lf 5570453523)) (node (lf 1581237) (lf 109963242962996) (lf 1581237) (lf 1581237)) (node (lf 139103053652125) (lf 115455096930316) (lf 139103053652125) (lf 139103053652125)) (node (lf 70926889558109) (lf 134148204101727) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 51129505521677) (lf 900799095143464976) (lf 972888576092667978) (lf 51129505521677)) (node (lf 8486430125394151096454) (lf 8043708263219759530048) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564517) (lf 108858027065380) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 891787500258377736) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1138823) (lf 3162443) (lf 891794094777729044) (lf 1138823)) (node (lf 8486322024707295297670) (lf 109961632350236) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998051014) (lf 8043744299713359953998) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194287) (lf 1044932977064927282) (lf 16175194287) (lf 16175194287))) (node (node (lf 5033517067) (lf 3309933) (lf 945863679390810148) (lf 5033517067)) (node (lf 134702322573461) (lf 136353133035560) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288969) (lf 891787499385962504) (lf 6510288969) (lf 6510288969)) (node (lf 16712130775) (lf 122610042732624) (lf 16712130775) (lf 16712130775))) (node (node (lf 1946329093) (lf 1116992774085738550) (lf 120952453726250) (lf 1946329093)) (node (lf 1564855) (lf 8855446060660679245876) (lf 1564855) (lf 1564855)) (node (lf 1843297) (lf 134155384815628) (lf 1843297) (lf 1843297)) (node (lf 1007735) (lf 6567707497755597504520) (lf 1007735) (lf 1007735))) (node (node (lf 270351) (lf 918834389205827600) (lf 1098999263142838352) (lf 270351)) (node (lf 44535120437257) (lf 9298140903429819285568) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 122610311200804) (lf 15638257831) (lf 15638257831)) (node (lf 3490065) (lf 945830695786921992) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630683653) (lf 3342673) (lf 7305712375291212873748) (lf 4630683653)) (node (lf 25841409253391) (lf 8265123215508996046876) (lf 25841409253391) (lf 25841409253391)) (node (lf 12396644407632502259728) (lf 131956025983066) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17248952553) (lf 1004421477313478724) (lf 17248952553) (lf 17248952553))) (node (node (lf 5301723147) (lf 3219847) (lf 127550328799268) (lf 5301723147)) (node (lf 8120623157) (lf 1008926169741606952) (lf 8120623157) (lf 8120623157)) (node (lf 51133398278171) (lf 1044957718224109576) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905775554793) (lf 990907373118521426) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282159251) (lf 1671203) (lf 1098976173398556722) (lf 12282159251)) (node (lf 1459205866317692932) (lf 1117004869988712502) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 843877) (lf 909808494965243924) (lf 843877) (lf 843877)) (node (lf 2023615) (lf 74772159692808) (lf 2023615) (lf 2023615))) (node (node (lf 1564827) (lf 8043681215233716191248) (lf 1564827) (lf 1564827)) (node (lf 128106595147913) (lf 8265069196502723313736) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205487820872) (lf 1004410480183771174) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3440927) (lf 81369229328396) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134560903) (lf 3391835) (lf 8560235087493820203028) (lf 10134560903)) (node (lf 16174817425) (lf 12214255656) (lf 16174817425) (lf 16174817425)) (node (lf 981902380672499858) (lf 9150666047623862812768) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315731) (lf 945864779774967878) (lf 16846315731) (lf 16846315731))) (node (node (lf 44531361882121) (lf 10939924496) (lf 801731998506172454) (lf 44531361882121)) (node (lf 11511308769138041061416) (lf 7084369478396991160372) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 9224371956382669815962) (lf 105015306240012) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615675) (lf 122610042896472) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959644179) (lf 15033983072) (lf 972885278900027460) (lf 3959644179)) (node (lf 56630687948871) (lf 918844288031850560) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990887) (lf 122605479493652) (lf 1990887) (lf 1990887)) (node (lf 17249050817) (lf 74772159741960) (lf 17249050817) (lf 17249050817))) (node (node (lf 6509830161) (lf 117657408552976) (lf 6509830161) (lf 6509830161)) (node (lf 12175328513094792527882) (lf 8855446071655795523656) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1117024664621465800) (lf 1098983323579875366) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3326251) (lf 134148203511820) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 548869) (lf 3195205) (lf 120952453726220) (lf 548869)) (node (lf 30239724216359) (lf 7084369465202851627036) (lf 30239724216359) (lf 30239724216359)) (node (lf 120960038027460) (lf 1117010369023246422) (lf 120960038027460) (lf 120960038027460)) (node (lf 1639378441399517284) (lf 882810542271004722) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 110510650499205) (lf 3260771) (lf 115454224187428) (lf 110510650499205)) (node (lf 3557187621) (lf 112163608395816) (lf 3557187621) (lf 3557187621)) (node (lf 8191327264458147414166) (lf 1004384089891045384) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135043461982863540) (lf 1004423676739420234) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 12013707411) (lf 119852807774248) (lf 107757508788266) (lf 12013707411)) (node (lf 1482909) (lf 13691682868) (lf 1482909) (lf 1482909)) (node (lf 9298167940976811278492) (lf 122610042732556) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 14020102025499227553884) (lf 747672307484426248) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10478164982626875817996) (lf 1008885487810969616) (lf 1044946171472969802) (lf 10478164982626875817996)) (node (lf 44535120453701) (lf 9298086860234290741312) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 5369225252) (lf 16443547845) (lf 16443547845)) (node (lf 3211529) (lf 7969903241739952013320) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335435) (lf 3293515) (lf 972858889278357524) (lf 1335435)) (node (lf 2751782921) (lf 963882480913006620) (lf 2751782921) (lf 2751782921)) (node (lf 8781650092016033906830) (lf 8265123242996786741326) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911023) (lf 1099000916571226162) (lf 16040911023) (lf 16040911023))) (node (node (lf 15944059559947) (lf 3457393) (lf 1098986069003108388) (lf 15944059559947)) (node (lf 3691405351) (lf 1008919572671741992) (lf 3691405351) (lf 3691405351)) (node (lf 123709622509769) (lf 1004413776705437704) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577781975) (lf 127556167467088) (lf 16577781975) (lf 16577781975))) (node (node (lf 810733704834072708) (lf 112163072270400) (lf 1044950569250865194) (lf 810733704834072708)) (node (lf 1581217) (lf 7379562420672666271798) (lf 1581217) (lf 1581217)) (node (lf 106390194929471084095537232) (lf 860278798225293332) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 115457138689183988937637950) (lf 7748299118475156291592) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 778267) (lf 918839886764048400) (lf 8560280157574954451026) (lf 778267)) (node (lf 57730333810761) (lf 9150666030031676768320) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781927) (lf 12818677796) (lf 16577781927) (lf 16577781927)) (node (lf 3277077) (lf 972852293551194120) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221666949) (lf 3277139) (lf 882786896194338836) (lf 13221666949)) (node (lf 11745419407) (lf 819754091852234792) (lf 11745419407) (lf 11745419407)) (node (lf 63228026216531) (lf 136354475212896) (lf 63228026216531) (lf 63228026216531)) (node (lf 8255348851) (lf 1044957722250641476) (lf 8255348851) (lf 8255348851))) (node (node (lf 9731956875) (lf 3506557) (lf 115455969345572) (lf 9731956875)) (node (lf 450601) (lf 1135030259721961512) (lf 450601) (lf 450601)) (node (lf 104576584825608357357895706) (lf 1098953083654234120) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956283609) (lf 115461539594322) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14429905047) (lf 123158993854560) (lf 7969885260326791331908) (lf 14429905047)) (node (lf 125907840344261) (lf 136351656640566) (lf 125907840344261) (lf 125907840344261)) (node (lf 942183) (lf 122605479264276) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 1044909887320260616) (lf 2105473) (lf 2105473))) (node (node (lf 1826967) (lf 927853683088670736) (lf 1826967) (lf 1826967)) (node (lf 128107668906121) (lf 117661166649416) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807751488355205353373736) (lf 105014501179430) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3178789) (lf 1044916484389896204) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3178845) (lf 1044916484659019796) (lf 13355835527)) (node (lf 32439150206995) (lf 1135007169977434152) (lf 32439150206995) (lf 32439150206995)) (node (lf 1761367) (lf 105013293342740) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 990900776048754758) (lf 2007157) (lf 2007157))) (node (node (lf 10035389081661512728584) (lf 89620666974236) (lf 882796791798988838) (lf 10035389081661512728584)) (node (lf 11585104751532957909018) (lf 9150404814656219037748) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 68725718605853) (lf 107758515421196) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599019) (lf 1044956066809110620) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361555) (lf 1008926174237950042) (lf 1098986069003436100) (lf 10537361555)) (node (lf 98530627489893313900199942) (lf 8043681241621995257920) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990851) (lf 91265840758820) (lf 1990851) (lf 1990851)) (node (lf 17248952545) (lf 9002812823478508863496) (lf 17248952545) (lf 17248952545))) (node (node (lf 12953329809) (lf 138548129792016) (lf 12953329809) (lf 12953329809)) (node (lf 113813212455051) (lf 13826097230) (lf 113813212455051) (lf 113813212455051)) (node (lf 8255283307) (lf 122608700391466) (lf 8255283307) (lf 8255283307)) (node (lf 3162419) (lf 111055640805388) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 155659) (lf 3342661) (lf 1044950569250865164) (lf 155659)) (node (lf 88859811084653856798556166) (lf 7600923335263932383260) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 61028331806791) (lf 1080987069562355808) (lf 61028331806791) (lf 61028331806791)) (node (lf 7584211023) (lf 97862910869554) (lf 7584211023) (lf 7584211023))) (node (node (lf 109960357789828) (lf 3211625) (lf 97861903990820) (lf 109960357789828)) (node (lf 64324987412517) (lf 1008916274136809512) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777753) (lf 860278797419986952) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 111057922941002) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 11678277678) (lf 909835981346619434) (lf 12013756563)) (node (lf 1135012671697354908) (lf 8265069185507607035956) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 794719) (lf 127556167467020) (lf 794719) (lf 794719)) (node (lf 141304224719069) (lf 945830694041518088) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506572230805) (lf 7379481334988652527632) (lf 115455969345616) (lf 121506572230805)) (node (lf 48933703852103) (lf 131954281152576) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047274567) (lf 115461539381284) (lf 7047274567) (lf 7047274567)) (node (lf 3178765) (lf 972852292208951304) (lf 3178765) (lf 3178765)))) (node (node (node (lf 872488965) (lf 3457359) (lf 1098959680723779604) (lf 872488965)) (node (lf 7046766629) (lf 8265069172313467502620) (lf 7046766629) (lf 7046766629)) (node (lf 62128917192783) (lf 9298167932724164952142) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946281) (lf 1004413780731969604) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1206980094371930122) (lf 3178869) (lf 1044943972181000228) (lf 1206980094371930122)) (node (lf 855784546461073558) (lf 14362001448) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1117015867454570696) (lf 945830694914506760) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2039929) (lf 12818677840) (lf 2039929) (lf 2039929))) (node (node (lf 810733704834072708) (lf 1080969474624847936) (lf 9002893911361545863218) (lf 810733704834072708)) (node (lf 614467) (lf 8043645207327418089526) (lf 614467) (lf 614467)) (node (lf 106390194929471083827036192) (lf 122605478952980) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2105567) (lf 666607518889443336) (lf 2105567) (lf 2105567))) (node (node (lf 86441664369572614215221262) (lf 8265006115321614434320) (lf 1098993765584830546) (lf 86441664369572614215221262)) (node (lf 99135164195684672269221896) (lf 963882483865796680) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129454243913) (lf 134148203995172) (lf 62129454243913) (lf 62129454243913)) (node (lf 3424537) (lf 9003001974662858768392) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617319431) (lf 3424599) (lf 9002902902068126203924) (lf 2617319431)) (node (lf 1581231) (lf 12080021544) (lf 1581231) (lf 1581231)) (node (lf 12470512453668972421186) (lf 8855419057754612645974) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8255332435) (lf 1098986074036666436) (lf 8255332435) (lf 8255332435))) (node (node (lf 13892706443) (lf 3408255) (lf 118754504278052) (lf 13892706443)) (node (lf 532533) (lf 8264952088618760306734) (lf 532533) (lf 532533)) (node (lf 121510733373595) (lf 81370235961356) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410315284712) (lf 1099000918718709842) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 172041) (lf 13825761358) (lf 945863679390908484) (lf 172041)) (node (lf 1026932878649893058) (lf 7600923351756606799930) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 942115) (lf 972858889748545556) (lf 942115) (lf 942115)) (node (lf 8658067521) (lf 7305658325498614562824) (lf 8658067521) (lf 8658067521))) (node (node (lf 270365) (lf 1080976070419546128) (lf 270365) (lf 270365)) (node (lf 1044953874296258696) (lf 136352864600136) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 136905372803301) (lf 972882534013272102) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309861) (lf 108856349065228) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7305658333200028598407) (lf 3342685) (lf 801731996492808228) (lf 7305658333200028598407)) (node (lf 92487031301390908245950482) (lf 927843783054671912) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103367511432038939215151174) (lf 122609640030271) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13724936103172250681396) (lf 108858899685446) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 87970662170760) (lf 10940022812) (lf 891803991053746214) (lf 87970662170760)) (node (lf 138001260109979) (lf 918839889179967540) (lf 138001260109979) (lf 138001260109979)) (node (lf 12839492374438441861148) (lf 122608834625548) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16846315707) (lf 122610311331932) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111123) (lf 1135039058432458864) (lf 1044943972181082182) (lf 14698111123)) (node (lf 127007486189767) (lf 9298059838636526469184) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315726437) (lf 14965620772) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 8560172030501967134728) (lf 3187075) (lf 3187075))) (node (node (lf 303139) (lf 8855419019271705673744) (lf 303139) (lf 303139)) (node (lf 129207314800843) (lf 1080977173957705806) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960491) (lf 12818448426) (lf 7449960491) (lf 7449960491)) (node (lf 3359035) (lf 1098976173398310924) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 127550597431308) (lf 1106053)) (node (lf 819750800901554310) (lf 8855301932278463594524) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100949364644899552838074382) (lf 119860592590926) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449731119) (lf 972875382422962226) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812045835) (lf 3178861) (lf 97863783039012) (lf 1812045835)) (node (lf 7852171285) (lf 113263388508200) (lf 7852171285) (lf 7852171285)) (node (lf 66526426882121) (lf 801715506838388744) (lf 66526426882121) (lf 66526426882121)) (node (lf 7986798647) (lf 115455096930384) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 1008905283517022260) (lf 1044946171204288554) (lf 1220629)) (node (lf 516151) (lf 123157382692916) (lf 516151) (lf 516151)) (node (lf 1843423) (lf 7248535564) (lf 1843423) (lf 1843423)) (node (lf 1153060609606975708) (lf 74774038544392) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14832378013) (lf 98965710602256) (lf 118754504278096) (lf 14832378013)) (node (lf 48933166964745) (lf 8265105220901695832128) (lf 48933166964745) (lf 48933166964745)) (node (lf 6912794663) (lf 118753631862820) (lf 6912794663) (lf 6912794663)) (node (lf 3293453) (lf 1098953083654373384) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409392645) (lf 3211601) (lf 9002758786880050085908) (lf 1409392645)) (node (lf 58827831894059) (lf 131951865233436) (lf 58827831894059) (lf 58827831894059)) (node (lf 53331750363153) (lf 131955757547606) (lf 53331750363153) (lf 53331750363153)) (node (lf 13577380161132323242064) (lf 945863686705791044) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1140973579) (lf 3342709) (lf 972888576092618788) (lf 1140973579)) (node (lf 9076653868811560468630) (lf 16643981352) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867454570696) (lf 1004421473286946824) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 66528306077785) (lf 134155384815696) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 712727) (lf 13422362659) (lf 972875381953134642) (lf 712727)) (node (lf 1663171) (lf 9298023804341949300790) (lf 1663171) (lf 1663171)) (node (lf 1013431976714764448) (lf 882786897200971796) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2056415) (lf 801715503818375176) (lf 2056415) (lf 2056415))) (node (node (lf 1564833) (lf 918844284810625040) (lf 1564833) (lf 1564833)) (node (lf 128106595147973) (lf 1117004871196672072) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642313) (lf 860285396503117862) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490077) (lf 81366276538380) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764917767) (lf 3227993) (lf 990873288056635412) (lf 4764917767)) (node (lf 16174669969) (lf 864791188308672552) (lf 16174669969) (lf 16174669969)) (node (lf 102158438020456222074355730) (lf 9298167937122211463254) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662547) (lf 909835982755938374) (lf 16443662547) (lf 16443662547))) (node (node (lf 9346855575561) (lf 89619861667856) (lf 1099005860212703268) (lf 9346855575561)) (node (lf 532521) (lf 8265006131814288850990) (lf 532521) (lf 532521)) (node (lf 9224371956933029675210) (lf 14965571596) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410180968664) (lf 1044953867785855064) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 10330573015638220111880) (lf 14631067738) (lf 107759387934788) (lf 10330573015638220111880)) (node (lf 1026932878448541828) (lf 109963645616186) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990885) (lf 1044916484390510612) (lf 1990885) (lf 1990885)) (node (lf 8657838145) (lf 8560036922513145774088) (lf 8657838145) (lf 8657838145))) (node (node (lf 270353) (lf 8043708236831480463376) (lf 270353) (lf 270353)) (node (lf 50033081278475) (lf 9150548940839411433544) (lf 50033081278475) (lf 50033081278475)) (node (lf 9150666052579048063176) (lf 1044940128051331110) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3309863) (lf 118753161674764) (lf 3309863) (lf 3309863)))) (node (node (node (lf 40133315338247) (lf 3440993) (lf 945847186716147748) (lf 40133315338247)) (node (lf 133602810945683) (lf 112163071459368) (lf 133602810945683) (lf 133602810945683)) (node (lf 119311441748119) (lf 127558314950719) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104933028083) (lf 111063492853834) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570207763) (lf 100066497314856) (lf 91266713518118) (lf 5570207763)) (node (lf 1532085) (lf 8855301945472603127860) (lf 1532085) (lf 1532085)) (node (lf 139103053766861) (lf 12818448396) (lf 139103053766861) (lf 139103053766861)) (node (lf 9298289549712696230074) (lf 127558314983528) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8043618171440365453450) (lf 8264843985735028801552) (lf 8560262136579375169606) (lf 8043618171440365453450)) (node (lf 127008023109831) (lf 1008918479602712640) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852630117) (lf 107764957872164) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 7748524298456525225992) (lf 3285391) (lf 3285391))) (node (node (lf 1368227) (lf 864776894657396764) (lf 1368227) (lf 1368227)) (node (lf 8634004080183119200394) (lf 14631403610) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250187) (lf 122610042732586) (lf 16846250187) (lf 16846250187)) (node (lf 3350935) (lf 972885277557686284) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3522881) (lf 111056043720716) (lf 90117)) (node (lf 88255274414891845003001860) (lf 7084333436405832597532) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 120960038027460) (lf 981902380201885782) (lf 120960038027460) (lf 120960038027460)) (node (lf 13429788193594314408036) (lf 14966161450) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 4899282953) (lf 3162467) (lf 1098969576328445988) (lf 4899282953)) (node (lf 8929061900174174208146) (lf 1080969471201902632) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 135804116164759) (lf 122604673400840) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641205941) (lf 972888583004946506) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 82814444134824463330082835) (lf 113260637044776) (lf 909824986230177834) (lf 82814444134824463330082835)) (node (lf 16980123829) (lf 8265042163909842763828) (lf 16980123829) (lf 16980123829)) (node (lf 1135030266232520908) (lf 122609640030220) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 68727329366109) (lf 134155384815724) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129237020685) (lf 112159850037264) (lf 1044946171204337738) (lf 51129237020685)) (node (lf 8486466154191170060422) (lf 8265069192104676802624) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6778560549) (lf 122608834625572) (lf 6778560549) (lf 6778560549)) (node (lf 3408135) (lf 9002902895471056437256) (lf 3408135) (lf 3408135)))) (node (node (node (lf 1204359) (lf 3195211) (lf 909808493555646484) (lf 1204359)) (node (lf 2751782949) (lf 8043681221830785957916) (lf 2751782949) (lf 2751782949)) (node (lf 999912930287337614) (lf 8265105228598277226574) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040943823) (lf 1044957721042681906) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624270987) (lf 3342701) (lf 972885277557686308) (lf 13624270987)) (node (lf 16443154581) (lf 138552156323880) (lf 16443154581) (lf 16443154581)) (node (lf 8120967257) (lf 1004411577682149384) (lf 8120967257) (lf 8120967257)) (node (lf 16712130743) (lf 120959097602128) (lf 16712130743) (lf 16712130743))) (node (node (lf 3557007381) (lf 1135007172595253302) (lf 127550328799274) (lf 3557007381)) (node (lf 1564847) (lf 9298167918430513791028) (lf 1564847) (lf 1564847)) (node (lf 53332555800657) (lf 105013292859412) (lf 53332555800657) (lf 53332555800657)) (node (lf 1007727) (lf 7305577260705321746440) (lf 1007727) (lf 1007727))) (node (node (lf 778273) (lf 100065222246416) (lf 127550597431376) (lf 778273)) (node (lf 57730333745221) (lf 8855446067257749012544) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911047) (lf 127556167467044) (lf 16040911047) (lf 16040911047)) (node (lf 3522833) (lf 9002956938666584981512) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630814725) (lf 3162451) (lf 801722102901522452) (lf 4630814725)) (node (lf 61026049810471) (lf 810743593928343592) (lf 61026049810471) (lf 61026049810471)) (node (lf 12396716465226540187664) (lf 136354072559706) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 140753663541480) (lf 990899676537126980) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3154239495) (lf 3375485) (lf 7248412708) (lf 3154239495)) (node (lf 4362526761) (lf 1117012562409111592) (lf 4362526761) (lf 4362526761)) (node (lf 67626206978123) (lf 105012488142856) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905775554777) (lf 1004423677276291154) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14429642899) (lf 1671331) (lf 9003056040948131495986) (lf 14429642899)) (node (lf 11953940559313576148996) (lf 113261912113206) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 876645) (lf 1004413777510744084) (lf 876645) (lf 876645)) (node (lf 1958111) (lf 945830694041714696) (lf 1958111) (lf 1958111))) (node (node (lf 1826971) (lf 8265042144118633463824) (lf 1826971) (lf 1826971)) (node (lf 128107668906181) (lf 8855365006862502707272) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807751488355205487820840) (lf 891817740720455718) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3473695) (lf 945837291111350284) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208302727) (lf 3440987) (lf 945837292856688660) (lf 11208302727)) (node (lf 131954281660560) (lf 1008906378532012072) (lf 131954281660560) (lf 131954281660560)) (node (lf 1089988771729391762) (lf 105012488036360) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846315699) (lf 1004418178912763974) (lf 16846315699) (lf 16846315699))) (node (node (lf 82209907356971112272592904) (lf 1008895936393117712) (lf 8560090982201348735014) (lf 82209907356971112272592904)) (node (lf 1531963) (lf 918834391621746740) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 97862910623756) (lf 1810525) (lf 1810525)) (node (lf 8255266907) (lf 1098997069152944216) (lf 8255266907) (lf 8255266907))) (node (node (lf 6107127827) (lf 16107462768) (lf 9002983993249698086980) (lf 6107127827)) (node (lf 47834057990151) (lf 7600959383852160712768) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892515) (lf 1098959680724262932) (lf 1892515) (lf 1892515)) (node (lf 17249018097) (lf 945830694041763848) (lf 17249018097) (lf 17249018097))) (node (node (lf 6510092321) (lf 119856431841296) (lf 6510092321) (lf 6510092321)) (node (lf 12175328519691862294538) (lf 9150593976835685220424) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1117024664621449416) (lf 1099000915765919782) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3359023) (lf 801731996492808204) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 90119) (lf 3227973) (lf 127550328799244) (lf 90119)) (node (lf 56628003282983) (lf 100066027552796) (lf 56628003282983) (lf 56628003282983)) (node (lf 14765629636) (lf 1135024767532761174) (lf 14765629636) (lf 14765629636)) (node (lf 1639378441600868452) (lf 882803389875388466) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 79174032212100) (lf 3309923) (lf 127550328487972) (lf 79174032212100)) (node (lf 3557187605) (lf 927851479636181032) (lf 3557187605) (lf 3557187605)) (node (lf 9076798002144061571222) (lf 105012487553032) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1117027414004498612) (lf 1044946171204460618) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14161191059) (lf 123156241842216) (lf 945863679390810154) (lf 14161191059)) (node (lf 2072757) (lf 1008918478797406260) (lf 2072757) (lf 2072757)) (node (lf 1135028616763637916) (lf 120959097602060) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 139105067245789) (lf 891787497707765768) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10478164980977407000588) (lf 1080943082922639376) (lf 972892974139195472) (lf 10478164980977407000588)) (node (lf 48933166964805) (lf 117660629778496) (lf 48933166964805) (lf 48933166964805)) (node (lf 134155989721284) (lf 12818448420) (lf 134155989721284) (lf 134155989721284)) (node (lf 3227913) (lf 909801898767892488) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3342667) (lf 990873288056274964) (lf 1335443)) (node (lf 7046766631) (lf 113260167282716) (lf 7046766631) (lf 7046766631)) (node (lf 53331750412361) (lf 8855419053356566134862) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040714415) (lf 891820484734795844) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887580933094851559428) (lf 3482023) (lf 108857020432420) (lf 9887580933094851559428)) (node (lf 65424633258023) (lf 1080977167783411752) (lf 65424633258023) (lf 65424633258023)) (node (lf 136904298930391) (lf 105012487913480) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577781943) (lf 127550328922192) (lf 16577781943) (lf 16577781943))) (node (node (lf 85771907383428) (lf 12885426211) (lf 115455969345578) (lf 85771907383428)) (node (lf 2105537) (lf 918839889314185270) (lf 2105537) (lf 2105537)) (node (lf 106389051217826615441096736) (lf 1004393986301149204) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2105595) (lf 7969660047360073564168) (lf 2105595) (lf 2105595))) (node (node (lf 188431) (lf 7600923328666862616592) (lf 990907373990936658) (lf 188431)) (node (lf 48933703852041) (lf 9298239982621621616704) (lf 48933703852041) (lf 48933703852041)) (node (lf 15503777959) (lf 7248535588) (lf 15503777959) (lf 15503777959)) (node (lf 3293461) (lf 9002983960264349253640) (lf 3293461) (lf 3293461)))) (node (node (node (lf 107762072748165) (lf 3293523) (lf 9002893894868871446548) (lf 107762072748165)) (node (lf 16040452263) (lf 864790088797028392) (lf 16040452263) (lf 16040452263)) (node (lf 50033618214931) (lf 138553498501216) (lf 50033618214931) (lf 50033618214931)) (node (lf 7852679251) (lf 107764958199876) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956871) (lf 3539325) (lf 1098993765584617508) (lf 9731956871)) (node (lf 8120623145) (lf 1117024657037197352) (lf 8120623145) (lf 8120623145)) (node (lf 121510733439179) (lf 1098953083654496264) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905641238745) (lf 115455969452114) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 963870385950048390) (lf 131955086876784) (lf 8560181070686570725444) (lf 963870385950048390)) (node (lf 112713432342661) (lf 138550679928886) (lf 112713432342661) (lf 112713432342661)) (node (lf 942187) (lf 945837291984273428) (lf 942187) (lf 942187)) (node (lf 8658067577) (lf 74774038741000) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564815) (lf 13691387920) (lf 1564815) (lf 1564815)) (node (lf 1044953874296258756) (lf 119860189937736) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136905372803303) (lf 122606687223846) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195173) (lf 1098959680723648524) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208417415) (lf 3244381) (lf 9003056024455457079316) (lf 11208417415)) (node (lf 63225878454323) (lf 864793387331960872) (lf 63225878454323) (lf 63225878454323)) (node (lf 48934106587207) (lf 14965792804) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727597867061) (lf 1004423676470984774) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10035389081661512712200) (lf 819744752848519196) (lf 7969876236634862157862) (lf 10035389081661512712200)) (node (lf 11585104751532957843482) (lf 102266661453876) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 68725987057693) (lf 122608700391436) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599003) (lf 1044957723861254236) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361547) (lf 1008926176385433690) (lf 945864778902536262) (lf 10537361547)) (node (lf 98531217785703672605851654) (lf 8265042170506912530496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990819) (lf 122606686879780) (lf 1990819) (lf 1990819)) (node (lf 17248952513) (lf 7305793433487435923464) (lf 17248952513) (lf 17248952513))) (node (node (lf 15100813457) (lf 8265105194513416765456) (lf 15100813457) (lf 15100813457)) (node (lf 129207314784459) (lf 963883583645859918) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315742795) (lf 122608834625578) (lf 7315742795) (lf 7315742795)) (node (lf 3195187) (lf 5369053196) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 286739) (lf 3162439) (lf 115455969345548) (lf 286739)) (node (lf 88859811120682653817520134) (lf 105563585773596) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 61028197556295) (lf 1117015866581385312) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584210991) (lf 122607492530226) (lf 7584210991) (lf 7584210991))) (node (node (lf 109960827576454) (lf 3228009) (lf 945853783786012708) (lf 109960827576454)) (node (lf 64324987412501) (lf 1080973869248479272) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332287348809) (lf 1004393985495842824) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147479) (lf 122609103372362) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 819754099167117364) (lf 108857020432426) (lf 14161240211)) (node (lf 1564735) (lf 8855364995867386429492) (lf 1564735) (lf 1564735)) (node (lf 778331) (lf 127550328922124) (lf 778331) (lf 778331)) (node (lf 17249050869) (lf 972852292208394248) (lf 17249050869) (lf 17249050869))) (node (node (lf 14832345243) (lf 7379508356586416799760) (lf 1098993765584617552) (lf 14832345243)) (node (lf 57729796874311) (lf 136352327729216) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 115455096930340) (lf 7047274535) (lf 7047274535)) (node (lf 3195149) (lf 990866690986868744) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409359877) (lf 3490127) (lf 6567788569145960087572) (lf 1409359877)) (node (lf 57727112224777) (lf 117658213859356) (lf 57727112224777) (lf 57727112224777)) (node (lf 53331750412305) (lf 9150666037728258162766) (lf 53331750412305) (lf 53331750412305)) (node (lf 70926084186217) (lf 107757508788287) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1206980094170578948) (lf 3228021) (lf 1098987168514752548) (lf 1206980094170578948)) (node (lf 1107989974220161190) (lf 14630469672) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123159866687688) (lf 1004418174752014344) (lf 123159866687688) (lf 123159866687688)) (node (lf 66528440393833) (lf 7248535632) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 98966516703364) (lf 1116998271643877440) (lf 9002902918560800620594) (lf 98966516703364)) (node (lf 680003) (lf 8265006136212335362102) (lf 680003) (lf 680003)) (node (lf 141302345474265) (lf 801722103908155412) (lf 141302345474265) (lf 141302345474265)) (node (lf 2105535) (lf 9002677715489687502856) (lf 2105535) (lf 2105535))) (node (node (lf 1319067) (lf 8855301925681393827856) (lf 8560280160873489334360) (lf 1319067)) (node (lf 99135754527527676485877768) (lf 981896882375311432) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129454227529) (lf 134155384815652) (lf 62129454227529) (lf 62129454227529)) (node (lf 3375389) (lf 1044909887589253128) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764803079) (lf 3490135) (lf 909808493958610964) (lf 4764803079)) (node (lf 1433745) (lf 981883680853491752) (lf 1433745) (lf 1433745)) (node (lf 12470404365078690807826) (lf 9150566962934502342742) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7718199347) (lf 1098986069003329604) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706439) (lf 3506559) (lf 1098997064119549988) (lf 13892706439)) (node (lf 434217) (lf 100067235512366) (lf 434217) (lf 434217)) (node (lf 138003407855819) (lf 122605478772748) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153058410315284696) (lf 990910678095855704) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 5972860937) (lf 1008919577168183374) (lf 972885277557784644) (lf 5972860937)) (node (lf 918844288368394372) (lf 105565599039546) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 106994141370981130044981282) (lf 1004421474092253204) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034801) (lf 747672310303211528) (lf 8658034801) (lf 8658034801))) (node (node (lf 2214830097) (lf 1117004867438575632) (lf 2214830097) (lf 2214830097)) (node (lf 1044953874296242312) (lf 138551887888456) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132506789388489) (lf 1004421475300212774) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326245) (lf 111055640756236) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1122313) (lf 3318163) (lf 882796790993436708) (lf 1122313)) (node (lf 102816619602099) (lf 12482723880) (lf 102816619602099) (lf 102816619602099)) (node (lf 103367511432038939215151126) (lf 115461539487826) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13724918087124272316468) (lf 122608834936902) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1204243) (lf 1008895937198424092) (lf 8560181054193896308774) (lf 1204243)) (node (lf 1126004372998078618) (lf 7600923348458071916596) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709890977997) (lf 111063492804620) (lf 123709890977997) (lf 123709890977997)) (node (lf 16846250203) (lf 1098999263142862940) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627467) (lf 7084252365015470014480) (lf 108858899562566) (lf 12550627467)) (node (lf 113812943986823) (lf 927853686309896256) (lf 113812943986823) (lf 113812943986823)) (node (lf 7852597349) (lf 105015306240036) (lf 7852597349) (lf 7852597349)) (node (lf 3195139) (lf 882780301003620360) (lf 3195139) (lf 3195139))) (node (node (lf 319523) (lf 8855446040869469945872) (lf 319523) (lf 319523)) (node (lf 120410416439435) (lf 1117005970976735310) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255266891) (lf 6375997482) (lf 8255266891) (lf 8255266891)) (node (lf 3391803) (lf 891820483057057804) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 747678904554389524) (lf 1138821)) (node (lf 1035927981531652258) (lf 9150449837458353291292) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 131405532717255) (lf 123159127523406) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194347) (lf 1004421476105519154) (lf 16175194347) (lf 16175194347))) (node (node (lf 2885787659) (lf 3195245) (lf 1098976173398310948) (lf 2885787659)) (node (lf 64324987297813) (lf 1671208) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401673) (lf 1004400582565707784) (lf 5973401673) (lf 5973401673)) (node (lf 7986667575) (lf 122609640030288) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946329107) (lf 837769597188259894) (lf 111057922768938) (lf 1946329107)) (node (lf 516143) (lf 131953475846196) (lf 516143) (lf 516143)) (node (lf 1827035) (lf 14966161420) (lf 1827035) (lf 1827035)) (node (lf 1056891) (lf 666607514057605128) (lf 1056891) (lf 1056891))) (node (node (lf 14832345237) (lf 8264952072126085890064) (lf 1098997064119550032) (lf 14832345237)) (node (lf 57729259986953) (lf 8265123235300205346880) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 122610042732580) (lf 16040927463) (lf 16040927463)) (node (lf 3326221) (lf 7969939270536971042824) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483134469) (lf 3244369) (lf 909808493555695636) (lf 2483134469)) (node (lf 10994736874783047434250) (lf 136349911810076) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62127843385361) (lf 136353804124246) (lf 62127843385361) (lf 62127843385361)) (node (lf 13577380161132323209296) (lf 945863680263340100) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1140973575) (lf 3252619) (lf 115454224498724) (lf 1140973575)) (node (lf 4362526773) (lf 16912449576) (lf 4362526773) (lf 4362526773)) (node (lf 136354476007624) (lf 990866691188293640) (lf 136354476007624) (lf 136354476007624)) (node (lf 8121131113) (lf 972892981051457618) (lf 8121131113) (lf 8121131113))) (node (node (lf 5838659603) (lf 1008916278633300040) (lf 990889780731052082) (lf 5838659603)) (node (lf 1728707) (lf 918844287360761910) (lf 1728707) (lf 1728707)) (node (lf 9445746397716005191840) (lf 1004410478975811604) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2056383) (lf 882780298319003656) (lf 2056383) (lf 2056383))) (node (node (lf 1826977) (lf 7600959357463881646096) (lf 1826977) (lf 1826977)) (node (lf 110514274869385) (lf 113263120072776) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642281) (lf 1004400584578973734) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522845) (lf 882786895388639244) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4765048839) (lf 3277145) (lf 1044916484390387732) (lf 4765048839)) (node (lf 1581201) (lf 900819985864507432) (lf 1581201) (lf 1581201)) (node (lf 133605361377491) (lf 9150666042126304673878) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662515) (lf 1004413780866187334) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361898509) (lf 864780748316999696) (lf 134148204101668) (lf 44531361898509)) (node (lf 8120705065) (lf 8855301942174068244526) (lf 8120705065) (lf 8120705065)) (node (lf 8191345281055680184474) (lf 105014500835340) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056315) (lf 1044957723592818776) (lf 2056315) (lf 2056315))) (node (node (lf 1946378251) (lf 15033172003) (lf 1098986069003206724) (lf 1946378251)) (node (lf 1630279) (lf 927853685907243066) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 1044957719029415956) (lf 1876163) (lf 1876163)) (node (lf 17249050873) (lf 747672312182259720) (lf 17249050873) (lf 17249050873))) (node (node (lf 532513) (lf 8265069165716397735952) (lf 532513) (lf 532513)) (node (lf 58829979607051) (lf 8265123239698251857992) (lf 58829979607051) (lf 58829979607051)) (node (lf 1117024664621465828) (lf 1044957720237375526) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326247) (lf 120952453365772) (lf 3326247) (lf 3326247)))) (node (node (node (lf 22541129293829) (lf 3473761) (lf 972868784883023908) (lf 22541129293829)) (node (lf 102816619585683) (lf 927847081589604392) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804250415303) (lf 127556167467103) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641320629) (lf 111057050402890) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3422740499) (lf 105564055535656) (lf 1098969576328790054) (lf 3422740499)) (node (lf 1532061) (lf 9150449850652492824628) (lf 1532061) (lf 1532061)) (node (lf 121510733389981) (lf 6375997452) (lf 121510733389981) (lf 121510733389981)) (node (lf 2072701) (lf 1099005865245966440) (lf 2072701) (lf 2072701))) (node (node (lf 1286173) (lf 810727101253877776) (lf 1044943972449714246) (lf 1286173)) (node (lf 118211393151111) (lf 1080976073640771648) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315693637) (lf 107758515421220) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 7969885227341442498568) (lf 3293443) (lf 3293443))) (node (node (lf 1466531) (lf 900805692213231644) (lf 1466531) (lf 1466531)) (node (lf 8634058123378647646346) (lf 15034056800) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 137454927306954) (lf 122610311200810) (lf 137454927306954) (lf 137454927306954)) (node (lf 3375425) (lf 107759387836428) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 115454224498700) (lf 155653)) (node (lf 10773348927598900822020) (lf 98966515908636) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13758972100) (lf 1008923977966157910) (lf 13758972100) (lf 13758972100)) (node (lf 1639371844329750628) (lf 134148203995178) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 79791760605864921497911300) (lf 3195235) (lf 111055640805412) (lf 79791760605864921497911300)) (node (lf 8929061901273685835922) (lf 1116998268757737512) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116066455) (lf 860268901815189512) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135043461982863588) (lf 972888576562495562) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10134659219) (lf 1335336) (lf 1098976173398310954) (lf 10134659219)) (node (lf 1581213) (lf 8855337974269622157364) (lf 1581213) (lf 1581213)) (node (lf 1008927827197264028) (lf 118760074313740) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 14020102025499227619436) (lf 666607512983797768) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10477894764999764770828) (lf 927820693310341136) (lf 111057922818122) (lf 10477894764999764770828)) (node (lf 8486466157489704943750) (lf 8855365002464456196160) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443580645) (lf 111057050353700) (lf 16443580645) (lf 16443580645)) (node (lf 3457287) (lf 909801896888844296) (lf 3457287) (lf 3457287)))) (node (node (node (lf 1335431) (lf 3244363) (lf 81369229459476) (lf 1335431)) (node (lf 22542605918217) (lf 8265042150715703230492) (lf 22542605918217) (lf 22542605918217)) (node (lf 1071978770998050958) (lf 8855401038958056620110) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943791) (lf 97863783407666) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624369291) (lf 3285391) (lf 1044942872669356068) (lf 13624369291)) (node (lf 134152566751380) (lf 13825065000) (lf 134152566751380) (lf 134152566751380)) (node (lf 8120901705) (lf 909832137216704520) (lf 8120901705) (lf 8120901705)) (node (lf 16577880279) (lf 120952655151184) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182836931262867980292) (lf 12483584058) (lf 7248412714) (lf 10182836931262867980292)) (node (lf 1581121) (lf 7084387493895012302902) (lf 1581121) (lf 1581121)) (node (lf 70925010313297) (lf 81370236092436) (lf 70925010313297) (lf 70925010313297)) (node (lf 974959) (lf 7453151213295266594824) (lf 974959) (lf 974959))) (node (node (lf 221207) (lf 102264245534736) (lf 1099005860212703312) (lf 221207)) (node (lf 48933166948361) (lf 9150593972437638709312) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911015) (lf 127550328922148) (lf 16040911015) (lf 16040911015)) (node (lf 3424531) (lf 8117540244724680163336) (lf 3424531) (lf 3424531)))) (node (node (node (lf 10000343173) (lf 3195219) (lf 8560090972305744085012) (lf 10000343173)) (node (lf 11142328850567594852366) (lf 927837185984806952) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12396716473473078771728) (lf 138553095848026) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1990771) (lf 1004423676336767044) (lf 1990771) (lf 1990771))) (node (node (lf 5301723143) (lf 3391869) (lf 134148203872292) (lf 5301723143)) (node (lf 532535) (lf 1080987063388209192) (lf 532535) (lf 532535)) (node (lf 51133398212635) (lf 74774039224328) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905775456473) (lf 1044950569250971730) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12282159239) (lf 1671363) (lf 1098976173398786098) (lf 12282159239)) (node (lf 11953940559313576148996) (lf 8043708257722201391158) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 942181) (lf 105013293219860) (lf 942181) (lf 942181)) (node (lf 1958079) (lf 972852292208590856) (lf 1958079) (lf 1958079))) (node (node (lf 1237135) (lf 8855337954478412857360) (lf 1237135) (lf 1237135)) (node (lf 119310502109321) (lf 9150512912042392404040) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807456308923179341512744) (lf 909832139229970470) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3490079) (lf 972858889278226444) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355786375) (lf 3490139) (lf 972858890620960788) (lf 13355786375)) (node (lf 1466419) (lf 1080963973643681832) (lf 1466419) (lf 1466419)) (node (lf 1089990970752647314) (lf 12818571276) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16309182643) (lf 972886377539240006) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035389073414974177288) (lf 1080953530431176720) (lf 801732000385220646) (lf 10035389073414974177288)) (node (lf 32439015923739) (lf 100067638165556) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057755) (lf 122607492284428) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255135803) (lf 1098997064119607384) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959644171) (lf 16644333688) (lf 1044942872938086468) (lf 3959644171)) (node (lf 56630687883271) (lf 109964048269376) (lf 56630687883271) (lf 56630687883271)) (node (lf 1990891) (lf 1099000914557960212) (lf 1990891) (lf 1990891)) (node (lf 17249018081) (lf 1098953083654062088) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805813393) (lf 123154966773776) (lf 10805813393) (lf 10805813393)) (node (lf 120410416455883) (lf 9298167929425630068808) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925227) (lf 107764957872170) (lf 1925227) (lf 1925227)) (node (lf 3457327) (lf 91264834125836) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 155655) (lf 3260741) (lf 7248412684) (lf 155655)) (node (lf 30239724199943) (lf 102265050841116) (lf 30239724199943) (lf 30239724199943)) (node (lf 1695823) (lf 1008926176989413466) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 1004410480989077554) (lf 1957999) (lf 1957999))) (node (node (lf 900799099506311300) (lf 3342691) (lf 882803388063301668) (lf 900799099506311300)) (node (lf 7852171315) (lf 13422362664) (lf 7852171315) (lf 7852171315)) (node (lf 9076798002144061472918) (lf 74773166325768) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1135041812513980596) (lf 1044957722653294666) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12013723795) (lf 131952334995496) (lf 972885277557686314) (lf 12013723795)) (node (lf 16980025501) (lf 1080976072835465268) (lf 16980025501) (lf 16980025501)) (node (lf 1135030266232406172) (lf 120952655151116) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 16980599029) (lf 909801896485683208) (lf 16980599029) (lf 16980599029))) (node (node (lf 10478164982626875768844) (lf 1116971880478474256) (lf 990907372917112912) (lf 10478164982626875768844)) (node (lf 57729259987013) (lf 119859653066816) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 6375997476) (lf 1892455) (lf 1892455)) (node (lf 3293449) (lf 9002920909869565952008) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 1044916484390027284) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 7896134290838605381660) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843434569) (lf 9150566958536455831630) (lf 62127843434569) (lf 62127843434569)) (node (lf 8855513644349823500462) (lf 1004411581708681284) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9887580933094851559428) (lf 3506545) (lf 945864778902454308) (lf 9887580933094851559428)) (node (lf 100617327796375) (lf 1117005965339246632) (lf 100617327796375) (lf 100617327796375)) (node (lf 136903762043081) (lf 74773166686216) (lf 136903762043081) (lf 136903762043081)) (node (lf 16577650871) (lf 127558314950736) (lf 16577650871) (lf 16577650871))) (node (node (lf 98966516703378) (lf 12886237248) (lf 882803388868755506) (lf 98966516703378)) (node (lf 565315) (lf 7600923349557583544374) (lf 565315) (lf 565315)) (node (lf 106390194929471084095537184) (lf 105013292908564) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105591) (lf 8117233999950018412552) (lf 2105591) (lf 2105591))) (node (node (lf 778263) (lf 105562780467216) (lf 1044950569519480914) (lf 778263)) (node (lf 57729796874249) (lf 927853686846767176) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266164902) (lf 14966161444) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326229) (lf 8560280116893024223240) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1105927) (lf 3342675) (lf 891794095449096212) (lf 1105927)) (node (lf 131403384938639) (lf 900818886352863272) (lf 131403384938639) (lf 131403384938639)) (node (lf 63227757748243) (lf 138555109113976) (lf 63227757748243) (lf 63227757748243)) (node (lf 7852679219) (lf 107759388057668) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745239183) (lf 3359103) (lf 990910671452045348) (lf 11745239183)) (node (lf 991287) (lf 6715425586424339398702) (lf 991287) (lf 991287)) (node (lf 138003542139091) (lf 1099000913752653832) (lf 138003542139091) (lf 138003542139091)) (node (lf 141303956185305) (lf 122609640243282) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 188437) (lf 131955086458947) (lf 9002902928456405270596) (lf 188437)) (node (lf 125907571875973) (lf 8265123229802647207990) (lf 125907571875973) (lf 125907571875973)) (node (lf 876579) (lf 1004418175557320724) (lf 876579) (lf 876579)) (node (lf 8658067569) (lf 1098953083654012936) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826959) (lf 981896878617214992) (lf 1826959) (lf 1826959)) (node (lf 972888033719779464) (lf 123158724870216) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132506789404873) (lf 945860936248999974) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227941) (lf 91262015537164) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355901063) (lf 3277149) (lf 1098959680724369428) (lf 13355901063)) (node (lf 32439284424723) (lf 900822184887795752) (lf 32439284424723) (lf 32439284424723)) (node (lf 65426781003847) (lf 107764958093380) (lf 65426781003847) (lf 65426781003847)) (node (lf 13724936103172250681444) (lf 1044943972181205062) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9731956873) (lf 864776894657355804) (lf 8560172046994641551398) (lf 9731956873)) (node (lf 12550824091) (lf 8264979113515059462196) (lf 12550824091) (lf 12550824091)) (node (lf 1567320846489067610) (lf 108864469516300) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16980598971) (lf 120959097733212) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698127515) (lf 1080987066810892384) (lf 972886377069412422) (lf 14698127515)) (node (lf 98531217821732469624815622) (lf 8855337980866691924032) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8929278100447367282850) (lf 12818137124) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248821441) (lf 882780299124572168) (lf 17248821441) (lf 17248821441))) (node (node (lf 15101075617) (lf 9150548910053085855760) (lf 15101075617) (lf 15101075617)) (node (lf 120410282221707) (lf 981897982155374670) (lf 120410282221707) (lf 120410282221707)) (node (lf 7315742763) (lf 111063492804650) (lf 7315742763) (lf 7315742763)) (node (lf 3309875) (lf 882803388063301644) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 548883) (lf 3211591) (lf 1098993765584617484) (lf 548883)) (node (lf 100617059360903) (lf 8043645193033766928412) (lf 100617059360903) (lf 100617059360903)) (node (lf 100949364644900102929465358) (lf 1117024662674407536) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449960527) (lf 1004418177570586674) (lf 7449960527) (lf 7449960527))) (node (node (lf 109960827576452) (lf 3309929) (lf 972875381952888868) (lf 109960827576452)) (node (lf 3557072917) (lf 1117002666804314152) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769431) (lf 105012487602184) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147447) (lf 1098989367538212938) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161436819) (lf 864790095440904244) (lf 111056043720746) (lf 14161436819)) (node (lf 532543) (lf 117659824472116) (lf 532543) (lf 532543)) (node (lf 778327) (lf 127558314950668) (lf 778327) (lf 778327)) (node (lf 17249050845) (lf 990866690986311688) (lf 17249050845) (lf 17249050845))) (node (node (lf 10805813397) (lf 918833289694183440) (lf 990910671452045392) (lf 10805813397)) (node (lf 44535120453641) (lf 138551351017536) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 122609640030244) (lf 7986798663) (lf 7986798663)) (node (lf 3244301) (lf 1044909887320621064) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483101701) (lf 3539279) (lf 747678907372978196) (lf 2483101701)) (node (lf 7046766601) (lf 119857237147676) (lf 7046766601) (lf 7046766601)) (node (lf 62127843434513) (lf 119861129461846) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722695761) (lf 107758515519556) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1206980094371930116) (lf 3277173) (lf 111056043720740) (lf 1206980094371930116)) (node (lf 1107989974220161174) (lf 15033172008) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 136354476007638) (lf 972852292208812040) (lf 136354476007638) (lf 136354476007638)) (node (lf 8121147497) (lf 14966161488) (lf 8121147497) (lf 8121147497))) (node (node (lf 1237015) (lf 112163609141320) (lf 909824986633027634) (lf 1237015)) (node (lf 1614019) (lf 8855301946572114755638) (lf 1614019) (lf 1614019)) (node (lf 123709890961569) (lf 1004400583371014164) (lf 123709890961569) (lf 123709890961569)) (node (lf 2056439) (lf 747672307484622856) (lf 2056439) (lf 2056439))) (node (node (lf 1319063) (lf 9150449830861283524624) (lf 1044953868054364248) (lf 1319063)) (node (lf 99135754527527676485861384) (lf 1008918480139583560) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129454227497) (lf 105014500868134) (lf 62129454227497) (lf 62129454227497)) (node (lf 3391773) (lf 9003056017858387312648) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764852231) (lf 3178841) (lf 945837291111841812) (lf 4764852231)) (node (lf 1974447) (lf 1008905279020367912) (lf 1974447) (lf 1974447)) (node (lf 12470512451469747699730) (lf 8855446079352376918102) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577896691) (lf 1099000917779185732) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892968591) (lf 3539327) (lf 1044956066809085988) (lf 13892968591)) (node (lf 8120606761) (lf 918839888777314350) (lf 8120606761) (lf 8120606761)) (node (lf 120410684874907) (lf 12818087948) (lf 120410684874907) (lf 120410684874907)) (node (lf 1121531563521933528) (lf 990910671653404760) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 729109) (lf 1080977171206242382) (lf 990899676335702084) (lf 729109)) (node (lf 8412634141899923931268) (lf 8265006138411358617658) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892581) (lf 1004423673115541524) (lf 1892581) (lf 1892581)) (node (lf 8657969249) (lf 7969741112153366380552) (lf 8657969249) (lf 8657969249))) (node (node (lf 4362346525) (lf 113259361976336) (lf 4362346525) (lf 4362346525)) (node (lf 1663051) (lf 8043744296414825070664) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 990896932522786854) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162407) (lf 5369004044) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1140924423) (lf 3375457) (lf 891803990382395428) (lf 1140924423)) (node (lf 100617462112403) (lf 1008908577555300392) (lf 100617462112403) (lf 100617462112403)) (node (lf 103367511432038939215052822) (lf 118760074371160) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13724936101522781798452) (lf 1098987168514957382) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1543675923) (lf 1080953531236483100) (lf 972868784883367974) (lf 1543675923)) (node (lf 12953542837) (lf 105565196386356) (lf 12953542837) (lf 12953542837)) (node (lf 139103322218715) (lf 111057050353676) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846250171) (lf 1099000919389798492) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111115) (lf 7379400270195359711248) (lf 1098987168514834502) (lf 14698111115)) (node (lf 127008023060679) (lf 13691781184) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258181) (lf 97862910623780) (lf 7047258181) (lf 7047258181)) (node (lf 3219847) (lf 9002893888271801679880) (lf 3219847) (lf 3219847))) (node (node (lf 352291) (lf 9150593946049359642640) (lf 352291) (lf 352291)) (node (lf 8634058124478226456770) (lf 1135020369486250062) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7181262891) (lf 14965932074) (lf 7181262891) (lf 7181262891)) (node (lf 3506491) (lf 107757508788236) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 801722100888141844) (lf 1204357)) (node (lf 1035923583015338118) (lf 9298023790048298139676) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 113813078204559) (lf 131955220676686) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194343) (lf 1004423675128807474) (lf 16175194343) (lf 16175194343))) (node (node (lf 5033271307) (lf 3244397) (lf 891820483057057828) (lf 5033271307)) (node (lf 12148170901) (lf 123158993305640) (lf 12148170901) (lf 12148170901)) (node (lf 8120901719) (lf 882780300131205128) (lf 8120901719) (lf 8120901719)) (node (lf 16712130803) (lf 118760074313808) (lf 16712130803) (lf 16712130803))) (node (node (lf 3556941843) (lf 864791194952532022) (lf 1098989367538040874) (lf 3556941843)) (node (lf 1581247) (lf 136351522422836) (lf 1581247) (lf 1581247)) (node (lf 1827031) (lf 134153237331980) (lf 1827031) (lf 1827031)) (node (lf 1056879) (lf 6124985639985762959368) (lf 1056879) (lf 1056879))) (node (node (lf 990879889489084564) (lf 8855247882485865283600) (lf 1044956066809086032) (lf 990879889489084564)) (node (lf 48933703852101) (lf 8855419045659984740416) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577798375) (lf 120959097602084) (lf 16577798375) (lf 16577798375)) (node (lf 3375377) (lf 8117513223126915891208) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630618117) (lf 3260753) (lf 81369229508628) (lf 4630618117)) (node (lf 10994736881380117200906) (lf 138548935098396) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62128917192721) (lf 138552827412566) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577380161132188991568) (lf 1004418178778546244) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 3154255887) (lf 3449251) (lf 118753162035236) (lf 3154255887)) (node (lf 3691421737) (lf 1008923970718318632) (lf 3691421737) (lf 3691421737)) (node (lf 1794139) (lf 1004423672310235144) (lf 1794139) (lf 1794139)) (node (lf 8121131097) (lf 972892974609006674) (lf 8121131097) (lf 8121131097))) (node (node (lf 5838659591) (lf 1080973872671359048) (lf 1044932977064804402) (lf 5838659591)) (node (lf 1613893) (lf 1008918478931623990) (lf 1613893) (lf 1613893)) (node (lf 1153045214564941984) (lf 891794096455729172) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023663) (lf 891787497707962376) (lf 2023663) (lf 2023663))) (node (node (lf 1269911) (lf 109960827043856) (lf 1269911) (lf 1269911)) (node (lf 128107668906183) (lf 7896134315027861192776) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129453998121) (lf 882810541465698342) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359007) (lf 891794094777597964) (lf 3359007) (lf 3359007)))) (node (node (node (lf 79187223900077411688054791) (lf 3342681) (lf 81371108868116) (lf 79187223900077411688054791)) (node (lf 1974465) (lf 112162400288808) (lf 1974465) (lf 1974465)) (node (lf 120410953375891) (lf 8855446081551400173658) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880275) (lf 108858027147334) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361898505) (lf 900809545336029200) (lf 909818389160345638) (lf 44531361898505)) (node (lf 991297) (lf 119858445107246) (lf 991297) (lf 991297)) (node (lf 9224371956933029675162) (lf 122606686879756) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615731) (lf 118760074477656) (lf 8389615731) (lf 8389615731))) (node (node (lf 3959660571) (lf 15033720928) (lf 8117540277710028996676) (lf 3959660571)) (node (lf 47834058006599) (lf 123157785346106) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876131) (lf 105013293449236) (lf 1876131) (lf 1876131)) (node (lf 17249050865) (lf 9002758780282980319240) (lf 17249050865) (lf 17249050865))) (node (node (lf 794657) (lf 8855364976076177129488) (lf 794657) (lf 794657)) (node (lf 12175328519692063694914) (lf 8855419050058031251528) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1080992019110461640) (lf 105014501408806) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3162411) (lf 127550328438796) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2751602697) (lf 3490145) (lf 990883183660941348) (lf 2751602697)) (node (lf 6863008549520194945170) (lf 12885426216) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441649815) (lf 134153237332063) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664576181) (lf 122609103142986) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5570224147) (lf 109955994943523) (lf 8560262118987189125158) (lf 5570224147)) (node (lf 2072763) (lf 918844287226544180) (lf 2072763) (lf 2072763)) (node (lf 139103322218701) (lf 14965932044) (lf 139103322218701) (lf 139103322218701)) (node (lf 68727732084845) (lf 1099005860212703327) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 15944730714125) (lf 819734300642836496) (lf 9003056051943247773766) (lf 15944730714125)) (node (lf 8486466157489772093634) (lf 1117004870659801152) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315693605) (lf 122608700391460) (lf 7315693605) (lf 7315693605)) (node (lf 3318163) (lf 8117459179931387346952) (lf 3318163) (lf 3318163))) (node (node (lf 10773132748219717271556) (lf 927827290380107804) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8634058124478159274122) (lf 16107798640) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930667) (lf 127550328922154) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408193) (lf 1098986069003108364) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 286725) (lf 3178821) (lf 118753162035212) (lf 286725)) (node (lf 1368103) (lf 8264952078723155656732) (lf 1368103) (lf 1368103)) (node (lf 14765629642) (lf 1080981572004216918) (lf 14765629642) (lf 14765629642)) (node (lf 1639378441600868458) (lf 134155384815658) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 110510650499207) (lf 3228003) (lf 5369053220) (lf 110510650499207)) (node (lf 1482805) (lf 1135012667535654952) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 666607518017028104) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9298276040563618513076) (lf 1004421477716131914) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10403094675) (lf 119852807553059) (lf 909834881834975274) (lf 10403094675)) (node (lf 2072769) (lf 927853685504589876) (lf 2072769) (lf 2072769)) (node (lf 1135030266232520860) (lf 118753631862796) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 14020102025499227619420) (lf 74769206706184) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10478164982626875818004) (lf 9664004112) (lf 1098989367538090058) (lf 10478164982626875818004)) (node (lf 1646665) (lf 9150512907644345892928) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 122609103093796) (lf 15638241477) (lf 15638241477)) (node (lf 3178761) (lf 7748542312855034740744) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204363) (lf 3260747) (lf 945837291111481364) (lf 1204363)) (node (lf 57727112241189) (lf 13691486236) (lf 57727112241189) (lf 57727112241189)) (node (lf 1071978770998018190) (lf 9150548944137946316878) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040911055) (lf 122607492759602) (lf 16040911055) (lf 16040911055))) (node (node (lf 111061010333835) (lf 3375473) (lf 107759387836452) (lf 111061010333835)) (node (lf 1499191) (lf 981897974504865832) (lf 1499191) (lf 1499191)) (node (lf 12691900407449987498056) (lf 909801897895477256) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16577880247) (lf 122610311200848) (lf 16577880247) (lf 16577880247))) (node (node (lf 99516339626117) (lf 1080966176089964602) (lf 134148203872298) (lf 99516339626117)) (node (lf 1441222253865320480) (lf 102266795671606) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 53332555735073) (lf 122605478903828) (lf 53332555735073) (lf 53332555735073)) (node (lf 909407) (lf 666607517010395144) (lf 909407) (lf 909407))) (node (node (lf 221199) (lf 7379562399781945344016) (lf 134148204101712) (lf 221199)) (node (lf 57729259970569) (lf 9298167925027583557696) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 127558314950692) (lf 16577781959) (lf 16577781959)) (node (lf 3178773) (lf 8560262102494514708488) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221568645) (lf 3227987) (lf 9002812830075578630164) (lf 13221568645)) (node (lf 11142328850567594819598) (lf 11677319208) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1728595) (lf 131956428636256) (lf 1728595) (lf 1728595)) (node (lf 7986913395) (lf 1044942872669577284) (lf 7986913395) (lf 7986913395))) (node (node (lf 5301985295) (lf 3416479) (lf 1044950569250865188) (lf 5301985295)) (node (lf 8120705079) (lf 1117015860944044072) (lf 8120705079) (lf 8120705079)) (node (lf 104576584825608357357961242) (lf 122604674187272) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956283625) (lf 1044957723190165586) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429642887) (lf 119860458971226) (lf 891820483728162884) (lf 14429642887)) (node (lf 1459221259480481796) (lf 123157516910646) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 876647) (lf 81370236452884) (lf 876647) (lf 876647)) (node (lf 9445859000902036996286) (lf 990866690986508296) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564823) (lf 9298059812248247402512) (lf 1564823) (lf 1564823)) (node (lf 128106595131529) (lf 9298086864632337252424) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751456828358694338600) (lf 1004413778718703654) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522847) (lf 990873288056143884) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208351879) (lf 3539291) (lf 9002983966861419020308) (lf 11208351879)) (node (lf 32439284441139) (lf 1116992771199516712) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206034056095482002) (lf 122605479125012) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9224480056519836713138) (lf 1004421477447696454) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035389081661512728588) (lf 1116982327450206224) (lf 9002812839971183280166) (lf 10035389081661512728588)) (node (lf 67623924949035) (lf 8264961099116549947444) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555816989) (lf 107764957872140) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599027) (lf 1099000919121363032) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107389979) (lf 16912769148) (lf 9003056050843736145988) (lf 6107389979)) (node (lf 98531217821735768226848834) (lf 7896107289032050409536) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925283) (lf 105014500835364) (lf 1925283) (lf 1925283)) (node (lf 17249018049) (lf 801715505831755784) (lf 17249018049) (lf 17249018049))) (node (node (lf 15100813469) (lf 131951059927056) (lf 15100813469) (lf 15100813469)) (node (lf 129206509478091) (lf 9150666034429723279432) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449976939) (lf 107758515421226) (lf 7449976939) (lf 7449976939)) (node (lf 3506479) (lf 1044926379994693644) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 548871) (lf 3293509) (lf 134148203872268) (lf 548871)) (node (lf 56628003266567) (lf 7379562406379015110684) (lf 56628003266567) (lf 56628003266567)) (node (lf 44535523139655) (lf 1080983771027472474) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211051) (lf 1004411580500721714) (lf 7584211051) (lf 7584211051))) (node (node (lf 900799099506311300) (lf 3178857) (lf 891810587452260388) (lf 900799099506311300)) (node (lf 29140480991253) (lf 963880277192015912) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798001593970114710) (lf 122604673597448) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135043461982748852) (lf 111063493083210) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14161207443) (lf 136350381572136) (lf 1098986069003108394) (lf 14161207443)) (node (lf 2072733) (lf 113261777895476) (lf 2072733) (lf 2072733)) (node (lf 1826911) (lf 122610311200780) (lf 1826911) (lf 1826911)) (node (lf 16980599005) (lf 74772159496200) (lf 16980599005) (lf 16980599005))) (node (node (lf 10537361557) (lf 1134986279256391696) (lf 1044950569250865232) (lf 10537361557)) (node (lf 40136939708425) (lf 123158187999296) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986815079) (lf 14965932068) (lf 7986815079) (lf 7986815079)) (node (lf 3326217) (lf 945830694042075144) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3408207) (lf 81371108507668) (lf 1089541)) (node (lf 2751766537) (lf 8043708243428550230044) (lf 2751766537) (lf 2751766537)) (node (lf 44535523123217) (lf 8855446074954330406990) (lf 44535523123217) (lf 44535523123217)) (node (lf 1974385) (lf 909834883244310596) (lf 1974385) (lf 1974385))) (node (node (lf 1206973497100812292) (lf 3539313) (lf 972886377069330468) (lf 1206973497100812292)) (node (lf 135801968418983) (lf 1135020364117164072) (lf 135801968418983) (lf 135801968418983)) (node (lf 136904298930377) (lf 122604673957896) (lf 136904298930377) (lf 136904298930377)) (node (lf 9150697582724241866934) (lf 7248412735) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 98966046916740) (lf 1008911880586788928) (lf 882803390747803698) (lf 98966046916740)) (node (lf 581699) (lf 105565330604086) (lf 581699) (lf 581699)) (node (lf 106390194929471084095471648) (lf 81370236141588) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105583) (lf 8559955857719852957704) (lf 2105583) (lf 2105583))) (node (node (lf 778255) (lf 8043645186436697161744) (lf 9003056058540317540434) (lf 778255)) (node (lf 57730333745161) (lf 13691846728) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908841) (lf 134153237332004) (lf 1908841) (lf 1908841)) (node (lf 3408153) (lf 990866692060708872) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1543577607) (lf 3359063) (lf 8560181044298291658772) (lf 1543577607)) (node (lf 1071961176664227982) (lf 112162266054696) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 63228026183699) (lf 8265123247394833252438) (lf 63228026183699) (lf 63228026183699)) (node (lf 7986896947) (lf 122608700719172) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892722831) (lf 3383707) (lf 1044953867785797668) (lf 13892722831)) (node (lf 4362510377) (lf 98967723868206) (lf 4362510377) (lf 4362510377)) (node (lf 138003542139083) (lf 105013292728332) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445854497302812360920) (lf 1098993765584724050) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 270357) (lf 13825064995) (lf 909834882237677636) (lf 270357)) (node (lf 125907840311429) (lf 7379562422871689527354) (lf 125907840311429) (lf 125907840311429)) (node (lf 942147) (lf 972882532805312532) (lf 942147) (lf 942147)) (node (lf 8658067553) (lf 747672307753074696) (lf 8658067553) (lf 8658067553))) (node (node (lf 8191210140627507527822) (lf 1008918476381487120) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1044945627757707400) (lf 131954818023496) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835915977) (lf 1004418176765280294) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260709) (lf 107756703219724) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13356032135) (lf 3293533) (lf 91262283989028) (lf 13356032135)) (node (lf 63225878470707) (lf 112162668757032) (lf 63225878470707) (lf 63225878470707)) (node (lf 47834326425623) (lf 122609103093823) (lf 47834326425623) (lf 47834326425623)) (node (lf 112434676557187077582389300) (lf 1044957722384859206) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10805715081) (lf 927831143905607708) (lf 9002893904764476096550) (lf 10805715081)) (node (lf 16845856947) (lf 7379562419573154644020) (lf 16845856947) (lf 16845856947)) (node (lf 1567305453124927516) (lf 108858027065356) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16846315739) (lf 120953527591004) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627475) (lf 1117024659922944112) (lf 990900775847329862) (lf 12550627475)) (node (lf 118211393167559) (lf 9150485886046581620800) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876069) (lf 6375686180) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 7969876220142187741192) (lf 3162371) (lf 3162371))) (node (node (lf 1008911880453062800) (lf 8265123208911926280208) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 129206375243915) (lf 1008919579919646798) (lf 129206375243915) (lf 129206375243915)) (node (lf 7449960523) (lf 122609103093802) (lf 7449960523) (lf 7449960523)) (node (lf 3277113) (lf 97861903990796) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 990910671452045324) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 8265006121918684200988) (lf 127005875364007) (lf 127005875364007)) (node (lf 100949364644900102929432590) (lf 117661569302606) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449927727) (lf 972882534818578482) (lf 7449927727) (lf 7449927727))) (node (node (lf 1138699) (lf 3342697) (lf 1044932977064558628) (lf 1138699)) (node (lf 7852171301) (lf 1135017065582231592) (lf 7852171301) (lf 7852171301)) (node (lf 6510288983) (lf 122604673646600) (lf 6510288983) (lf 6510288983)) (node (lf 7986896983) (lf 1099000918181838922) (lf 7986896983) (lf 7986896983))) (node (node (lf 7748434236364146507923) (lf 12080144436) (lf 972888576092618794) (lf 7748434236364146507923)) (node (lf 516155) (lf 119858847760436) (lf 516155) (lf 516155)) (node (lf 778319) (lf 12818677772) (lf 778319) (lf 778319)) (node (lf 16980549853) (lf 1044909887320064008) (lf 16980549853) (lf 16980549853))) (node (node (lf 121506840682645) (lf 7600869285471334072336) (lf 1044953867785797712) (lf 121506840682645)) (node (lf 57730333745223) (lf 8043744292016778559552) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798631) (lf 118760074313764) (lf 7986798631) (lf 7986798631)) (node (lf 3260685) (lf 74774039101448) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630585349) (lf 3178833) (lf 8560036929110215540756) (lf 4630585349)) (node (lf 32438747488267) (lf 123155772080156) (lf 32438747488267) (lf 32438747488267)) (node (lf 62128917192777) (lf 123159664394326) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992464) (lf 122608700489796) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1171471) (lf 3309941) (lf 945866977925742628) (lf 1171471)) (node (lf 1107989974220062870) (lf 16107044904) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 136354006221000) (lf 972852292678778888) (lf 136354006221000) (lf 136354006221000)) (node (lf 70926621122665) (lf 134148203995216) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 450583) (lf 927851485340483656) (lf 945853783786258482) (lf 450583)) (node (lf 1630403) (lf 9150449851752004452406) (lf 1630403) (lf 1630403)) (node (lf 1153045214564942040) (lf 882810540257738772) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2056431) (lf 74769609555976) (lf 2056431) (lf 2056431))) (node (node (lf 1319055) (lf 9298023783451228373008) (lf 1099005860212736104) (lf 1319055)) (node (lf 119310502125765) (lf 1080976074177642568) (lf 119310502125765) (lf 119310502125765)) (node (lf 57731139051561) (lf 122606686912550) (lf 57731139051561) (lf 57731139051561)) (node (lf 3473693) (lf 1098953083654602760) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617434119) (lf 3211609) (lf 972858889278717972) (lf 2617434119)) (node (lf 12953444497) (lf 1135006070465789992) (lf 12953444497) (lf 12953444497)) (node (lf 12470512453668770955282) (lf 9150593984532266614870) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846332147) (lf 909835989198389318) (lf 16846332147) (lf 16846332147))) (node (node (lf 1187857) (lf 702640711203520528) (lf 127550597431332) (lf 1187857)) (node (lf 991285) (lf 105564793733166) (lf 991285) (lf 991285)) (node (lf 138003407790235) (lf 6375637004) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153058410315186392) (lf 1004423677678944344) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 729097) (lf 14630469667) (lf 1044942872669454404) (lf 729097)) (node (lf 1026930679425286276) (lf 8855301948771138011194) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925349) (lf 1044940126843371540) (lf 1925349) (lf 1925349)) (node (lf 8657969217) (lf 8117315064743311228936) (lf 8657969217) (lf 8657969217))) (node (node (lf 6509830173) (lf 7896134284241535614992) (lf 6509830173) (lf 6509830173)) (node (lf 58829979639883) (lf 8265105225299742343240) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905372803273) (lf 1004423674323501094) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211559) (lf 115454224138252) (lf 3211559) (lf 3211559)))) (node (node (node (lf 22541129293831) (lf 3408225) (lf 91264834125860) (lf 22541129293831)) (node (lf 133602945179827) (lf 900825483422728232) (lf 133602945179827) (lf 133602945179827)) (node (lf 119311441748167) (lf 122610311200831) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724936103172250566708) (lf 1099000917913403462) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 3422724115) (lf 98966985670696) (lf 1044926379995037734) (lf 3422724115)) (node (lf 1581243) (lf 8265006135112823734324) (lf 1581243) (lf 1581243)) (node (lf 123709890977949) (lf 122609103093772) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846119099) (lf 127550597431391) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698373275) (lf 85771570872336) (lf 8560235114981610897478) (lf 14698373275)) (node (lf 118210990497927) (lf 963882483328925760) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258149) (lf 122607492284452) (lf 7047258149) (lf 7047258149)) (node (lf 3227907) (lf 891787498379329544) (lf 3227907) (lf 3227907))) (node (node (lf 417827) (lf 9298167898639304491024) (lf 417827) (lf 417827)) (node (lf 8043708269824413548682) (lf 14362968150) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943819) (lf 118760074313770) (lf 16040943819) (lf 16040943819)) (node (lf 3522875) (lf 945863679390810124) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3424585) (lf 882786895388770324) (lf 1335429)) (node (lf 1035927981061849222) (lf 7600959364060951412764) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405532717199) (lf 136353267253326) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194319) (lf 1044940128856637490) (lf 16175194319) (lf 16175194319))) (node (node (lf 2885902347) (lf 3260781) (lf 107757508788260) (lf 2885902347)) (node (lf 16443154611) (lf 131955086458920) (lf 16443154611) (lf 16443154611)) (node (lf 66526963769417) (lf 1004410478170505224) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130791) (lf 118753631862864) (lf 16712130791) (lf 16712130791))) (node (node (lf 29139004465171) (lf 12215148598) (lf 118753162035242) (lf 29139004465171)) (node (lf 1564859) (lf 138550545711156) (lf 1564859) (lf 1564859)) (node (lf 1827023) (lf 134148203995148) (lf 1827023) (lf 1827023)) (node (lf 1056863) (lf 666607514460258312) (lf 1056863) (lf 1056863))) (node (node (lf 270363) (lf 7379517363785671557136) (lf 120953527566416) (lf 270363)) (node (lf 57729796874309) (lf 9150566950839874437184) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 120952655151140) (lf 15638257863) (lf 15638257863)) (node (lf 3457297) (lf 8560235080896750436360) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483200005) (lf 3293521) (lf 1098959680723828756) (lf 2483200005)) (node (lf 1433647) (lf 8265105201110486532124) (lf 1433647) (lf 1433647)) (node (lf 12396716473473078771784) (lf 123159932829786) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16175194345) (lf 972885278027612228) (lf 16175194345) (lf 16175194345))) (node (node (lf 5301739535) (lf 3187075) (lf 120952453726244) (lf 5301739535)) (node (lf 450613) (lf 1135024762163740712) (lf 450613) (lf 450613)) (node (lf 51133398278219) (lf 1044909887320743944) (lf 51133398278219) (lf 51133398278219)) (node (lf 8121032793) (lf 1004421478253002834) (lf 8121032793) (lf 8121032793))) (node (node (lf 5838921751) (lf 113263389204558) (lf 97863783284786) (lf 5838921751)) (node (lf 1459221259681833026) (lf 1080976072969682998) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 1153045214564909216) (lf 1004411578487455764) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2023647) (lf 909801896485879816) (lf 2023647) (lf 2023647))) (node (node (lf 1269903) (lf 7896107262643771342864) (lf 1269903) (lf 1269903)) (node (lf 119310502125705) (lf 8043708267617806041160) (lf 119310502125705) (lf 119310502125705)) (node (lf 66527500509225) (lf 882796792805621798) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408159) (lf 909808493555515404) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9597689991) (lf 3359067) (lf 1098959680724140052) (lf 9597689991)) (node (lf 1974417) (lf 927841584031383592) (lf 1974417) (lf 1974417)) (node (lf 1089990970954113218) (lf 9150593986731289870426) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880243) (lf 122608834707526) (lf 16577880243) (lf 16577880243))) (node (node (lf 18143082815497) (lf 927831143100301328) (lf 1044926379994726438) (lf 18143082815497)) (node (lf 991273) (lf 6863008549512073887796) (lf 991273) (lf 991273)) (node (lf 9224371956933029609626) (lf 12818137100) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615707) (lf 118754504335448) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107144219) (lf 15033172035) (lf 8560262135479863541828) (lf 6107144219)) (node (lf 47833655336967) (lf 138550948364346) (lf 47833655336967) (lf 47833655336967)) (node (lf 1925351) (lf 81371108990996) (lf 1925351) (lf 1925351)) (node (lf 17249050849) (lf 909801896485928968) (lf 17249050849) (lf 17249050849))) (node (node (lf 4362346513) (lf 9298086833846011674640) (lf 4362346513) (lf 4362346513)) (node (lf 12175256455500754599946) (lf 9150566955237920948296) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1117020816129425608) (lf 122606687453222) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3309867) (lf 7248052236) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4899086345) (lf 3514795) (lf 1044926379994693668) (lf 4899086345)) (node (lf 8929061901273753084066) (lf 963875879145439272) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 135804116164807) (lf 105012487356424) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028069) (lf 945866978798223434) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5570256915) (lf 109962102112296) (lf 1044926380263669798) (lf 5570256915)) (node (lf 16980074653) (lf 7600959377255090946100) (lf 16980074653) (lf 16980074653)) (node (lf 123709890863261) (lf 115461539381260) (lf 123709890863261) (lf 123709890863261)) (node (lf 70926889558125) (lf 1099005867393450088) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 18143888187405) (lf 864770297587630096) (lf 945866977925791818) (lf 18143888187405)) (node (lf 7896134315035445444742) (lf 113262583201856) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852564549) (lf 108864469516324) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 8560181037701221892104) (lf 3326211) (lf 3326211))) (node (node (lf 10773348927599102173218) (lf 10469310492) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 121509793849541) (lf 16644669560) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727060930661) (lf 127558314950698) (lf 68727060930661) (lf 68727060930661)) (node (lf 3473729) (lf 108857020432396) (lf 3473729) (lf 3473729)))))))
set_option maxRecDepth 524288 in
private def p33991 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x117a179c31f05e5087e0fc821e843707e410d422183f2088213ec1fb04f90a060fd828088cf0cec23344618676118210cc1f904310e0e19b8382891f1474247448d8a3a1232245c51d09150ac619082b0856b0c8415a428583f60a1213fc1fb04fd0a0e0fd8282870b0cdc1c24381866e0e021bec33706f90dfe19b837e87f30ce41fc43fb86720fea232c33b08c9121e28e848689131474244453b8a3214ea270c51b09c1137628d84dc89b7146c26d44df8a36137a8e1c339238514e628c85388a6f146429b453d8a3214f2970c33725c14ae619d92b8a42b147490a525383f6494a912c32124494bbe02491dea5db011495f8128a5d722c433952e9833602523d8c8bd0f614b9e2d5821c8f7f1efc0d846878b0a176c2b0868690a721fc42952e58ce60d1440788b6a5c716a42d086d0849b1d1c12681cea5c301bc2d58384868b0cb41a252df8a221d642964b29a5ae190a52dcb2905b20b1452d4b2996520b2453b44638676118a96ec15d030d1eee40287baa593078c96445318a2214c21abc04706ad4b6e28e851909614b662d085dea5af187430d856ca5ab0b7c16e82cd14b14b4e2d085daa5a3018c967c04501154b3639687350e31118e3328462a597147435483750919118e08a8462a59314443ac852d24b60c9a963c06301151f863fc87e086b30ffc1ac4b37966e0b641628a66966f2a141648b36a58b042c23252c3a56e4aea960c04502564afe011808aa57b147428c84b4a577018c10f52b98a36147422f52b78b5216943a3427183ee09c295ac33b0216118a92ac75d24a94ace19d8462a56322543c6c8730f194abe0228090914f07e42d0821a8fc718ec45387e2a55b02f412342ab8b2e193c155855304261e0444646298aea171a312c6290c4a15b2955c1f5013608f229fc7690a7d4aa62528bd6a54f127424b849b17c54a961d38575068947262f681f501364a2c11e8afba3ee1e42574d1c915f62b8416e8ae895f70b141668afaa5471cd439586d6a5431d34383529f863e195c32d82f2a53b00f494c529b83ea028411e52998af60d1a3eec57b0bda0cb40fa809b007a08f43ee8346901f21cc40747ab90e61eaa94bc6410c7e1d1a94ac2df0ce54a4e38b86888f5b1fe43d652918abe158437c51cb8b56472a212c519019e1092947c76d0a794a362888755087a14ba1a1c32d0af60d0a945c09b24714a262be85ed03ea026c102823b250f47dc3e452858dce1d6c3a35283866e147c28e8384a4ff1db493f5281814208ea3f4c8bf0fd149fe28c81ed0a7d49f606780f0a4f749ec2c0857d22d149ee8538579215149e693c91590afe469a93cc5790af6456a93bc11508cd49d63c48808a4e700dc1a1445d88ba3062938c43d08622722937c7fb24db233c3f1526b8372072c078526990ee499e46387b4a4cb18ec931c8a710591b9e37486e70ad949862fb862c843b07e410e51cb83f2472a92fc15f09914976309863aa3db147c06a91eca4b7200443ec87f10f94966372816705d1495e18f86f524ab186c3a352538cca045414052518caa15b434f868aa467154c9198608a49f0b641648b2aa49b15dc101524b8b32016c1b65249844a491e8e09245810a1f2c3c4c8c10f11490e0bd84bd0db31bec28546d58db21cb436a52418a8e181291fc89d0f9948f611991c0a4771c0c30452398062038405752378ee2201a91ac5532467226445f8882a4631c0c33a41ff83e207fa102c1f100760812917c635245b17ac302522b8bda1812914c3430c124886405889d917622723eed2210fb9489e44c86048ef31de445a8674a44b1ab40a482b4a44707c410248219042488645f8806a43f060c059521d8042006c0474201807a07d42c18200a43715fc0208346a43303e409252178b020a6c10252158d5a05242455213824a1f3c3d4c8a50f51484626481b110c2231c3df520f904222fc3c8520d8d821b1c3a3520b830602d2099c3c9012504b637584dc812b04cc00e812c8127025400c80928c17146429f46078d8a1b343a345438c16150c3035209a3f204a2903c5eb0c11481619a83c306ad001e2a385c4800b001c0029204a3f3041c08281ce8fab171c8fc87d4a3db18ac2124353866a0d4a8e3c1fb0542471a004c009000647b2902c64d04e11f6e28f84248f031e043ed47d98fb2206e439881aa4071814900c62f0bb947968f287dca3ff1ca431d88cd114f233c45351fd917e2082409c33506b11dc63b88812a3f7042409751f9917e223a8efc33523bd47de45f87dc81bb03748ee51f5902a208a8f9c007000617b411d48498ef221228f8c009000222462c8836a8eeb1dd444851ef806200dc7fa48158eea20528f6c5eb07c147ae19a83568faf1f5c46087eaa3d31df43ef51e79042479645f8898a3c71d3431d51e191821f5a8efc58906b1477601a80311fa920a608481308efb1df441451db9f9e161c7ee51d9917e1f528ebc5930b8d47560858130a3a721ec3cfc8ab0f3d47460f2819ca39f050c0a3802ca39b05140a0802ca39701bc10f468f8a360f942124327862a0c9a344c68f0ab21a228e4c2d705a20afc59b51c78212196c14051c59826125c60451c382d605b41fd51c183e208028dfcbb5087a26e28dec437085a2fba1a0c32d068146ee8dc91bb006200d47dc51bba3723c6c01d8f04a37300cc01c803f1e0d) (ReplayFast.packedGroup 6 0x1ecc3db926d0f3e22949a953bd80a2084a9ddc12303a2061a9d4d3a9030d4ee639a86a70d5a4ad426e4831906221ea9dbc10904f94ed60a4848ca76714b4956d2ad0e0d4ec61f6817509bd4eae1f293aaa75f1e9441a53ad82e2073a9d5c72b0e5e137c0df87daa7531ee43fa47858f621e123dac4eb0f694e969d284c8a74f0c5c3f8878305d204d413282b4a74b1fe43fa53a3837e137a9d0c7750f8d4d7e20b84150b224d7c1f1539f815e4e763cd88108fbf1dec3ef539b8b8e4e663ba8808a69f079c9a7539780ca4aba9cac045025d4e4e022927300594e46939808aa71f011c1a9538d808a4e2e8fc812ea713155c2b2868aa70f0dbc1e553859f2a3d041138f52a7071614345538189fa14f29bfc86110ed4df60f384ff269d4dee0ec807d01d14de619381890f722002073c0bf01cd4dde3178262a6eb4cfc1a2416982d205ac01653738cb24ad29b8c207056d20be430882ea6df16f404092faa6db1624345536b8c124da63cd88a2a6cf1a943a353658c32105232fc65f0e8d091630c8244a6c7171c9b0c7750f954d7e3be87c0a6bb00f4059535b80ca02329acc15d03114d5e275874f0a5d4d5643d88a50f3e21d493680bd0c264d4e92e88bf045a03a29a8c15d0dc20baa9a7c7690a794d362c491eaa6971d44384c3270e1222343fe534980fe03a2986c1e326194d1e9818638a68b1dd444d534387aa10529a0c75f09fa4c1299fc7d31021474e8e98530a67b473415b469b818e105a09fc69b027e11d234cc6e102ba0c5c275874f03ae144443a88770fe2499c44682eb05d2061c0c487090e0e2cdc04d85ed0c9a03dc302889923ee1fa43e2823b04e21a6430b8884a67710f4986530b8c224c2a99cc0bf082e0e6c31d5337817a4c46193931101cd1eee3dd88caa66b1684999c06304394cc63108642a65f168410e532d8ea20c9a995c61108294ca62d58382a64f06fc078532582be13a4991c6df09914c8605f861101d208cc31d531f8afa4c76979931ba47e182298cc3e523d91c760f384ff0a7918f61b784270e7a123231bc63d0e3a18da98bc1d5262b1d5c193531389ee14f2988c7a110014c3e3ac8326a61b1d64193925b0a5d4c2e05f8414a61316142ef5307914a18ea457c803115d4c160f5853ca60714c4980c87d11594bfe12d8092a577168495d52fd8b3e177a97dc0e90f4618ea97cc84910194bae42192eaa5ef1b7c26352c38a5a1c24956c88d10ed4a968e980e8a533079c305528f8bda4aac3f087c2a503102c20283e50a0d49ce02f8061039d497e3bd87c0a4ab06c444347a38f4622ba926c61f084d49262bf92e4a477187c321523186de1232914c0bf01d11fde3fb8880a42f04543328282a41700640118130966f1c1c2bc8708849b0c8c12648d5865a48a2155c1f30555234e0fc92c291a300d492448cf8072482a466c5792461231e2bc923a918b00dc95248c18dd249521acc33906b122fe18d92ac917b4b5459b48bb8a324a3a45ac32d253122ae1969272915317d494048918a26497a43fc32f112121ce01f921690cb07c492641fd83e207f2122c31b048908f60fa823c847707d411d452f8a2214ba1b3c32f06cd0db6197836c842707cc109421183e60842123c31b048d0f8619883e0840707c4101480580820d0219fc32d067d0d1e196834688ab0ccc22a4369865e0da21b5c32f06d51146199845088b30ccc22c44538666114a264c5130991105628b84148f4b20143d24803900a200a3fbc8050fed1e8e40287a2836321fc0d847b990fe1ee2419c87f10651fe643f88648f4321fc3d040178ff2005a3e9c7f90fa51e6e3fc879a8f1f1fe43c7477b90e61dea437c87310dd20fe439883e8f3321cc3cc484b90e6212a3bfc8ab0efd229645588a8906322ac41847e591561f92081c8bd0205214645e8850903f22f440f488d918e2312430c8c710c11fce46387f2910b233c4424783919e1e0a42fc8cf10bd213e467884e905b233c41647f1919e1fc2445c8a5116921b6452886c90b7229442d47ef914a1fba435c8bb10d520ee45d883a904b22ec412479591761e5242bc8c110ad20e646088388f8b22fc3e2476f917e1dba421c8bf10851ca646a872891132344394488791a61ca2442c8cd0e51154e44485529107221c2a947c7910a154a3e2c8830aa51f0e44685528f83222c2a941b18f8a06c23dec7c303611e963e381b08f0b1f040d847838f7a06c2081c7a5020501763c1805c8eff1e1402e40178efe005a3bdc77b002d1dde3bb80168ee71dcc00b476f8ede005a3dac1d70a2214bc43b88c70f6a05740c388c50dc21c1c43a88cf0fe20a4c17452f58092204a174c31705d10bae18b82ea898f144c26344718a2a11c2239c51508e511d628a84748833145c20c44178a2e105a1efc33107bd0f8e19883e287bb0cc41ee44578666115a296c5110a5914a628885288a57144429552df83c64b7a1abc33506ad04b628d812c8a7f146429f52bb83f24aea962c33b25894a360f0928ca53717d494d52778cca49da90dc32d24354bce2be8204a4b30c5c92c524b865e492a978c5872409093e191824e8853147c2144355866a0d5226cc51b09b10d4619a835087fb0ce41fe43f786720fda1fac33907e9108e28f84228843147c21044278a3e109a159c32105650ade19082b685730c8415c445f8676)) (q (ReplayFast.packedGroup 6 0xc8c18e8262a91717b44635489897e0f8aa43c3a7068935166a2941ea90b07fca41d23f0c0952062c886352901481e05984e9240d52061c985c4a8ff1afc2e351f5813a0f823f1c09b0f921f443e691f70f32227411d80af2472181430486130e9a1f8c45f4009881e00248fa91f0a8fb16442e24ea391421e64a26423984723a8c5f087450e6651ee191831d24d6190c1315479803247aaa3bc323063a49ac13154758cb24acaa39c703240d51c60118019054604baa37c043006e322aa36c6cb0bb151ae07b80f91ae650d46c8546981363792a33c297040549d601b834524ea02123bcc7791031519611a88090eea0b34314546382021dbaa30c88b0ce55146a288894a8bf132c22f54558086515410154538086514aa2ec6b115d1516e00c9459804604baa2bd3610b8551563e587752821514e9ba8202a8a3203c1a25447a88e4702a11c31f06423944a118e08a89f04c4187868ca89b026c057544b8eea1712a23c39b0fa2203c455542f90a6221aa16cacd11994e869d085c6a82f4d842e253fb8bda1f128e2d1c518093a8e4a682389bc30c8418e88bc9bbb17d41f04dd98ede1f241014d459d46060c6a24dd58032204a6dec573052636f26e4c57726c621926e2c5810522080a4fac49d094627aa4f6c9ed092e27d26e1c517018e06c26dec64d1b69359e42587d09a531dec3e84cdb8b5601bc110494d86420c8c453423984723772137c3bb06ad08e666d942d1ace25346ea826f1a5208e414392f30f9a22744638dc299230d1c9fd8810929b09bc6948d6704720a1c6e4894d192236f26e1c2a31bc125366e4826f1a5201246ee8dc5288a376431a942d25de3784a1787450e66190c1a992f50ade359c0f88239050e2534302889911461f143e9859103fe370c11994169b8b37246b38239050e511c6de83ff1bba371466d857d285a00ec979809d28931f243e887cd23fa1e6444e83e1015e10d430254479b9209bc6948d6704720a1c648c5830086488c3e8880f068a0e1c1c483a11b864e5c64854458b0e4bd2a21c09d28831f443cc80b2a87f16441b3543d8c6a1812a1dc477280301941c153ff814217d41f14dd1813a48e25a4c09d016509be137823906424ffc3e7888b280250f46f08155058a0b746e88b490d0650eaa1ec26f04720a1ca1782dd0ce550ee0a88c912802359c01f93ff0fa2203c9ec83471b794ffe6b3803f04720a1c9ff9222a833203c1a3426f84de37726dac6b90ce509bea168d6704de37642bb8239050e36d401f92230f9a2274a0c86049b6b36d46944db98f9e222c3374db584720a8c6b3826f1bb208c43998741063a378436886bb150909be6b393ff287637846da8239063e0c8418e8b53165e09bc14f8db89b9b19643424db5a87637846b38239050e36d401f92230f921fa46e6831d053e36e40aa82711ba20b343658b92a87750bc6b38239050e36d401f92230f9e222ca1d542f8c9a50bc6dc543b86420c74a1d8b2e9b9b03e407b8dcd286a36e2a1dc239050e0b343395439878650de2c38350a86b0c7c1909433822a19941425431878e011c1aa542f863e0c84322864b050a04546e64db599b634a411c8ddd285a359c1518de10b020a746dc828725e650bc3e68703113a18146da92f30fa21e643e491f700764a24955809b283e0b9430980af03a622fc0c387b90fcd4bc602492f0a85f50b46b38239050e4c72a16c5ed1b6950ae44e8602a85307f4a13c7d10f3202baa12c4cb0a15508e32d827ea8434da4059541f813602caa0ec5ed2555506e3ca87cca83318d46e4541787763242a0ac39b0b22014c1b654138b120d5aa08c38d0b2218a295ac4772569503e23b83bd281b167c1c1540b8ca6040422a5409808a501e085812ea80b16249ecc3c506ad4c460228589078a47aa11cc321063a4f6411c8db926222b8416c8a4895bf19cc566c88b0f9d08e66b3828906424f641918acd063e2b7c6b3940119b637746da803b25e608e411b87d10f9a1e6444e831f063a1824a01c0b30df605ec18854019ace4ffe2be8ddca7f30f1c9fc53fd8c9a19ca45cc67311724fee3e99222a6ef035c9bb53d9a7b20c749fb53f98b0e0d5a9fbc2c9058a292a9ecd3111b720a246b35311863e0c8413f93b70cb634a46f0829b1acd2f8619083231787018c10c4bc1893a4f624e2c3170dc222124e1c75703be4c424ddc9c513762f0421a89c2937710f421889ba938b27145e1843317c14fd6021833f267e47024ebd3f5087210ac4eb53f593d610bc611465f8cc6197a9f9c03f03f94fc63b49304a7df07ac29f53ed837a13829b2c0c726c94fae1d18628a7671d3c9d953e98eca1b4a9f3c0c9019600b29c0c75f27014f960ae93e38dc20ba245dc1ed11754f8635582b8a7bf1d3c272852ea7bb07ac30540e783c210cc07353db83c210e429853d982721a4c23953d78fa61f0a9eac4eb15754f4e2c18344a7a34734016827505694aa645287b697cf13a46254bc597ce10dc2188bc4a54f127461b4c57a54e4aa462b53cd89424f329e7c149091d4f3624b84a317b1471625191c4a797044c08781cea79312845e84be797ce10ac61953c78c56035421353c5832a47e29e1c049025d4f063f987fca77f30549df8c12a7374e6c1a2530f83c64c3a9dfc4371771178e4e98c13087a30522f0c5e10aaa178a9a9c613017a) (ReplayFast.packedGroup 6 0x3cbc91a8f23076e3c9c79586350d722ffc5fe94c58ec61b3ca5ac73d0c8548d602380491e361f8491a8f26a4871154006836ca46b3cbc2c88f310c9616040f883331f6b3ecc78fc5ed1e3d3ece91a943c8fc30124023835f06a2111c1e183b91e561f847914fab888e138c7d54faf8d72129a7d5c4d91f0312fc5fc48c18d5215b236cc35f06a2011c01784470db20f0c1dc88c11f561f847c148c181f2192c46081f11f5e3ea47c0846b29693ebe2c0829b0c9603e497987c90fa21f3c42187ab1116115422b9219119a19d433984bd02f61bec24e94c49183111c7a28f3d0fc311ac5fb848709121cb435081b517fe182c3d4c4a317f51b6607c8047005e3ed436c87a9108e22740238f4b1e921f8431a8f408fc3011c00d8bfd1e9215cc7a58f410fc2190c3b1875d0ed61da45ff8c0116ea2fec35c870325911f8630f861b07f248bc79f47a9808e3d2c7a4864b0036006422a845708d212f47a0863517fa1ea446086430c3e1f841fb8f3e91831c543b485028fc3187c30e838517d2103c79e47a9897a3d2c6458c8f1e8e1c0c25f8c011e7e4b3446083fa8db3192c07c829b0b021ea47d992f30f921f443e788430f56222c22b9219119a19d425e817b0db23eb23d4c5810536192c07c87e10f523ebca5f87c90fa21f3c42187ab1116115c90c92430ce952fe0f888728f530a6c0f8818324321ea4827c7cf10e51f862c0829b0c961f827dac35f06a2011c01780191f6e3ed47a68f99209e3eac1db8f8304624b9e2b8948122f74d848e0504f9f6a3edc7cc863509220f445fe82551536089c9738f5c86bf011c024833d0b120d3c1a6858706bd410e10e8f5ca003038405a4f8b801602aa78bc09d015d3c5625d85b10ec61d1a6b3c5030a1a05b427045b189761a84259435f805e006c00c8f1706be359c2d88f149e331f248e04f15975e0eb482e45b18aae15bc2aa917b204a45ec82f823323821f3444e87c903e20ccc3258f151e3217ac3e286050b622eba78cd17b20a53c56325823323821f24421877122f60fec1fc84bd081a115c228800d08d20e0c800904c9e1b0a448214f07813a52ea6b3c56f1e623c6c7998f050c960a5c3f0d2f30f9e222ca48435f8ab2155c2b78555005e007400d801901f2413c32581511ace3d2c783835f109a210c3d687e111623c3414382931e720a0c171941d1e6d3c367a5864b243219d46da88cd02f61bec7a28f470a1a14cc7a08635175e2ff41c986431e7a187c1c0435f8666115422b8469097a0e0c1fd8f3d1e7e164404e85eb175e25041af925e9acf192c07c833303e20a6c6b38f192982115422b8469097a0e0c1fd8f0b1e1a16442f584bf0aa63c5444587a90cea486437d817b0a15359e0f88d67298e192c07c845508ae11a425e838307f63e047c5846b013a3ea4a5f835f175d531e14d864b01f252f497987c90fa21f3c42187ab1116115c90c86751b6a233425e817b0df653162858fa4a98716441cd805306d552ee2f583e0a96f0e6c5d751db8b264ef28dac5910736171a8c4c3ad0c6a1712827d04f1e9a08c454d504fa2f6413c862517b875a2eba827c233153540061cd887e9e2f155400c904f296e3c5c0a88fb49e2f03e42b7802f0c963c5c8da90cf03e20a6ca60887308ae1f443e784bd0f56222c90c8675119a05ec37d850b23653c5e2ab856f0aaa00bc00c8f1721ae3ecc80c81f11ace192c07c802f0036006422a845708d212f41c183fb22f64624029809d297d3c5e32580f90ade1554a5d91db1e2e530422a8469070640045d78395201553060f88d66a97f0a6c0f8864b01f20ccc3b7801711622134a5c54bb853252f47a4864b01f252fc22a884d10861eb445892190cea23340bd86fb21aa143429a90c101c252ec4e590b124fa0e02a5fd4bd08d20e0c85894bb218152f632580f903e20a6c43987c90f9e210c44594b988aa19cc23490698d6212da827d06920d640b47978fc9052e52e42348383209e416ca5dc395175d52e632592f30f921f44421879908aa004491c905aa96f52e41c1846901f2054ca5b54b9a972054c7bf54b981f211ac5d78399296f3ed47a4864b03e252d622a8d679ace21ca9e7c6ad279d337e1be838500ca0f4a106cce105120a8c1068cdea967084c136d1e10f95083618f832115ca2bac136820ca9631964a57c4cb258952b63e8880f0086160c1a34ccf8b06010c9114237846e339a632c5810c9a080c1388ad38fd21f2211bccd5291e33846678cdf01ee0a3c632858300860cb4106823903e60c7c189832106460c741548223164e2b4c597820305ca090411b830906161f443bd8a0b1696015c0ea9379a65a1e0c3fd420d84720c7c190832315ca2bac1068ace9bb307549bc420d846e160c021832d03e608241068dd8a95704043298456a9530a1c648c58300863242a53c5ed0c1152962ab85650d091e063c08810a94711dc1c1548fa91e3352a4fd49f116d52868ec8210a92f0c7c1909496a91f523c2c1857d1c95527e407921aa93b15842ac85dea9370e1c0495499868e488430254978cb60a7c13f548fa92a333c673948f0472010c111829504061f3c445943506420c746888cff02aa3414a4b8d1d0c964b54339549786420c7436588bca92b0c7c190829d276d524e12f85dca9231aec339548f99ce010c11c822728334704a0c87d0a91b))) (q (q (ReplayFast.packedGroup 6 0xe1c98084b31db5309e2518c26a0874ae42ac881298b3410c72487310a321cfca6f94e31db61b3c62c849d1dff125c6244c599dfe410c72494df29c63b6c39f87310d9e539474687390a3214748e283ff1dd63ab477c87190a461c0c62c51c58a3214748e254e5a99a39bc28e851f1d5a103c60f849d182d538e28c851d078a12caa6fd4df198234540e681bb1d5a03c407087430e6214644f284310c86279aa70c51d0a36118495c80230ac24a0aa6fccc11a2a07340dd851f1d5a03c4a6bc0e113a9410e8219499807a3452821ceff0afe0d1c406888b2932192ca6b90430ce60a6c6d354dd82ce37fc77c87dd1a29410e77f94990c9615fc1a388071086535c07c904308a9535e28c851d29ae1ac495e8edb29b7128c95354d79ab63bfca4c864b0afe0d1c406888b0cda19cc14394d725d23baaa6cc17b0129535e3818ef8a9333bfc2bf8347101a222c40387e90a3a146c763833b24ee388ca4c864d0afe0a4c07b8673059a09c2821c6b1093a410aa6ac0652505534ea6680f0a9a308bc6d354cd8a3a147ca665301a6020e2c73754cf8552388aa66c06507760dfaa65c0e1081e2762a64c6fb0a0e05ec05954c7803a1182a4ccf2d1ab5522628c851b147a31142738c4aa893196c141528f87fe4a3aa0cc0e112ed4ca638b8506a64f1bec2835307881e3ab2980c51d0a3e0e1c1d2837f00ca3302947c51b0a3e0fdc1fa801b0aae204a062c0c1018a1dba91ac51d0a363c82901c51d0a36147c1be837f0abe00841fe504f80865062821d2bd1db53ede32d868c977b06ec0e1819c848b031c12249d7877e332242bc857101126fe28c851f0a3a275c4df8bd708662ef27d8c7950f153e963aa843d251a3e36980863a9ecb4c1c3ff44998a3214747b28499093e30da7b2cedb19720eb47504f3f8d62146428e84a318ad3ce608584669e5b147428d8f2c9e6f1ac495e4f2f8cb24ae2796c10b08c13c8e6818ce51e430cec93b4f1f8536080a6daccf125c23372664c06506fd32d651e89f589ca28d2384c7510dbe1c224f6c57b293124e60379328916f1d8c36b48b38d7e08ac2e3488983664c9a441c7652609212e4fa89ec8f4f15cc6da477f9096127422a46d980b6084209ec09d291101763e2809b03ea47dc955823b0666210c3b7845708aa04f4061820f06ca49643f9805c8d2722243f982e88bd317a414882931e3517a6790829b1e71154e04e85eb2891082e02385531e9a3c7c07c86d9005e007410586450ca63da43bf8f8d07fe3edc7d881830d2617a43c8828723ee0a0c17187a68eff02742a98047005e3c7c7a6820b0a8a152c7cc8fb7052a1dfa3fcc59f07011e9ea0e8f648417011c2a9820b1ec91dfea2492f28417011c2a9820b1f1a33246658f4d1e3e00bc7db82950afa17d404e81f101f20ccc97985e925121f240bf817d10861dbc3e287a708aa04f406183650efe1ef23d3c5f523ee1dbc3e2820f1151082e02385531e9a07c478f86d9005e006419983ff1f6e3ec42be86930f221e648fb87d123823d942f6809b04761f1411f820b0b1a410a349c183283e3d922f4d21325e5179e42187a68aa73c7c32580f90db2011c00e8333110615842c685e71e9615e434985e908aa211c4248843104a22c44668f4707fe3d0479f85eb1e0e154c20781f31e7a16ac79a45e98c960d2c023802f003211a42f488b1116e47f43d5921903063d1c1ff87f88bd315e41a580470bd11fe67a08f3f1e0e1034207837f1e791a4e2bc828705263ce414182e31e6e07d494745e988d219cc358849d1271179e2c6864b01f20d2c023802f066607c414d8581116652f497987c90fa21f3c42187c50f56222c22a84570bce17ac2f49219119a19d4339851511221bfc24e86930ff232d444348b38b020a6c0f8834b008e22ca441cf1f0db20d2c02388831e9607c414d85811167413c32580f91116212433984550d62127423484b71f51220e78f864b01f21b641a580470af2220c459829b297a4bcc3e487cf0f9a210c445889d08aa2334339849d1f4e3e941ff8f91245e3e22459c0471e82011c4418f490af23c7c36c834b003218d445983ff1e8e1c0c7918f2b913e150a791c64b01f2222c424866d08aa1ac435c8469127312dc7a248b38af23cfc7958f0723fa226491748838af23c7c32580f90db20d2c023802f00320ccc4598f231e5a3d1c1ff8f411e7e02747958f071056209c8fe88250f36212444c80af08aa1814234843b070624e479e801706ca220a796c8c7113e222c325829911993cae206840f07023cf2791cf1f008e1b6445985ed1e6d22ce2bc864b01f20d2c1af8047053652f445992f30e061f243e788431116115433986b1093a17647d282df0c5e0ffca4285eb1f113c7e36c834b06be011c024801906663c6c79981f10b02192c7958f2f1e3e0ffc7938f311e4a17ac7968fb51e0e103420783811e453ed68fe889924053cb62f5858d0b3e220c7918825081e3c1a78fc049008e3cac7978f330c963c6c36c834b06be0ccc7968f311e3e3ed2459c5810bbe1ac433688b3113a48042a14fb58e0616040f89233118e163444f888b0cda1ac42ef4f2b808e01247958f308fdb212c3f64f2b808e0124799804700923c6c325858103e20ccc7938fb50b02151ca1e88a30fa61f8614b92f28db30d7c023804906a21b647998f310fc2) (ReplayFast.packedGroup 6 0x31bc24885190a1e147c1b3836b08de01542018e7d17de149c3c2815893af147428f89d68e0300f42ba8347101a21b444588110f36201c421851b0a3e115c00880f30e0231ae2018bec989b05ec3c1c433015917ce20485eb1e06152c204895708ce004c01e82610aea0d1c4038843097e115c07991fd013a0f7c2fa88090eea2034436888b10221e6c2a385f30f061aec64b8575074e08cc2e34783813a1c062488073008a1aec33686730e020a1c094817b015a13bc3bec433017e07848e980e88be7152c204895708ce004c01e82610aea0d1c4038843097e115c07f8451027603cc8fe809d07be2034436888b10221e6c248850f0be601143be866d0ce61c04143812902f602b42778433017e0784298887518d61e0a3bec5190a3a1ac425c83bf1b06103c6c745f38812255c0098261097e17d428d85f3192e0e9c5e545f38812255c23380130a9600f41308575068e201c42188090eea151c1c385f325ca0b4c2e345f38922098435b86b30a9631ac2f940139e5a09847188e551c7a15cc3258dff189a12fc198813d104e1df442487c10026115a6ffc51d0a3e164c2c88dc125c238b22f9c5ef0a1e17cc4438853097e114422b813b08ea0d6c1e74c4d8bd6393a233c95708120984398873f0d9e119c7188e551c821ae426284bf1e5a38f2262c51b1885126626284c324a9119e39f84090e621b3c4ab82610aea00f41a3880710221dc43e98c4d08ce1ae46ff8e1b197208b4028849924ea03847504e1b808a366c1138865050e0a448fd8e1a9bff098428e851f1ba64b841e58cdf1ba63a1c7248cb92986103c7504cdf8a3a147c6e992e11ccd31361308ee71d2e1cfc39886cf08ce37fc626856119be0d6c1e58f3e9c930114711c0630121337e28e851f19be39da6ffcee70a32147428d8da79da212fc61f84951869119e2338e971e5a146c7688d15897e310a626c51d0a363ce2233c03d0aea146428d8347101a222c2338c4318921394273866d0cee313451d86450c9a192c14382ff1c2a2ef6084828288cf15d428e851b067649dc08584670c8a19b433987031b5a0a447134957880e09843a187311de23a9c321863517f925066eb92e11cd510261308d151b4e10244ab8e45080600f413085751e5e3b0c04e83310a3a146c28f8bf717f22fa44a083470892112c1eb88070ede1f1402683631779255e2048739080637fc2ba8fab1e5e255c7664dff9e5e1ce47d58e3c88133a2428c851b08122fe45fd84e509ce30041878a269b4f101c9774d5b897e073428c81bb0a36147c60c8c3f1ab6148c20784331cce534c4f14d5b8a36147461a82610a3e3a842358e5f25c253346e58caf045a2aca68acf2f1aaa350c6a68d610ae217ac09e882b0fa6349c01d8cc18462470263cc577040931663ba85c092af00f41a388071022202c8fe879b113a255a5dec58d250639aa5a1c65b02120a841414957813a17ac1f1809d240d1ca6a0f939d11691496235840f0a4914ae29585190a3a194677f8c3a8a57146428e94da8a4b147428f8c1684c331641308e490b123cbc76383330a563bac2928d5b00920a8c8f5812f070e03cc0848e231a2a07dc3948cc10062194476d83b71d5a39bc070805329a202143c3876f013637fa328c52b1dd61ca46608d15039a14640dd8651092e3ab407880e113c9194628c851d0ca11ca61308e4918b23cbc76385190a3a5014a6687291db517c623585f08a4b31641308e491e5e3b1c28c851d0a4a3b6c0a98cc1299a1ca6737846b0ca33ab42f8c523186d14ae1308e4918b23cbc76385190a3a146c28f87170a0e140c0cd83ff1ab63ab474685251db6054c66094cd1cde11ac2078c168a4b09847248c59280a054466042618a4a526413045258af63be2208ca7d058a2982130d1c518b23cbc763834510221f4c13080f301f204046ad8e23054204bc0228d151982369ca6882011bfd098695391c526020d1440394e7168639bc62c851d0922210c7978ec70666146c28f85f11832255c61a8457018a0d8c328876f04c22ef462c8f2f1d8e146c28e8c3508da04e428f8c1903ba31e428787a51d5a1044292872884c3146c28e8c350272147c60c81dd18f2143c5de87a5110214ac96f843308622e344f1826118812ef604c8d148be34a9c8e29301068a201ca738b431cde17c4a6e930129ce146428e84b5260e0774421877118b23cbc763833318f2143c6ff81f5018a533c22a85490c8a194c1b68e23177a194402c9210977b316428e84e309ca139c61e8a330d020bfc14181091779533e199844929c917c695391c526020d1440394e7168639bc62c8f2f1d8e0ccc28f894f1d5a17c43b78dff013634522f8cc591e5e3b1c28f851d182e11b42248139129e07741998c790a1e01541b287c529ba1e940d888670be217ac77c45f18dc631e428784c90a4a37fc2f888869bb7016c2cc836a9687316428e91c52602072439f851f25c20efc6ed82b719823ab4114815100a249d46ad8433238e533c5a154e798b2146428e8f2f1d8e0ccc28d851f187e30dc60d895b08961124a728e6f25c20efc6ed8cc104522ad2a72c51b0a3e0d8c1b0876f0f8a025c1ec85e507fa3a32953c73f0e62539428c851d1db64a9c36b8c48a9cb3b6c398851d0e7e125c25194df8dae30ea980c5190a3a12cc5e48bcd092e3b6a8e2c5190a3a)) (q (ReplayFast.packedGroup 6 0x2274059809707fa1794a1e8df488e71e643e88c79050e04ba237d4172381113ea718c8e88270d1c201d39d0165030628c851b0931015662c88088027004c02a8413018217ac04e840304c215c42398cc1002601540608403082609842b887430e62363c321922f08de113c44c88a123fa203c78383d7081e35f4260d4cd1b0511ce28c851b0fa21f343cc8472897f011495f812e8183100c2098d8708123cb47408e970c9607c41998261018215c411891c11bde4fec3e444999022202c3cd8473913a02cc304847182f64c9a237c09d0ae248bc9b49238889f15c428c8ca9195e18d49178899114247f43cc8f071e2e10cc62344038076361c01d8031007a104c1308d7d0806323a209c413007636b2209c44f198e098420988110fa636b4236c5772479104e2278cc71d26104c1308dad046615dc78c8419013a0cc40f885770ede03cc0978049290e393a227c44f1d25119e2bb91c0889f0114209945904c2011404e808b0122035c75a80af0f3620442278e4f08af15d41eb444f9e5a3b34a6683c51ce6149477044198a3a147c0298051082b39cc9708dde88270a8c1438f2d1d9a098478185730c961aec6d68adf18f110260cd85190a364ca2201d4cd1b06363c004c39300110f5e1a2836b874e0e341d1839f1cbe32bc4eb8ea084230e1c25940ff8b2616446b592e11b0503f6a6c80b2815b4e741a240559a8602b402a40c58a32146c38b8502815b09843a187310a3e35242078d610c86016631a8c1c80ab350c1308d3f00aa016469d8d610a3e14749708d2b299a3224028822d006253846a681f3013a0cc40c085710bd602b444791891a9102b63b7844f0f8901666a18d3f04c215d401e8059068a35842f580c50df602b2062c80b113a15d42f586010c6a3522056c0131a86098401e8575068e201c8fe809d07c220443cd833d0e861cc428c851b0c86352420286350a12313460840598a3a147c1c383a706fe019464440559a7e015469d94cd191209843a181cd0e6206ec28d8d4901e2358432180e10c6a27c202ac26100b2354c04e8575007a0e8c02a40599a7e02744eb8c89006202b469d83a70aea01561a2880723fa03141f1401384c214740dd81c30a3e10240098d551a8606746b2857300aa34ec01e834710121dd407e818100b234fc97089d71a5632241d3822d0d7618a202ccd651aaa34ec2b9803d068e201c8fe809d0376070c0ce849100b20f7c2078d4880b306042b9803d068e203444588070ee20cc4633851d0a1e146c25f84c31a9a0cec93b8d3503ee193407f86b30d6e1f142f783d7110e214c108847108e60e3402c836a8423146428e851f1846139c51641818a3a147c2c985911a564b8469f40ff8c9a19b43818d6081fb35946aa82610e62146439f80fc80ab359413087310a321cfc02a80fd9aa61b3c35c84c51892139c51d405580aa353425f80ac818b17ac6b040ad839a06ec28d8d49015a03f469f94cd191203c41d680c481fb146c28f8393081e2efa056cd49039a06ec28d851f076e0f1469f8c8901e2532a02ac335013a0cc428e851b24ee34d495c846103ee15842ac80f300464f649418c891a7e3524018840f00a61dcc40a94c2802710240e681bb0a3e255c0098f2d00aa02b407e813d076e0f1407880ff1d36398c659840f29ad04f628c851d096503fe204895700aa1ce42038faa81fb3cb4398873f0a361b3c07e8d150a3231242918e9a81fb146c68a8ebe815b255c204801300aa3cb479b80ac818b03844e040ad8a32147428d80ad1b4e3b9a056c2610d72356c75f40559d2e1ce439887191d26101c3818c008027255c204826108ce3cb4009832d0aea00f402a80ad1d023a5c3258347100e03043e281f11b0d030628e851f0b2616446e392e11cb502b601e82610aea0cb4796851d0a1e147c04e80ff18e23b4407e83a7118a0304403881110121dc48ec91fd0f361dd41f183e1015a130c09e80c51cc64b846e7859300a2476c10885c70b8a1a5430981370d6e1262062c59100a6104c062836c827b08cc6ca40ff807a04f4410834681fb09842ba8f2d1966275c1a38e63100e47f41f0840f1d35015679680551d0217ac76640c58b8e1acc35b942f1781030601e8575068e20443cd841480ab152c2a389570812119c009803d04c215d428e850f0a3e0d1c403881110861e6c2f98c6f1d2e015465483a70182115c00880fd01fe031430a84191b8e4b8420180ad0302105606c80ae83034ebc20a40ad807a060406f80ac880707340dd80e1080603c41e789b888330e9c40391d9045a51948ed40c58a36147c63540c1874e31bc01e8575068e20243ba880723b21dc42a3851d0a1e147c37184c10182530c72d92e11b8e014411691db0422171c93a85c50d2a184c09b86b701b2037c92a40c1874e31bc248850f018214642018bfa8183185426086e3007a15d41a3880d111620443cd880710861dc42a584e50cda1acc35b8885110e21d441980c10832031423787848183068406087830a61031641981b10a4e105202ac4090be63a5c637895708ce004c01e82610aea0d1c406888b100e210c3b8854d0a96151c196850f0e021b8c26089d71cb60e3402a86150f0a112c236846f018a100c64b84e50cda1adc44381b10a4e39f264bc51917f51e162a5854724851e0e01e84e70f0501564eb8e5b00e6) (q (ReplayFast.packedGroup 6 0x804a4088970fa6336401a91c093cf501465785af198e150431a8caf039a14640dd851f183a311c21980f113cd319e5528ab508622ada4a7ccb5146d1eb63368231046a35f4a028c8e8cdb16bc6358c9318e21eb428482a30cd91eb6635894f04020e342ba80ff008203e41a2881110121eb43e9877510e6171c6338c6e8cdb0cf4009850919b20114204840b0cda2c22649c2010aea16bc01b81510026511c66c4c7184020e342ba85af1906323c009803926ea21ca637c2d7024931ae118894f04020e342ba85af19b2004c01c80f9068a20443d68c6705a60492633c5190a3605ec9948cd9030636824a7cf2f1a0616bc009803904020e342ba834510221f4c4a782311b29253e01c8d9510e70a5410147c7983a311c21989e68f0b20243ba948087b716bc638820107b637041c68c6b0aea0d1440487750f0a374c95e86b1282208c46b54773a7ee2b921edc7731b9e31bc3c28dd3040221cca028c931b9600cc3e38dc707b615c46ef47c79b96324c08c81cd0376070c9478dd7033a3374078818328310f6e029832f01fe147428d851f081e253c60b8c192986112440e8815002e0f6c3e348738ee6373c6f185730c96372c100832f01fe36dc0fa8ddf0bda3eca3b9c7851ba616bc79787728f0b16bc3c28c671b8231c443981531925319e2d78c6718e3004c66e4c6798d615d43c28201072e14741a2880d1116319c6e7846b1791319e28e851b18cd31be28e851b01f203dc6e78f211b7531ae0218d6a98cf0cec93b8f2f1b7636f46f147859bbe16bc6338dc7040214743c28f2f1b9e15042358dcb0c6a30e23c2c20109221cc439f851f0b5e1b3c3c28c1f081e372a633c20109220d6c2d78c67251e0f2a633c5af19ba004c08c8dd70a3206ec0e18cdd033a060c6e58c598a4628da439c04704020e5c24887310e7e16bc9a686cf0f0a2f4240dc1f110e64a1c45447859bc61ae46e9470185fa09fa20ac81b0fa1084628c851d042108062d7841504021e12236c03508d908061008e5f0e0208046c185770b5e004c7398deb0bda50f445187d3052a31e2100c51d0a3e4b846b585af18b2142428f851d25c253346e086e3070e15d4020834510221f4c3808db70462080262cc5af02321052626c5bf0ce52f061c391ea959b0e1c048418188562aaa07fc5af0b26164420a8181052a03fa51dc3c513e3011c71149578466080a462cacd0405214e58c8497162915063a187310c8506062c885930b5e060420ac0130e0106060c085910b26055466f41818b2616440c0878302a216bc20a8508830310540c088530a82146428e85af118a37fc4ab87d1101e08441a2495790a6150407f88d18462080a462c3c50e621cfca0286d125b5214e01f80fe8f0b05443c1c51d0a3e328c9708c92882b164407f82310a3214743c192bd09661ac420a8785008600d46ff83b72622328a3c2c3870b22150410187d10f96203c3ba85c90c6a1e146ff83b71cbd1e162a083448f0716bc3b9c7310a32147439f86d109691c0628e851f1b6903fe28e851f01fd1b8e28e851f19911ade3c7881c8cdb0a1c097828902123392284c01319a5126644785c0889f0e5c1c68e4088334af468443d78ee2492a060c1f50ae24fea009c0130832349a009c4990832004c13087430e6214640608da107ae366c3218d8f0c6a148c62343d784c235c40608da107ae35f42f685711b1e50f445087992516113a1ebc5ed013615c4196803d0a1236cc7968d95253a1f74403881110160b8c421879b113a2d0c05986091aee13a4a5540c19ae24a3c6be803d0ae20f5c2f6809b007a0302293c3a328a24faa284c32d2916488494e4499883236b2239c64b0ce510660098261093214246b0841508323cb476644158a3a147c2c9859108291066293803b08e6331c20c823308da1f443c6808501c23ad2239c51b0a3e07c42bb86b70cda17941fe80270036149c01d851908e647043e887cb0f321dd4a2685c51d6a10d421e8c1a88e700ec1138ddf25a2035c239944c8d6f00ec2bb87910f9247042368227198e377c96886b381ae5132336c33323ee1f1495586530c960b8c7138b431e05149e1c392031ce60e4c75a452580a22342284c509093217b401d82610aee149c6a445098932004c29285088bdf20443cd944c8a13146c28f83f50aae0fdc013801b04c217b401d85770a32146c2f787d10f9a1e6444e941f287a18240bd86fb0a1219b22f7c5ed007615dc97982870d6e1acc2f783d68d6f22843cc941f02f604a2359d43d25ea38da292c499007609842bb8525283e1e643e88cc08a4b004c24c82610a4a17b401d82610aee19b4293c527287919b601d85771d4e19b4293c527114519b62f685190a36182430ac4e90be713ac61f45ef807615dc40885278fa63302292c5ed013600ec2bb81f109c63cb420483ff0a4a0f5c4038811101647dc3cd87d3113a507411d944d238250f4302815d03a618cc9a981868a4b38f471b8e551bfe0ccc3258fb28933004c24c8d308987150c91f92f28933380c13084c30a4a37ec24c87430e62190c6fa86350a4e150c45187d325e6153614380948a4f146428d84e909d63172292c2610aee14941ff8de91bea0e7c11893f48a4b146428d8504893300ec2bb851b0a3e1262262c5771981130e01d85770a36147c0bd8499846247043e887cd0f32) (ReplayFast.packedGroup 6 0xae20f6c1ed270106960918e7d09d621e443b87b124ce05640d287ac8a431484701508f9a8635341cd818c9ab71cbc39e86d09a87350c847909721b10a4e6ad90c5204a0a4c84846b780a6505435b8084831b06348c453eb85ea4f6e14282a4a7933c3c80583a71fe94ed60328422a12f0a4c14d9096a75f0e2485253ad836613729d5cda721814e762548dd2a6eb050c2325357a2260e3488453539b0e456a6d3cda7213d4cee26f84d902e24aca99cc7550a61423e6a1902c9a9b353484753378b22372261cc49718714cb60218346a54f4a9c7cb5329885a2e0a993c111039d4c4e37e8884a62300d4236839b00a649127fdc04300763fea983c149056d4c0625586d6a5cf010c10152e5a9421f2296fc02301194b6e2178b12a5a312849ed52b1a8561f328f9c899114647dc3e991f323814a9e8ac838f22e51b662cc86d8a53b06d42465287a212444c1c78f60a1e30444878486190c21ff2941c03b0bd2513293bc03b000617a6a0d91c0831b17a4799828f1ed1062e0c5819f031936ee14d8c908f6b1d3c3da4c61a3b601bc3158dba98b7318424b8c5aa487138c205523d93162614917c4311311484e035821e94cb2a0c1628a64a11f42cc8108293211d4846030848ea40f13e438c5203a406481c1d5839d1e75481e84f83a51e81480e7a290bd0742428a0bbc17705e5476e037821ca3a72e142158ba2a38b014493a51898bd23d328becb8508662e8a23acf4108ea427a8bbc06d08fa0e0a878c2ed0505411600d80210121410e862828d212141061c590aa88eb0e3c85540b586ba11d2058d2b10109000e05a8003016140061e080650ff13ece03283808f031e041a24fab824a00440594fa581ee148a660c43b1981149e2ba85269eff15f4a4248d58af6235279fc57329210836a47820c9e7315f49174f3780764b9a632c29118c93c6601890009e1b15c4a1e4eff8546025277cc57528a93bae0ef933691a72f84469418989ce06224abc57712ad3b6e01d91c09d8f00f41a34eb58ae25202756c571245d370e18d8dc297cf139c5f34e9789464f22749c1e12675396e2c18e5a9d1b08b48ed4e8983ce4c4a740c1d5265939f60eb93569ce70cb494e48a983ea22a2737c0cf2499396e02183449c6316442c990f09c370e4c1cf909c9c072a642198a9c9bff026c2f6823a9beb15fc1d283449bdf132c1fd4deb87d203442114de3808a16241dd91ea9bbf01941df92ae91a315d402188d09ba71ab49da4dcf8b3616743a34bbf8b0e50c24edc4f7269d27664ec8bdb138210cc5df49bb93b626ea6e5c16d09b9371e0f3853893b3276421c842f185127664f7842b13b130be61783ad07263de2617d177072a3e7a4f9c06d06fd27764ee83a1072a45224eecf7b07123dba4edc9dd13b610bc21d8c2e93b727744ed842d13e536f62fb83fc93bb10e421b842b13b936ee2d183809b6f01a40e749c99392273c2178bee939310e421589c89a7f34fc21c843713a134fe4e7843b182134c65c1842f16d5032e0f280cb039d34566db8d151a7e0e6c6984d159b6e34547b683931ee136de6dd8d3f1b6e34c26ddcd151ed536de69f83ad228d1f8e2f687e29b6b43041ca90b09a6334c48ab4d3f874234fa6d3c38d073e42aa6c3cd87071a0e248d24d87a2fa0e7c8ba4d619ec23c3c7cb92891e81356e6ad828f053645026adcf0d20bd35366a68291051e41426a6d041053644ca6a1cd4322860a6c8224d4385220a3c8354d3f874e0e3c8b84d31875a0e548a54d159a2a3e541c68f769a2b0e7c1c48f7e99cb088c11c420d841a339a66fc65f0505337628f80cf039d334e43588469983184405f88010ffe1e8441988a5267203a265ac6230ad9324e27983e5275614f40d981b709be31c639b87da98df02fc21a8611082d31660f6876d0a75309639787370e312f8e28d93ac97b3079493e4a398c223e920c4c15f03111eb60eb81868313075c0c4466d881e2fc2291c64d04e1113e28e851b298e410a0ddc2010376070c2d7866d089e148c684801302321eb40ce85af00263b5c0c187430e62146428f8a3714563a84321843114711eb63a187310a3e16bc9478e871dc2190c02cc0591d41148e2278f2f04021d0c398851f0b5e148c3d68ec3251e3a0476686431d36016620780588f5b16bc100866d08d61cc428e873f0a8230e455885bb29bd148e10085af17b211ac27185190a3a06ec0e187ad1466067408c8013186e148c67e47ad88d6146428e87ad09ce30da5ecc4e31e5e14640dd81c30b5e340c00981830232067462c8e9a978b18d4207846b18491eb628e851b08d630d23c2c46b2815113e100835b0cda1eb42d78c6f0a123cb41e5873f0b5e1cc436b8575089e2f146cd8ee1008608c4750878506852f163a187310a32147428f85af0c861afc5ec8be3178a11ac74d44959562125455a4c6f8f5a19b4100844f0aea01041a288090eea31bc07f85c105be1712637cc6f0cda3a8431a8ee098df19b4100844f06b616bc1e585190a3a279e5e4849717991eb63d68f2f1c791eb6100866d1c8211ac227851d179208041ad85af079519b633689e70f5a393a635c03f2426080a3d6c66d13ce38dc33689e70b5e1eb40098cea8f5b19b44f38d7d0aee08043d69481112e1f4c439c03f10e5279e4f381510b5e004c68d85af0026279c3d68cfd0ae2))))) (q (q (q (ReplayFast.packedGroup 6 0x168410f55b99076202aadbc6570caa1d1aadac5d70c8556ce34f869d0ad918e630884350c7156c60ef80bf0eae184421a92faab5f1a84ad6c36f246256ae0e28426ab53175c45b55a79e2e483c7835303a6064972298c7550a6156963ad8718ab470dbc9e3453183c210f429855a1890201b41c1559f8d421232acec765095e14daacdc613017a4dbaaccc58723d5565e2af856508ca008c1c054cf86fa533cacac5a70e8d564e6e785d8ab23101c1fe855723d6102aa08d4111571563e0fc824eab1b007c012808eab1710ec21a8afeab1313fc6e3558783be0c9aac2d41b283d4d9691f922a9983077c3ab8cc1064d1f9e30c93650fce091aab7d56f20b5560e32c845ea933158ca4c5581811e017c0328426aaff10d44e1557d870601a43ed557b80920d4aabcc7370e56190a8e9c753086e474aabbc5d10b961b9a122c24526ca1f9e41987e6837706ec13055758eca182aab9c59f07821772ab8c1f1044a0144694cd2903f951b62cd946caadf41241c6904caadb1d543a78baaaa9f16f431b55438b06550aa81c1d92a05506635394188d37186434d4df5806e37d24abc03512ad54862be8edaa8b31d94a2c53078d5a4c1a8edc5ab23b53ed62be8fb48eff03e43bf544f8546513a9b7c43b26dd484603292109683553c5a0952116f92d0616182db168154861658b2aa673548499c4c618b4a318287ed0fd046208ac83d50fda19e088c87e556ba1d6088c8515547aa8e0b7c16c8b7c8bdf17bc1a25569a1ee088c86054db803a008c0484651a9b61942ab3c59b0b0e1772ab2c5f707e95576aae9147072e455aaaec3a3071645c28ded55d237a10ac5f85563803e0094048556187160e8c1ce9170aabf42f487a9007223e465c2bb8227250518b62cd862c987330e4623555da37a3042aadc5a308363ecaaacc0632a810f5e1eb8806a8a7160ca295557985e463c8b5839b1f1d55560f5927caaa7169410d4b3385922cca59ac2c916692a5653b82dd1529554655c84a315695536aa68a9ea48b15dc1cd80532489297653c82c514b9553e5508a79058e29727a5d5512a9e3d2aaa8d54f04463d6aaa7c22f04524202aa6ca9d08622a6257dd28b15f637faaa5ca8b152210c454940cd819a03c20f1c1e32a952a0e56582dd1505552e0eb89f8aa3310b421b8aa89bbb54645db40a181423772aa4c2292105551e55082dd14f15516667933f1cb53d66aa28f591e9208ac79a4f598462088c7ac5545846a08a4117907eaa8715ec2ba90d6a2cb15dc2be858322c955062d2821caa7f164ca9ec2271b9154ee01b9248aa4f0894a9355398c9619d2a9bcbcf177610c45e655358aee1492a99c42d155154c64a4843712952d8616c8b60aa5f54c4a978f40aa6308a41179076a70b54a49c2552f84463d4aa96ca9f085a2a62a95c4a3177154a6a94822d046641daa94d0c1044a43daa93c051248940a60a89028a48b00d49228202aa4b106c93054f183f653c2a7fc0412491199633294fea853026ca1455238afa080a9b5c5ed01364dac0574c3b8af649ea5e8cc3b17a146560ed9194aa431d547c6551f96f62de421b8b609ecb1d5c7b29316a9bb139c5fc532982ba37628cac1dd2329474e99c85b91f192f46a6e8bd08f5b057c27387ac96c7474c5b58b6316d9474e8e98437265154762bb9282aa37160c9fa551988622eb2a8bc10902552d8e2188b62a68f1d549a3551583c6496e3ac853124b64c3aa89c3e5084554460da81c501e153a636f815f09d2131a3fbce7d0fee4d4260ad4e91829543e4cb842b1325543627e840aaa1710cc5b15509a42e4f3aa83c05b042554161cf857527e9540e0ed81d112e554068cd86bb232d28562728a14a9e353c401654ff822a1192a7ec4f50e3153ee23a829729f3456c8ba838f1f3153de4e489b8a7b70be49ed529da53a182a74bc43d16f5277e21589de9a6334c44d84c499d2e31242528bcca9eb3d141ca90aea9a7534c7c851898e6e1cf48c454f3871a51f2133c26727513f16814803b1f8953c63a28743021a4c9aa77c10b0255316e62d84a3093a3152a76c5a3070953ae0678422a9d310c45f954e7806a3192a72c0cb0251491e01a9246a9c300d492281fca9bf537ca7083ad07263deaa70cfa7072a45e2a6fcf9122da0e6c8cb54dd893a2f2261dc49b094a30eaa6cc9dd1f22454c1c7916ca9af3e448a983a7232d534e0a89056a99f168c1be53cd8aaa533a50eca1d09ce2e8262bd3cd18ad505ea179416a32b074450b4f81a302462c7c09194a9a32dec5bc843116e5533e2ab862ca99717dc1fc45218a42260a4c2c98908562612a63c0690701312674b8c48a987009c095483188560d744188530a943166c2ee483190621a6aa4cc02507014d4e149818d072a35326c3cd8726a552462b085650c59521e1688b1ca90b06d4245548182ba370aa32c2b50566051410e5459895e4f724e2c1f903f60aca461c9c50dc2230c38354558b36176a9d4d3e502ba4ea2a28c59b0bb1511e01a924508d932d63138cb4a87b13fc98254318916121c0a38380a85f0cec19b8486a8570cf4202541984ee0ad20b3c6e502ce131aa0bd1cf091950463358abaa6eb12349ba8486a7f7465c8a9838d22d94fde5da84a51825462627081bd091d1eee36f815f0e0e1eec0c350978cd629426c3cd8722ce0e4c8a64e038292) (ReplayFast.packedGroup 6 0xa1c1488d33022a0a0c17187dd1a5d36c66b18dab1cb6201c40887d30ee236c496794bf1abd36c628b8515009a01941b48e709ac7035c2b78c4c99a70d1497c84518a2614543258450989b145c28884410fc356e419f410b8ade15542898515070e042c3f083a1073e0e741c48cbf1db239b4a0084771d8a192c2288849101a0d1c01e8d128fc30e1c0858e47072638ac1d68c9d075238fc2aa940108ee38ec2b78ce91af600ec32585130a2a114442688430fa622c43f08ddf1a711f8614d8c4d10c9042e0858e4d1af60e1c2b787e11c560e441ca8e3f193a334c3e887cd0f322274674803b18fa10ec68fd22b1bcd334e7268d7b18da15642878ce9297e4bcc69c8287052201149578e0b29b604cc03090f129c9332e28985150c9621146698450908b144c2888cca8fc3042c6bd88451c761f8469c94c108a51f8608588451c7639346bd8387272e327467480350c96144c28a80e10fc21f243e888430f32116400880ae908b042c1c388451c7e0eac64e80651a3e34f69578d389a3f042c6bd94bf021635ec01f829b070e211471f87d10f9a1e6444e8ce91a3e129445c4d1f821639342b7854b0c0a10ec63ed44d1bcd21162ac85551a3d042e1c3856f07420e741c4884518fa32dc7328d992002010c2228ebd068e1554ad0806518ea15742ad85130a1e1444403881123fa1f4c6288e85083a52fc6a88045021600b405283e907e6073c60681eb011931f62ac855518fa32346508043088a32c468fc4770706008c95944458a2614542224c7d8a26145463e8d810086347c73084458c96111445a4d1f9922333e143829b281234f2665c70309d931f62aa940108ee31f46c980430aaa500423b8065116a20443e994bf255e352a63ec56f0a2614543258451109220341a38e730086335a422c56f0aaa144c28a8e711b56331476f9401008611dc765864b068e111697c845082c3111477e8161046236c2222c8451ca631f49fc8cca82c311140b08d630a2e144478086350ae210fc42087d310e636c263ec16102a2358a628c5170a2617ac1ee4bd5877602425e0c5170a2a50fa422c1611ac6010422281551dca211477e8575068a20443e98bc91b61211642284450a2e14541de83c91cea332c02983690ee2201c72d8db0908b05846b18041088a2f0477288450ade0d1440887d31b620a546674bc9846221ca5e0c44502c2358c28b8511100a202441c844102a6035c0498cca908b05846b184450082144c28888451de60d04406886d09de060c68f4bb188ee2f22422c1611ac611144228ecf18fa145c28985150a222f0440388090ee220e421f862f1e0218d477e8bb118a239d423b8bd709e62f52628c5170a2a0d9c2c685dc9763144c28785150a222ecc5da8bb1099a14cc255959287bf02741ef4bc182c2358c222804106863c02422c04106824be4229444582c2358c1c384451ca601041d0839f073a0e246658efd1dca39d42cf940108ee3b3c2298849101a0d1c2c18db0888b0e1c0b08d631782332c1d6839507563bf473a8ee50b0e167c8f580190706347c23b80e11d9e114c2c385170a22211441c9201088930ce22280d726b52f060b08d63070e011c78093f923d63bf42aa8393075218d473a8ee500ca500423b8ecf102a212422948158a2e144441e844501ae023a229c5130a2a03e422941619e02575c7298c331dfa161c0b08e950092145c28985150bd60f74411881517824fe4aee91ea9783575c7298c331dfa161c0248bc09867058474a85170a263c042f583dd185747f444c8eac82c3575c729804902c20ffc78083592af651142b795df1dfa226c31a922b1c090586aeb8e530092145c28985111e020584abd8813070e161c77e8635087e20dc3b88c3318562fe2619c515078a0edc66594151ce930ae2888c2b17f5058628b851102c20f9460d8f012bae394c0248c2b25e23bf431a88bb0a2e31449a7871d170a1d9416e8c3298a353bc095810709ba1cac39b8643183930ae29b8dc70a721caca7793ac82c3575c72980490a2614549f881610a6e371c29c872d29de06d42458c3482c34fc4aeb8e531e02012428b85130a2a4bc477e863502c2308461584a926fa530cac841619e02575c72992f11dfa18d49f885130a2a0fa40b095e118a1058678095d71ca64bc477e86351a3e012419a8c7d0a1e12a48f581610aba332cae3841d06f600b404680ef23f1571e2898e752b8e0e4c5ee53f18a26144461f49c18ed214da0b0c5130a2205840708bdb17ba4fc44e04bad976e2eb45da95e18ed248eaaefc3872bae394c28b85150a22205441c843f0c6a3bf45df95dd8772332c73a95db80a60da2aecc5170a225762aebcdb12bae332c0b085170a22396c40488390882038468f55d7abae01146d885170a22396c40388090ee220e422080d70116145c28a804d00ca0da473a55d99cb656e422055d7873a0e247728ddf1ce905861d683a107563bf472992f11dc9027e8fb809f047a05843b755d58ca609c2ae9c5eb07c5574601880848fcf031c3f354f7a9ee2ed42198bacab9f19e433f8cb4ab9b0c843518746ab8b01bcae255cb8ba2172c2b655c98d421b42ae3c7690c3e14f40db8426ab8b16ac1c055c38d521232ae0c55f0aae177aadfc65f04fd22e62c088b8ab7b198432e8746a7e71a943a38661091d047608e93f2ab77)) (q (ReplayFast.packedGroup 6 0x2054a00855b09e23af43328e18902b32c43328c988cd70df47d98cb708ee32c2261ccef194239a47308703199e130a2a6c54d196e215c658454d8c6a0194a00855b09e23af496288151aa2222c14d88cc89e31c0c03286350a26144423b8d010a862054451886d0fa613c4a5f92f302f615346a5455b9d8211dc76a42058c6a0eb41c983870aba156c2aa85130a2a192c1af8ccb040a0ffc65d8e6900ca3ecc40a83e910922f540164205870e0d4a001c10b02c2081400145c9846618d428b8511087e210441c883f0fa6226c44a89570b92171433585470c0131f628b851118a210fc411c83910452f763b1864297ab03cc22c4bad9782205c41d843e90b701945ea483d804604aa40ec3c501251ade28a83c5076e3314738803504661ada276c5150a223eba102c56f09da20f431a8dab040a144c288881d18fa2ed427b8bb2903b34640bd8eef103a144c28887d110de13ba40ec03b0229081641e86351a3236ac276817b0ade144c288885b1ce22f0440e88190fa621b41028ce290b720f431a8d191b5600ec276817b0776331411980e10a2e144422088410f1e1e6c7c595d0907b13b42b785170a222eb421f8837107e1dc444a8bc1107a36ac73883bb076e331476f82330d72172241ec5170a2210fc41b8771178220f443688410f3605ec67a885b17b933d60bd8cf5069a36041dd8f19191933d666b8e050536066c6684205840a0a6c0cd8d5e975b33d42c38bac99eb13b40bd856f0a2e144c2888349087e31f441e886d17ba216c671c4ef1ddd216e2898511069a216c6864bdd8a2614446d58d9f10b71c0c27844ed8b0e145c28884ed1b56335c31a843f106e20f43b891fd10b621b45e083df1b0236145ee8bad07fe21146cf4bdd8a2a14441db8faf1b312eb628b8511175913b62c385590ade15542768d190c6a2f7400e8049008e0d7c6688c811a020a6c11992b312ae1f243e587710eea2f042e48cef0d7211dc6834bdd9a3218d428b85130a22338c7028353087e20dc420877123fa1f4c5e08c5112ae33bc67a8c811f66556c1f28bdb17ba382e3b486429c0b381464080350466548c3e487cb0ee21dd45e085c919de1ae41db8d0699c70a6c6718cd09c0b0eec1e28cef1a0e37f62c88bc10d7212663b8849899c70a1c14881310212338a276c56f069a145c28884ed0f921f443b8883f1782110473880d701c23314435c04707764d6a276c56f069a15bc102828705360a446af8dbf1c490d9e20e94c6869b145c2888635087e210441c883f0fa6226c44a92f30c0a150c2a3866b0b81000e085858702c2344c001858706ce3ba46d2886b1dee13b41a68bae89db332c76287030a2614446f387d110de13b26f3d2f3297e0a1c8ea8d5886cf161c6d2886b1dee0d9c97994bf050e0a446ac8e211b7f012441443678b0e369401d8ef70ade145c28887c90fa21f342a98771108620fc44e8e8b0882038465f804706a6161c77b856f0a2e144c28a83bb1cda0d9c1b485470a92003430484590df65094762486b80763bdc28b851502f621ac7748db10f921f443b8879901663c640058cbf06d2011c73683bb06a536c6a5f819b1ab121ae0bd803b0a26144438184f110e21e6ca0f8dfc8007161c6d28d1300763bdc2b785170a2614542888349069e21ac0bd8c7d1dd21c0c278886910e21dc43cd80b31e32000c0058cbf01ae0da49ad8e6c98fb144c28884fb09fe2f6a435cd1300763bdc43583ff1d16154c97994bf050e02546ac486b9a263bdc28b85131dd2101c6658ec510d6287c1f28a2290d7060ca778d58822b08c4a33410b822a3934435816119d2162c08585550a2e14542888d7b18fa34e4a5f829b0f921f443b8883f088210fc06b80e10c5e32746f39289047e4ccc1318dbf0602492c71582230782293263ecd7b021631f406b80e1193a066c9604c7d8076145c288844110821e6c63e4d698036022a435c11502c2144c2888e431b62391c7268d7b0e0633a443588a1114621bc3e984f125e652fc0bd8287012a34e2435ce4d02161c0c2b785170a2218242a3886b1ad21102435c5170a2a035c0708c9d01260f047158367108a21ac40b4db1822a0584721810b1ade393220ac415178135d66268baf09522fea6b7c5170a2218d421f8d69907a21b44224d63900e20243b88839178234cc7658e711dbe11dc22f84018a2e1454626840107ca305a699c5170a2218d421f4d2f8536255a626c51517ed215e23b845e888b145428886b9067e215c25343df8a2e144c1ef411582c2042c2ac81151a5e201c4088c4d23fa1f4c6998cc5191a31440218445194e32c426592c5297e321a699c8091072145c288844101c2335c2b7807d27e934be2b788ab198a32340218342989b20344368c4d198a211465d4c4d901a21b42b78d2f108a31340708d0c9a5f36acaec80e11a3134966288ef6822b05840858db10ab215bc28b85151a4a0134032833f100e20343b891fd108621b41b48c5108a221147308e591cd252bc08a4d259b62358c6928807068600bc0454d25908611446b192cf022b36c46b185170a2204546c98d252436202441c843f19ae18bc3f491f70aaa35bc6ff941d047e0b8c1319333060235a490b8d75053203dc1548522822b36c42ac8e5b10221f4c69981151a5d34cea5f8d4a9a5f396c40887d3297e334208ad2f3297e) (q (ReplayFast.packedGroup 6 0x17642cf8426883f144c2888c5d17b610ec4f7927d2ae6528421341a999d2144c28884a9079232744448666811b10fc20082050006144c20f808d037e02941fe8839095212ac5e583890352109c23e8e6c835310fc41c84a90956100420f808d014a0fec1fe800308ee0de40d485df09d920e621f93f089ef141c94284ba883f10fc28985110a6a30fa046c43f0a2e144c60c84f708ee02340e58745084d023621f84f708f2144c2878511039e337420f80d3011a30fa3d7c2cd244a2d32046c4770a26143c25485332b7a119400e808d17960e241d08ca089ef10fc2898bf909ee10fc0d4466781c227ba23ec61f28a106b623e841d039d06a608c84e30922144c0d481a3035a144461f84a909fe2f2c51a83a102b21ebc933818689ef05842bf84f708a22124406921b068e00f466844f7887e13b400185130a2230fc25484ab17960e2497e8e6089db08140b08ec51ab21144424880d243510fe200820502c2132c26784d109da20ec21f83f3107e12a429a8533095613dc3338ec508a221244068855040a3b1463d83390006143c41c8857239e073c20e841f091e4fcc460485782c215fc102802f008a334c1d08cbe8ccf0ce400181610a1e215c41c87e10cce00bc02288592b26187c3a348598afe31cc63183a119a5199e41c87e1239e04ac24781090b3e199a42bc33900060584287885724362ebc4a1880707121f84421845118e6398420d874690af143c63495931286187c3f0874690ab486c6ac483f9076172221fc43f1077145c288883a8ccf199c2b644ed8a2e1444276883b89e60f9460d4839803e00ac09548378036530a413d531127513b627685c88fc31674352856c8b9314445fd44ed899e0814001850f095214cc25583511c8e31b46e785de880310041f583f1087f145c5f4440188020d3220ac4a91819100628b851307ce30621a6c51317f1081621f8161040a1004674843f02c208142008573082a0d346bd4415887e10540b08205080213b46bd454d84a6476a276c401075a327403283871a7a10041d68c9d09da0e1c31a85170a2252fc3e8883f186513b620086350ae6011469c94bf0f9a227468f443f887e1054276820502c215cc00183b704de0d448f583ff005e01242a685c9075a329c6438c8d0aa652fa2e4c6350ae631f41a68d848a9b15cc6408cd7075a172221fc43f0a9a105410281610ae6000c1378cbb075a1f822a6c161040a18d4381884510da3caa21fc41509da058410284010c6a15cc2d785150a22390c66587031c76153423b8e2f087e0e1c1d68c9d2ab6209c6058c05180e1d7c321443f82c235bc1024415840a18d442a841502c2145c288843f106e20e43b8889b10761114734485589da058410284010006215220ac4ed02c208142008003082a21561c983ad1c564f64650441589da058410284010c6a15cc0018c7d10aa38ac72c83ff082a0d346c04855840a18d428b85111759105697a93d9082913b60b08205080218d42d780030a2e1444276885518fa216442b8bad1c5639641ff835906a2011c1e8485990aa35ba42bc5731daa37f4734485587260ea473244ed82c2081431a85730a2e144427683a90d7210fc41c883f1136225492085c08fc317246cf44ed82c208142008e3f000613b41378cb689db05841028573075a17246cc44458e06150a200c573073e1f84699420582c2081427685731c9a0e7c2228edf0a2a144419f88070ee2210c41d84511ce23b2c23b8841080213cc61b48418a26145461a483b87262f02413c3bf0a26145423b8cc907ca30d240ac86d09dd13b668c84ed1dbe000c0b085170a2a14449ec8cc5075a038422088370ee2210ca0a84511ce23b2c1db8bb089db0ea400181610a2e1444276885510b21dc441d8bc1088239c468c80e104de331235bc7650a6d18060238812882b33446408cef19ae105469744a79076205a102c601040a000c0b085150a224bd46af86b71dbe1ae4253885510ba1dc43e98bc11ce2204c1a883bb005e36ac66282330536219235bc35127b236ac35b8d1901c23312300c20502c215cc28985151c9a346401e844509e2334c1a28edf1d223b2c40386010ee23bbc5e084cb1ce211dc601466b8a2235d2300c573088a144c271833f189a358c22d8bf889e300f41ef88210689130e3af93dc840b000c1c3839f06a23932085c2991e7d000e0b0810b0b0e000c1028ef707260eb47388cc500ca011c5664205870e161c2b785550a2614441028da509e23b641d58391197e39b40238fb30c02130c1ff83e51dd21c0c622855b187d180676c83ab197e0e1c9c7455b8ebe14da278c205070e161c2ac84f10ab63b141af83528ab70e1c1a9938f003a32fc959839508ee39b2278c587040a36942b7834f09860ffc6898ee919963b1427887d110de2112278d4bf25e63564143940689873a2c628882b104e47f43e988491132114476284c328e63ba2261cd131b62379a102c3870ade0e4c1d683a9040a130c2788ca71b0a396474294bd1bbe3502278cc51104e212422844c38aaa13c4261855b18a247f444c8f388ab7329c742943b1cb115362f58c5123ce1802261ce7f18563142102c3a9075a0e4c1c38555040a130c1a9938f0032328465b94a31961130e2aa84f10ab20d3c1ff84c289e332346c08d992876364a261c635098619ac1f2854d0c9a) (ReplayFast.packedGroup 6 0xd5c1a891eb07ca007c65a842086af0d5c71f83891cc90d5e1c8839d1c5508160b081ad0352116c19d80030a220de410283e507e225242b6420583520de40b081ad08b60cec04682050006145c289848506ae47ac00f856d0bca215c1d58ed91d0a36641ee8ede90af145c2898ca7197e323466283dd9f6a0f72242c1a906f2058423f81ad0676000c2408895073a121442b87db019e1774636850f10b1225624081a906f2058423f81ad06760234001850f18ea38fc1d08cb710ae1f6c06785dd10b3177c3b187472b1a199a42bc61f294106a60d6808d0a2a14445eb81a907ca225442b84810b3e500442048578a2a14445eb81ad03520f9444a808d040a000c42b8ed90b3e216244ac5150a22225242bc5150a222f5c00183910756215c1ab8ca090af0814001885710b351e41c148578b3e0d5c65f4841890a38fc1d08cb6890b0eac1ce8c9c82c314542888161186d0d560de81c518e213820b0c1ad011a11840b0873d0e6e106c9f6848a82c302342308379066e06b4001851106aa07143ed83e502c225243334161835a0d540e287db07e6050c046846106f60cdc102800302c2121476284511092203442b820502c214442408e47127615fc1a2802f00591216046846106aa12140d681c50fb60f941bc92151081215e1f283509083143c0e38747000621043b185dc9083000c28885d90ed62de459e82c718250d56046846106f20cdc0d680030a22122c39a86a5094e1f6c1f883e50ada007c1aa893b0902023423083790006122c35085de894f06fc20e84e088c3122424381c50e7a109a0d6d3f1035a21021a6d5750d4252120d6c1ad069a0234230848b036a182c3b4872f2aea14e40e284870006144c4f5836f06f21f6c2ec8bcb07fe12020d6c08d0a2e144c396873d0c1606dc0d687db183106b604684610e5a182c0da8489066e14dc94c86a90d4a06b4001851313d6142c4ac8960835b023493f846100061d7c29b860b09fa06d40d6921510ae122c35086a910b20dbc1a884a70bbe120242cc5170a262e041628b4488c3210404693f108c2215c1b789ea90af49fc28b851310ae06d40db848d2b3e1cf4213885890af182c396872f091a56ac4f54481811a08145bb4461a7e228d40468513159a118456192990902142c29b44818a262b3404693f1146a11842408ac30c1606e400188570a2e144c5f648578676144c287861f2b7a109c22f847f06f2251c42b44a78a26129a240cbb3139a10ec60744618a1e4f740f5872f0e661d7c29c93cb13d6142c2308465084a109c2b284812386073a566d3f1146a023410280030a26143c56693dd27de07ac39787330eca14e49e58bcb13d61194212856107fe17645bbced9073a391a5a6c6a127d12b369f8808d159a182c0dc8a350006144c2878bcb13d6278c21d8b4d0c3e31025a6c33b2b7a109c3ed845f08ca0de41f3802b0ad92b369f8851315871da441cc839179528d60468513036e182c3b48bcb13d6033c41c49eb8a2e144c60c496187ce15b2460c42108461cf444dc1c5091d225621094eb0c3e27ac21d8c5490df10842118737274510562a992f2811b10542898511187e105428b85111836000c046841510de144444a8421066e257442a48958c3e1cdc001808d082a21bc44a851112ba2f344b08c47196a10ec22d8bfb13ca13840d9927d06ae101244ac5170a26144460d895d187e25841b788552312116c65a486f882a217628a8511186d105628b8515082a217460b8c9317ed217620a884090b330b416e8b8090af1b9c3a3485588421f6c23b8379037e199c27046f3a312108220ac4150956144c37984f31077310c16f8ab29073278c21d8c408de712ac377cbff05be2a6a333c6ef0de615b220ac4ab0a2e22ec2208415183e324c5ff4415895622ec2208517082a324c3334415917620fa046c08d082a20e441d84ab1176551a41fc2dd16e920ee288841517f520e620a8c4c89db2ddc16e8c08882b145428b841507ca305c276841507ca13dc28b84ab183d199e16e8b7e89ef145c2888c1a89db10541f2851705be2a92253cbdf05ba2da223ec2d91585105604693f111761054220c513087f310c16e8b8c883f033c21344159082144c28884ab187d028e02491ea811b144c28a808d014630d4200c5170a2a144427983e518450da628b8515182d06b62898515180506a628a85111809028e626808d840a000c289850f0a22100421f808d03520da41fa83fb0036028c20a83551c8e31b420f8427035a14d4606441f8a26143c288872f0e6e187cac984ab18191056289851108290da604682050a2e145428883ff1c8e33a420f8387077a0f247158c9d01c2014c22084a706d1107e1ff808d18da0814723843f08020ce400185170a26143c288847d09da25a46148c5d17b61f8421d89ef019e107c0f280ef193a12ec1ca8e2b0a0e106c1bc928489db081472384ab0bc111f6046820507fe391c21f84010672000c28984ed179611f42cf8e2b072a327482280931cde0ff2276c2051c8e000c28b85130a2230a430f84ed0b9612ea276c5110a2625a42b68c6d0a26143c2888ac10bbe1b3432f922505922d320d4c08d087e100419c82050006144c2878511036606fc0e080a507f60ff41ff8e470352107c30f842708f60de423e8969032613da23ec4ab0bbd107e20f84ab28a2)))) (q (q (ReplayFast.packedGroup 6 0x2164596443f835a0cec1b484ab011a145c1f9c2dd183d0da6046836886af167c1be435586ae0d540d688bb011a145c5b982dd17e50d5619d81ad011a145c28a84ab17d50cee0d6800307e610fc1aa81758676162429c853703661d946e68174887f02344f543f3811a145c2898c19011a145c1ab840b17d10d5e0d68355811a225219dc75f09ea14da0bac4dd0e5614da0b8c17502e106b604684f6824b232c382408d824a02342e481ad07e6215c1aa833b0a220d5c1f28bb486af049404685c906aa06b41f988570a22000c2c484051769023609281ad0e5a0fcca17885706aa0cec046872f0a22121421f8357104e15b41f887db019e28d21abc1ad011a0d5c001443f824a06b41f9885706aa0cec046872f000614441f287db06ae033c5e68c47087627921f9c35510b90d5e3b1875d0d0904961aa833b035a1cbc39580030d920d5c1f28421024a11dc25a4357835a14441aa80030d92251a1aac33b035a324c3b687652a8d0cee0d683570eda1d7c19d86b10006144c3448b9710b20d521abc5110a260cec1ab8b9b05b62b021abc5110a2606b419d83f306ae2f6a1f9c5130a221454627872f0e5a0dbc3d7833686af06b428985110ed6317421d825b13dd0cee0d6833b0eda0d5a19dc1ad0676023439780030a2614444b5896918be1b243b195af18ba2f6c2e4843b181a27bc06783dd12c21f6a1abc5130eca0d5a19dc5130a2a1444627876518a5049e0f58538811b06b4289808d024e1d943b6833b06af11f45cf433b824e000c0d6865b011a1d943b6833b0a2648941aac2dd059a2cc219dc5150a262e5c6294127a7e2023609381ad0e561cbc0018659024a0f9404684dd037a06fc213872d0a2a1444602848b06de1b2425d4127835a1cac39780030cb204941f287650eda000c093865b244a2d02102c3b7108d049e28a84ec811b06b4001872b0e5e196409283e50119049621084a70fb5023662681ad000619642b585690ab21584397872b0e5a0cdc1b784a70fb60fcc1f28205242a122c8e781250eca1da42ec8003108e023456641258006211c38887330e5e1cac28785110a1a0494906808d176904960bd802f0cb2196c32285150d12312414381271c323af46a880f708aa179c09242058d9214cc10243379136109a102c36f097506b60018511040a10fc19b85590cae196432a833b11820dbc9f88355094e122c3ed861f179a311ca3681ad0b7a2ad219dc2050a2614442208c3e866f10fc10285110c7a0cdc19d895d06ae32d442a83f107ca15b435484d307b90d5e28882050c7a0d5c1f28bfa86af000c2c48511080a2fea19dc43f040a000c288833b0b1216142e4938717990cee21f863d066e0814287851112ba0d5a19bc33b06720cdc3794357996a12141ab86670ada0fc43ed81cb15861d1a31ec20527e1172600185890b0a0232220c3e5040a172221fc85d040b081421f80030a26143c37780d70c7a12a4255866b192613f441c883b088119ae377866b087618f42558003087e144c2878bf92a8e2ff427a883b863a2e02335c63d0952144c5e58c930cd518f630581b5036e18f441d85131796324c5d7483b8c1606dc1ee81b90dde000c2878387087620ec6498847128a250c5fe808d0c3e161449d483b887e1bbc3058387036a035c00185130a1e20e45fc861f09fa058459d88410d091bbe28986ef27ba278a377c51309561bbc41d444189561102377c4ab19261bba4f1c9e31926272a21fc2050a6e12ac45d8513087e324caa342058a2614541028c34972f144c28a82dd172d232e4658803064d2eb62cf94009703187cadb8b3b0d0921065bb86a10006122c232801d269a187cac0884096ef1a8425692308c030f2c30083d0968b4f3c3329224967716143214acd96760b345dc4ac38e6a11fc25344d3819e072c0e2850f0e8e134c19b837906de000c28889490cce16143218a359a7e2ed2269c48f09a610824e6c8992455251e60982df1539216614f9224908f16241a847af8cca1eba240c5850d090f763138379084d06b600186590cb6191428985151d163884762810108b2211c4128d24811b023471f83a91c8d0586adb86590caa071c245408d873e0e7476c400390b2058404684810c1606e40db81b5035a14dc27983dd0006143c4a28943090a24ec39e8cb508b6122a49dc6670e8e1f6c35283f10ad921660b081ad011a120444a853689030f740b081ad011a000c28b872d0e5650bc2408859127614e40d981b509be1374965845b12a215b41f58be8927706b40b08481112b145c44a4859835a0584240851710b222562798be890b302340b084810ed2145c29c81eb1776307421d89d489030f740b081ad011a000c649885706a202341ee848110af1cbc39695ac8903000c04681ad07ba1cb4a17848502c21da43b285d9090112162b0856306f20d5a240c161035a324c2408bae87bb145c28a8c17035a0584102cc93189906a6397873d0da5058627b81610a2a14440d483dd09ee023428a851104090f7627b81ad011a000c28a851106760f7427b81610a2a14440d443dd986e116c4ae8356840b118461b41a986de30da0b8c1710059058627b81ad011a000c2888161067606a422d8205127632d41ab83790cce15b41f885fa86af32d4210842707e20714ae1856c840b05840d681a908b60cec0468003040a) (ReplayFast.packedGroup 6 0x88ca90400f9dba34146cb857d041e003c18e831f02f60c441208ed30df60c840c1931d1a9e4edc1448e16848317b46fb420f82f63414007831d063e0c4438b8ee31dba15e437d8d971bee083c2f6931c841f003c18f83211075003e0e082411c2e50d439d800f09ba3b4c0dc87330a763aec143823906421d0418e829f053a365c7718d4f0da6160401f80f9044611f463584e909d64b5462f400f8e660c843a0831d041e090470b8287001e005418f83210b12196c68282851b2e00741ac8edd1d06105474e42419b2e08e4120822305520a8c7718581001e00540248287061207fc3e487e90a460404a778eba848334146cb8d4f007e0a1c191831d1dba4bcc2be87d10f9a1e6444e8df7013648ac9bb80ae841f1b4c45e400f9dba0c7c19088411dc6003c70b865b1b2e52a413f400f9bee17b42bd832d0472341401e809b1b2e003c0bd941f0f221e648fb87d1283a37fc1079222801f37dc6828d97013600f42f6857b065a31d411c831310aa47dca0e8dff05ca0b9c1208243041e4bcc98e87d10f9a1e64407889d016602bc1a2860503a61d349b782a9001d083e0f9826b04d21f14107876e90ab0c7c18e87c91132488ca5382870df60c42420cd97063e0c84648828710770a6c1488d4f276e385a41cc801106610d430880bf2686101a413c51d26cd1f8e32f82848f87092410e41a185da0a12075c3bb2825039607281a101d504de18c81370f491ebe3a8815f09d23762297c0bf2afd1326297937f09911dde257927e8edb0dbca75474b8aaa158434647058d021b5237fc6a30dad1bf630987550a6210f47c646f3899a117a20ac57d08291bbe31394008d27157c2b2828328c919ae84b8a568cab195458e82df149d195616982d7154118f61e2938e8c2f489425b460385ba521a2f3c1012ba917260808ad32ba916fe39e9559056d165e59582bf15e108361068cd48b2b15ec2ba857f236d143e01e8342815b00f405680aa89ef0b645d4441580761052276c55f0aae176a155c5630aba176a0f3c1e72aea371c27f927f2a8d08f66e991db260d053e1908141264e03ee35182b480bb161c2cf83b90bbd003e01d81fd0f9247dc6ff82410bda15f43e6889d0fd247643e981f3250648ac0e9874d00ba084c007805709da1f0a02ec5490b2e09c444380fb0361005618e8321062608e46368d790a1e0a1c184830b1bca339c7259469029e394402e85ed25e61f248fb823d0f9a22743e787ef0fa21e643f492890482090c2be803b0446005202ec14f1ca235e4673850f050e392c97987c90afa37942f6803b28d208e40f9831f06423824a1984f71c720ccc325957100b900562f682e505ce19341548271002a003407d82ab0ad2074405581df1411053e6f28e4b0bda339ca348d790a1e0a1c97987c923ee08f43e6889d0f9e1fbc3f4823925120904121857d00760c2c0f98c6d06260c8418e829f0546382469b82e505ce03dc11182a904e2153c327876f00ae053c2b4c1b11002221c2b48b39262a180a2b4c7510e960b82287c50f1af20a242878d7904720c84111853985522922287cd79063e0c8418e8e092846523c9db827f007634dc322829b28ba22e227bc0f3063e0c84a19827d053a38e407c8d3689db193c92a44d38afa520ca9044a78b261712220c6cb261110fe5138c0109d62fea1edc593055208ac2e3888f23b21fa4109800d04e1027e04f8da085ff4da4a0f413b83ea026c3b74103881e2a2a04fcd0f0076040c04f8e450b060e1c1a288110f3604ec405889d05fe37ea1b5c0211ad10bfe06b8ea70a32147c778840b245649c421a8bee8207343c01d809f1c8a040c06b8d0f1de239cc408879b027751346fd41039c8a146428f8ea706d6102ca7b409f813e32f4687803b05fe0f6c5df8407013e32f4687803b05fe0f6c1e380470a3e4004735832f03e2146428d83d51bf63bc4753809b0afa17b422092f3094e18bc9158899114247dc3cc823d015e02cc06b815d137e023c4ec804d0dca1dbc264843f04d204ec225810310c5129e687809f197a00ec17f83db0b0e0f1c28f851b0bba157c82283fc8883026c28c851f0fa21f343cc889d015e48ac06b862f13750bfe6878ef12a421f3444e8dfb0bda15f428c851f0c0a4a0c7538435026310f4554409f9a1e04c477a8581013e37ec2539282813f37ec04d84410b020bfc01d81f118ee1474287851f044a08cc6eb92e11cd60cbc25384d3015e3bc475387910bda4dac3f191c915f6027c3e286ff0dfa4bcc13486170b2a1a4a242d39f115504c609882ff8a3a147c0288053128104c66878dfb0136121472285891e5e3b0c19984d301e610fc0808d551c3a01245a1865b054204c417f868c89a700ec0f887770f2a134a242c03b0b06121445588110f36134e05784a781c23a9a242c3870a3a147c1d3838f04c20d5c735436b8a3e3a9c1b58389074209847359001197911f62c088c52a7110fe07c80f7087d0f6e1308233044e32f40dd83db1dea110423e829b117216fc35c95451dae28ec722447d8026343a220c64d0c9610fe70e92351d850da68fb823a86ab15dc119846d26c246d219dd2e5238106b68ed80d52b89023635084868007145c001808d0a260cec0d68515184212ac61682df154d000e0d6835509e622ec19d808d0006145c1b484ab087e2e1c16b82cd15e6)) (q (ReplayFast.packedGroup 6 0x187c46e495181aa08244a4891e92970c4c205494983f207ec6078c2c91c32384202493f847208ac6d1493d896a0f4249bc613184522560ee889482c314740b041158aee045249ac9c929ed24c625695ae8de70a8c97446618cc21bca0d0c111034124be2bb8bc8869b12ac1a6492d8eb255b2001c0031a8d24a60018e34924f000c656492580063aaa48cc0031d4924560018d8c9223000c67d490f80063aca486c0031cf5242e0018e989207000c75b48f580063972478c0031d3d1eee27487ba834b075c0d24619807650a2249c4930c3123be119944691d3386c6d348e58afa47ca471c2332489238620584fb07f9237e06787da91b308fc1314839800637ca3a4c0031c210bae987926f048d0a4e27493ba84b308a483d40d592220a4c175874901aa237c21988d881ab035412c8903086224323a4c29312221d2412988d88e931d24149891104a223ea3a4c2eb03c2035c149891101aa1d644708749261e496c24888391205238612a890c91bf035448148398ffe229440088330f42138c3088cc1107248a4637863b00e60d6c2d783d112690bae14982eb12150a4e4888255052523763b195b491b71d7432142938526236c175891101aa252449f84311295236e4888253004a07e400f808b2a5d1a5634a81f92ad11a560fc8563845608c483b4293922209444b1869511c224b4149891101aa1d5cac388db11de158c271883891b7244406a89510eae561c3ff88a510021e840ef81f9086a184491493211eca08b483b42938d2a0bac48880d50ad615740148567061e0c2446e83fd080e138c0cd868d052623944aa896d126210cc9864293922203540fd88df0e92236c48a843d0525237e175891101aa07ec4a9891911d2238a46ec69505d6244406a84fb12c62374497895311c61d5c41c958691bb24b4470895110724c3a3a4ce93261a10c446f469584a624422b1c2eb1222035447788f311ea10c4986431992ba23c4273895885d7244412981fb05d61cac0fc89110e5e093c0df82f319021d943af874904aa0354470896312a224944828967123e259428b8611086a16ec18c86950dc247fa175c91104a20bac488892911ba27342b184af03f23d6447d82dd121d23a621a82928ac703542b5802b004a158c29b860b07a213cc0da81b7070a1194ac7873d09150bae494891111ba1c7406a81fb0b5e24dc9fc83c3128649fc29b860b09c606cc0db958f0c1a1cdc17982eb12a223a447042eb9222095449888f512e20bac49348e983f210d4a9788fb1eca23a249bc8dd04aa0354155856b005600942b1801f095e24ec29b83cd09e60e14232834c91bb09542ae85630bba237247fc4f307f9237606a949904aa15740fc801f23d6273468a893711fe237449e84352709321e3b2853c990307ec0fc872d0e5e0ae463ec1c5049d2736012801f011524a6488825112520b6448040d581aa18acac742eb8dc205743a881d51d024ca49a587fb0ffa1fc444682eb166e27346ff487d8dc24d2a427c4e9183d1c9619a9577252d0d760e893e509d61fd49d4887d02aa251205ac35d105a213c20b87250169305660a8c1298f7160c1d0952698ef0e3c2bf803705521e063c0833898eb11dc49c4b29866a1d8c2eb8b2898e71b0c364874698e3164c2bb82270b8d31b658c843d133131a634f85ac98c7011c0474c59a9b2315662c8c55073a0e2c7bb46f5866a1bc437a95ca98bf0a4445c4c5d98ba0e641d5916e98bb3e4c1c88f7c98b331547b583911ed931561cc83ab074a451a629c4e109b61bac2864c51a79e12ca626d5111865310e18a815f26f130ce35182b6928b1d3c296487f8e5614f219ac3351289112e1b0844b24bd1de62b9877910fd30b616982df163920c60f092a48c331864418416382c64bda615c3a92295308e3ab863a98431a8c3694c1f8dbe1d443834c1da7824f9260bc58325cd303e35182b2981b0aa42f387eb23c20ce24e6d1f71399302e9fd8389073e45e222cc5150a261162604c1f10afa17ac9eb9222980f160c8274c03a4fe141a5f6c0350afa520c8e048ab8af6181491088aa97d71cd439586d286731664a834335866a0ce42024bdf8ea602fc21a86110b764bea448c4af18b120be995882f1121127e24f91d297b712bc4a14bd78c3e10825eac27301f52eeea249217022204b24fcd3e502ba1b849d246998d3227e25dcc6830da92ece2188a8a9763169c3509400975310ac5904b9b83d655d25cbc2d1057e29625c0c2d714952cee32c868c96631d6c36b4b2b8996141a579c6830b152b4e555843315892b363b292989587050c4b44aa18e7a1cbc36b4a35a2ca550c8538571214919fe33c867f0ad928263e5854728951ed621e87b493df1dd425349e38b4e1a841c249bf807a0d124b5ce73007a4e7a4b4c6a1091525860208344928f033c06483f892871d7c27e85369283485c912493ba8b2022a462c61f29d90d7e1a9835f06a122ce2188af291371d9425593dc912b16f43aa843709424c0a1edc64d051a0f6a443c6ad1c05218e265866490b3164c459444d80a60ccc3b8876f089a505242ac23f1bfd21062fc84cf07f520ee2e895b28a7756f4232447d8b121a32189c659050b132c232426baa124892134c5570aca1a32120c2332621003e0078d04841f0e1c1a8400f9bee026c6cb800f007651046cb8edd0472) (q (ReplayFast.packedGroup 6 0x32be6f4928b1c6d32a69478ca9198e10546574cbd8f961dd4a3e41c3870e32f413081c31d4132f61c38cbd19d2399a651c3871945338e6478c9f0086344a651ccbd19c6328a694c5590bb5214e0e485190a3a214a692c0351b912d9e24b8b668be3055c2f84d1f886629ea68cd32f04aa4b4a689c1c9193e49246664cf5865a0cbc71647dd8bae1942394c6351b591c060098cd889830a1c97441c9850e01c404f81c925d21f720e4c7010376334c39f81c909820ad432d828719ea01c438b809e89831c040dd8d0f0e524aec68984c11aa5344e14a8d0d82aa366a394cd2b052a35aa380c28700e2027c38087dd0e2e1ca414a82890a1234d42c28fb68e531c043948071013e1f7438b82871a4e0a2c6bb865b19eb1cc439f868913921b5a394c071013e1f7438b82870a32146c94986cb0a0e14240bd8295051633646bb80390cb61a342c48dad1afa1ca46b847dd8fba36cc14c8d268fbb0a5414b8d648e031cfc0e48207056e07cc1438071013e1cc428c851b1e5a343c67a8d0d1a261b4439c92f10fba0a5c7688e291cee395419981090b32160c0cd82810a0e3c0c3228e070df61c023eecd0f19ea0a1c6bb8d7d276e0b8c66c8d710fba36b2689d2bd1a1b1cfc68787311a1a14ae369852a9a1f01c4204809e9a1b3b9c14b8d9a9a0f486c40387e90c9a3e942bf921b101a0b34a304d058e72146428e815109720f246514d018552179a67dc51d0a3e0e1267ac28d051236ca1c2c59f070918562c182950c2933be16982d114ed33a66718cb9072a3a82673c2f3062133962d085dc99c70e641c88cae997b147428f835683870eb41c981c31971325e235924a87af35ac6d68d831afa33646ca8d9b1ce611ac1eb4c47807622e24fac0e109091ce628e851f077a0d5a380c5ed2465139e325864d09ce3652371c5ed1ae119e628e851b1c4e3c847664615a65a4cfc60b44e7a46a35da0e1c6e31ccd045ea568c1680e301c49218c9680e301c40e1811709ce17c665c81511aa5139e0aa84c182ae322208bc73927f209840dd84c1044e32f428c851b022d130639c80711e5e146428e8d951b1e13042f88d9a892b311c60d43198a32147424a8ab883871ce465e8efe822f27fc55a84e7156501c695e8739280a04f41db83c30376081c03887430e7e16b464b834b1e5e185428c851b197a0c6427186810cf20cd404a84070e7e072415b81c307de00b438081168e731cc439c84e30e32185665e9489197a146428d861513ea28da30ac5190a36185266bc03f2a79334e36592bc99a31914325864d25723852667c6d30ca1106639885190a3a1cfc00986d10ca2106265ec51b197a0c241828b17171a0b3c5594cbd997a0c3c1848305163e2e541678aba997b14642728309060a2c645c78519059e2ad264bcc97061e32f2662c2c5167932fe3018b7d05ae2bc265ec5190a3632ee65d8bfa97ef125c5fb4cbb980213945fc4c978a36325ca6e8a26996f192c3268e3d246a383265ac35306a200642aa838089eb13d49824cb18e7a1cbc3138623195b329c369493f99ca24fa623c433086a311a653c6830cf60b52650d1db1ba5309e24b8c26993b0424150812e99330a34975940a991b03e422a4c818dd6481a482c02512090a4e35086d282bf057c1494c5f8eca1c72611c7550c752f263b287db084206dc30584af09560e0a4e6c4fd080d0736012890080e307240e6807093931614346497180da36da377c5d50b9e0b52212d555084a1bbca75872f077e4f72377c0cf2aaa1094377842282d305a40ce496f81a600b24b6d1db23da57124b3c435245d25967d49161074246624b1d0f51eaa0e84875495d8afe527c339495983e234a23ecc049280d1b662d195948cff1f6436c4335866a19fa41dc3351075199e19a86668fc30cd43f04171866a05c20b4c33502d1252619a957692670cd4ad94923866a4cf2490c3352b9d247e19a95ca92370cd4a784913866a32d2475c33527cd239e19a93d08c4b0cd431248c7866a4e4a3cbc33525ad1b9e19a92848d670cd49284695866a1b9a2b6c335239915ae19a91ce805b0cd401642d5866a15b2165c29911164a52161c8cf0e061e5c3cd888b114619d42a588c6857b193462f408f8056007c0974025923e07e404782bd2102009412f82ab20fe1a5431a82df12dd0096047891f057a0b7c01281f9003e239c045807d1e690af6047856b05aa0af416582c3163a0c04499456b811e247c0fd81f901ae097c15582311fce438c86f90ff00760a242be92232836513216ac91f01aa08fc01281f9003e0b544a482870602022c1318f4b0c5e15f41178f4f1e124d9497942d5811e2484475830105aa244a047c91f01aa08fc0fd802503f2007c60782c9123615ac117823112461acc7f18f09011e3f9a491c0d5047e07ec01281f9003e43947ad90ff011f0a2404789130bae247618082629237096c475456b8ad623ae16c891c8ad707e40fd891f20e215ac015855d003e0c04489828b051a406ca2790828d67247c2b581fb005615740fc801f0d660a5c14a828921ce513c81946b38afa00ec48992f306160c2418082f90fa21f3449188eb123a246c3cc889d1d021fec3f893510d66035411f82630c5e48aa4a8c3e511bd247e06a8951060208244ac8953123d256616f82d9126525566da8f4892a707ec0fc8c0e91bb) (ReplayFast.packedGroup 6 0x4832085c01324ad03fe00991f8818b004c3a3409f8026073a038cab5092e2ac202cc9330da5004e28f80c500b20cf409e8071013e00f40099001061a042c6938d831e5a03fc1c4834307ae201c99a91f710aa35c2085c30d1b5903fe038809f0026031428c851d079212ca04fc30d19b101c602c81c9192201c407f8d0c80e3072402c804104220d0440887d300e2027c78140ff99a603fa04fcd2125e636ca038c09f00e2042c33c40718a3a146c038809f1e46042e02c857f042201041a288070fd2072432680f70a460b34a7f409f80b215fc1088041068a20340e1864b059501c602c857f042201041a288110fa652fc6b880590afe0844020834510221e6c038809f0a32146c2f6809b2992235207fc1c300b2010413084571016227407f822700b215d409e8d71021636b207fc13d00b201041308457101622742ba81bb01fe3c0c703810b8c6a48aa07fc0590082098422b880d11161aec085864b027a0164020826108ae20243ba857501fe08440e485c112ba18d43268678861b01640e48c908387070c108880500b1070e18683590d620c6440487750386084409e805904c203fc2ba87290b890d664048775042201641ac826101fe18a21acc13d0a32147c1ac8ac7155a10cc218898d04be2b2a18cc1c31b660c646698d9a86b30c340e18db30d963432186c38b0422070c404877506b20c346d686e30386139c02c857f100e084419680c50a3a147c22783c915162a3c47e83610f89113e0e4821100b2070c27394ff0d621464aa88d9a87170844404877506b20c3402c813d0a32147413080ff0c523ad435886b9096a3b821acc0590afe04f406289d729aa019467d858d04c217142e386350d723b82186c1c31b05084602c813d018a072428e851b0a3e0e1c1c4839f073a3324733826119a639dc2bf921b1a0e2034707888b1e42398c32586730d6234120e1c13d00b203140e4851d0a3e305c3e8880f03860e1c1c4839f073a3324733826119a6486c73b41c38392514c02c413d8386084409e41c383863a8209ec1c31d4201640e492bd0d6204f474d8f2f1e5a48d475c85f11a9104f695e86b1027a03141e4826113ae397c02c81c9061a3ae40dd822b1df2363a186d2bd0d6201640e4864b2492010c6c7413d838604f47504201807a49220e1c201038611ac74d8201038601641c581c91e5e3cb491a8eb91c263524326849d29fd08061868261040201641d18d8f00b207241139452861b031428f90011cbd070e28c851d0ca2070c24887310a32147439f8853186e0774369851d0a3230dc03886690d0230f49ef874f0dbe4ab20e1c51d0a3630d2060cbf313a610cc609405981820d64038809f00b20ffc0e18c8f1b3503061ac94e3018901661ac80c5177e1cc402c873f0e021b3c0e482610182113c75c86b9163a01c404f85190a36140c1868504889f03041ac80c5177e1cc402c873f0e021b3c3a1864304c2146428f844f0c6a3c0c35c8c14889f03041ac80c5177e1cc402c873f0e021b3c3a186430a32147462d40c186b21c040628bbf04c203fc3a187310c86533402c851b0a3e113c7738e671d7e3b84750832f0c9618d43368e8707ea37e42f280c08e0318f40624599a84e31e22a0c25f12690d6671b80c5038639044eb8cf500b2395465b8de91c9e17b41ac83c904c203fc060c0c111323c321acce371c9e016472a85791bd2146428f835901ae26ec317922b0a8222621accceb06b2393c0e4852b1af915066f48e4f0bda016472a857903ea33ac06281c31c82275c7168cf5196e47dc3e28dff0b1a166411f93331b8114ae979803b284d142612f8992881315842ac85dc8387016424887310e7e14aa02cc05919d601640e18d0f1a75070e02c81c302aa39020e1c05906b2334c009803903850d6604d8de883873cbc02c8e3d01f203144eb8e2d19a606ec02d826103e60ccc3b787c9125e35f202cc071013e031428f9405299a011c2c4835927f209842a081c31cce3b8402c8e8683870314038809f27f23cbca0294cd008e16241ac82610a82070c0aa80128387147428f8d091a3633dc67e8d03178a33c2062c0c50386327c2848c82838703142048cb90e62146428e873f199e1c0402180c51946088c3c184091972070c7978cb327a6201c421878502aa326c64482a110a5328e06281c30e020724641850928a6327a284c0c50e0207240388ca9013d10661188dc888134af40e18071013e10642048508883304f435881c3018a0724398873f199a1b441e18c9f08323cb491a8c890be33344a7f4419818a33340e18cb30c96338a0e1c387027a0e1c06287310a32147439f8cb918ae328c36b40c5818a0e1c09e81c2818b1c0411781c928a6106401a80c51caa160410187d10f3232bc67544198386031428c851d02a212cc1e1841883871c0411781c900e2027c2f881570386514c72083ff191d17c6038809f0a32146c28285f100e2066c04f40c59a1e0312647c1c919d103160ab8701039201c404f8cc7191e03141ff850919d33b847438d09082a3a82284c7010392334c95e82610376142435880ff19ad331e28c851d070e12cc0e14c8f8e0208bc0e4945302a234ea39cc3090a0d1c06647870102ae366a380cc8f02a24af43588c8f0392349c38082610e721b2c9788d831b6635f4273838f2a751c062d781190e01)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdc24248ab8a26310a2a8c5ed115511362a8844c91cf27144734cd39352334c5bc45218a422a7266bc59319ad370616f89b491ff23fc2024d9b920a366a0d0c1a10549349e69390bc9b6f05749dd4af785a62bda6dacdb315ee0b4c5404db385a20b6452a4ba5856a27142b64ac7974a2b1a686cd0d03f20ac26d8c35d13f90fd61fa83f70abe36b6010821c9b572ae416e8a7c974b0b6416f8ba4958f2a0416e8ac6949b33bc5264923938a248a245c45709152d1e1628b468223044404f4da79e2e4da49164cad8b961d8c41d8cac9b4b1d8c3684da189362e626cfc56b0915366e3cb8d089b331a845984d9784ca4f926cad335260e2eb2413c8270189364e31095529b1f0bbc13f4d8d889e4e0a6c2d1db079d360e37580c49b0307940784d7d9d4648aa6bdc2390452088c6454d79845e11d41d08d77872a42722ccc03b0b3135d695892229ae308bc1118f548d5b186c30e8ca71ab512c635684b09adf081c10d81c98472072267dd3f9081532863148cfa98130cc460448879942221a6b5c667068135a61cd8f40982b08740108c14998f07ac078437786ea0ddc66344db82e2136a6b2d3d513fd30ae0de80a70ad90836106823680ab164c02a4bb197621b4259cc4eb14412a1e54382c916711d3e3a792c2981722248e84a6395020b14531414b8342052a5fdcb752a2a2fea42ac8551856302c8a4839322bd30aeab08391185501562ba8055067d01060208fb890b7011c42d4d63845608c48394d5f844644026acc9330de93556283840a9aa71ccc3a286429aa31cb4a5a47a98f522ffa175c6d1280a1b5a063c0c705d5353e2aa85610d09352e1d68f3c9a930e4c1ca8f489a5734ac85590bd07323d0269ec3a11a79351e14b94529a833d541c88f509a7b160c11291c48d5f15ac2b686ae96df0b7c16c8b6e9a7722f469cd307096d34de16288f89a6b51e43fc4d3396c22a22695d4f507560e4479e4d039a060e441ce909c9a4f410484f4d2186420b54355830d28c9347e32690c49a373ea411790d0904742e47ec90af0887103c783882308852a3e5488497151d344e54e951514f1343e86782351e891abe2ce86ae991f00843fc4ba9991e2ea414b905e9a1b1aac15a44a389462c62684c5fb05a9341e00c87f8987715fc2c18c3b21b51bc62cf95c282170c7c062810b0de134163a081c7091925964b28d051ee60e747cb4d05874a0eac8ac46f78e6a1bda681d0a3071242ba680c6bb22b528562758a1491d34b8c36886a304411bde2fd86aa82ef1bdc0bb42f391d24eac9d790b082df05bc04f810d05e533f622b92b287d30fa43ed49419282485267dc01307051c563c182188e1f1c3c38a4cf7994e1b4267ac067043d2fde5fb8bfa99e3004c1bf4ceb879e0f4c25694ec99d31d6c1c54ce39a3e25fa4bec2c512f929a61628a6899bf072410f46f18de20b52413c8270d520b5266ccb8b092e2e3a669c43316e5334619a8d5a93ab275421889e4999f469c35d91a298a7314c79881551f51333613092b28e2b1c540624b2b8a1a2cac20243818c520e02355c6ab0d4e0b52663c66702e2137a65cc5f9018932de8ef86d49967329c1524c998c9a3262657cfff1fea0e348054ca981fe0a925b3cb6716d5328e33186f88297052c04f4c9fa6ae448a64dc9330da10f6e35d857307b5314e0ab815120c914166298504885734c421589aa8e571cd439586d0991f2ea48124c89926606ea641c109005931e602f93b49677162459d4c739332048c4bb4c5b98b63f7c2b88fdc98b715dc2be9018987b3f54843803928992c4ea24827f02822c4a618c75b0d2b1a5438c4c178e7617ea60ac66713252fce5d987d0978b05c426e4bb380721eac3cc8faa829704340a54ba9852a0a648624b1398660adc2ce85d8960b160401f8f1e9597060c2be9276955b506c5494aaba47e1112554c57d0b0241b22f4c03b0bd22a4e01d8f1695171d0439986d293ef1a84a1849f58bd6134a4efd44d02761e424ebd50f13350a06186828093a707c40f9907691ab23544e9842d1751274e46a8b13086e2c4226bc4d7132717e41fe4981930210cc545498baa16269a4c4c989186210bc4fb49898872277a4c2c66709bd1bd618f86f5018925c604e852a92bb05c41f680a6926b42fc0c18fd491fb088c7f248d5960a2bfc2188b0291a7261421784391551231e0aa904890ab55749fd485391d603c2404c80910a62604548841f1765214e21b842d1312107c554480995262b144c5842b083e2aaa402c7e1282d1f8e1468d008f0701ac033809e8e8f00dc4fa47438072060c90c473f8ae6475a398d30708c51ca6013812e8e4b4dcc32c84ad0d15050e2458143025d0d8602283608e031a8c36846e7853a4ba2371c3f907ee17e426e46d98d4212b436b46798cf2055c0aa8f1a8cf340a47a2466d8afa07fa009c01312e1197e00993908c53004c36c460780261c922f8c01318e514ee00995be8a3f004c29d451d80264e2a28dc0130c0d146600987e28a07004c9c6414f8026053a273c01319bd115e00995bc889f004cadb43d78026533a1c5c0132b990d8600992088197004c06543598026373a1a0c013252d0c660098f14861b004c32f42cb80264f12130c0132795093600988c68423004c93941cf802609320e4c013256d070e00988d28377004c373413d8026) (ReplayFast.packedGroup 6 0x1a84034883a88ff312423f8555117a2a5430182a7047a259462c9203050e0e0c8ed8d711efe01344b1866d0a8e52ca23fc5df0b3e316454a42bb8afa2aac8e041618c7e190412e8255120a39bc2c38e8b0b963a440cc8e6f0b0e3a2c8f58019003a058412a932f0b9618fc320825d120a11fc1be8a8f001e133472c8c21057513362b285cb0c7e190448284cd0da60d0433383090bee19f2266c6c10d464f6a1bed59f038e0df223fc25d1af60964a97837d1c1a34ac1d582231a810df62b285cb0c822414350959f26ea13342fb81bd130905862e5863f0c8224141c181610ff20df435087db123e1b4c0e5844e86fb172c31f837d182e11fa266c6a1011a4dd4266834088ff172c31f837d00d21fe423f87db038a25a2034c38306ae01a41f387da9d1739bc2c3819904ba097c317805d25b2312412c8ac7152a263469584391f22466488f85ed17d939be0cc863f0c82097412a89051d1617442e584051cde3a466568d211a3539be2fc837d071639ba1bec3e707d60df4acb89f682c3172c48283830ff21a841f386d302c2247a745cc49152a31648ed82591b55346e57082ba8f0755f41ab41998bae09746d582550c8218fc2e685d30bae097445e823d0fba066468d825504be241412e88bd1a420c84301954707d6096410e830905f2008c0f787829a37175c12e8443880e551a0ccc19904aa175c12e88bd047a1f742e9844307fe3a2a221c2550bae097445e823d0fba110c7c8822f2179110e31f8199077210842eb825d158e110c219882385b20b7c5c34443833209742eb8255117a08f43ee83b9070e18bc68d8823045e3dec78984431f113a2e4098019265e0962671c57d2455212e16a87e108ae121a0ccc5d704ba551c2058255079a476c2e685d70ba60e1c31f864104ba097c48284e3158e22f43018d21050e10141f381992aa2338c4b3419984ba22f412a823d158e097c12c952f0332212a543c2a3252529a654382d914d1120e2418ccc819b07ac06649f3ab8a27ca743c76926610aee5308a7d05762942742c2a30d113a0e5508bdc930326045484e7f8e2e143273dc7350d3a366a73bc5ed09a5338e9648ce29ceb109c069932e9ccf0d6416a46ab8d560ada4f9d30706fa27cc2d382b69ad7535c6b58fa7073e3dba6b5c3ad0742457a687cd0f0462399a4c6c98d05ba25fa5dac6bb115511fe31f8641120a147c23f8d6a957b54ac5da4a8f951e128424d8abc8f0700840bc8782907b006441e4e718d560aca737cc5914b539b6a3288a69cd739ac7a382231ead39ae117822920f939a62c285da8e631cc4a194e5f9c86397a5efd1db079919de02495988ce301f40ec8bde8a8b19dc2a286709ccf08bc7d34a6785ae299a570c2d305b20b245704af79b662bda12ccd7104b139961118f1c9cc705046194e618f064cba349d32f00461a4a72fd1cb2426567a72cc6c70d82396272ec6570e16272272dd2152396121c24485a9242539660dd844f139139563b1838a828f08f410c91db0436051cae14e538c264d1a728c59f0bb9096612c8f449c9f04341414e4d8816101426789929c972eac2728b9c9bfb2dc45b584e516d134264708dfc8cfb101c283867d0e163422723c6432476532a71ac5331c6a142a722c9a9086a2dca721c4ad1ba5335e66b905c9c8312b4acf4d1f9a3e4242462c8c50c8538fe080803b18c9309e1b883e705a906662198c26832706640c9809e9c7b088ca8d4ad38a1a10fc5694e3b82e2138271ccc33082138de5318a650862297a37bc73d0ded292658e82df163a04461668a48821b04340884e358cce0312717c7410e661b5a37fc7650dfd38b63a087330da12e5e1698b969bdf15dc9b191c095e30b4c57842859bde15941424af185b22bc2715c5f707f5299e61682bf14cd3856a818e149c531d6c368488389e6220a713caf51c4b0b645284e05866a141a6c1c2312a3532e636a81a91c091d863b08d8293a3524422745f78bee32e24e7c9d1139d38865448a9f086e2a7270ec9931b7a0e2a70dd559083d3866489841e97e354b454449d1a4e227442198bf09bbb46f46ee4b07960e2c342188b0a98e331c4577c57722f529365268cef05b22bba633c2d318cd2e065878b1908622c6a542ccc92802189c46f4603985a180c5c08a8499bf0e2c66f4e1780760af270ac1230f7526565868995087a2c2a5f7c04317dd210642080c494d329a45434e138d46239a541d22510c64f3a27bca8305be13da708c55f0aae1772707d0451c46248a706ca8f05b23362704cca70351381e09e8d29090138161e0841e9c07336416c8070808300f40204c11a14e45a48978ffb05792fbe01d803f1f75273e4e78bef086a30426fecb2b081537ee91b8dda9bbb37745da48ff91fe102a694c5611a51297e52f82c514f5104620882d905922cba6fcc57724ed37de6198a5da49e2972569d15d2a8a43324b3d1532a8a42f2098d23d15a648f44b381309be7244c2134de9953e260c21e8a9c8bdf00f42f74a9596de2a526f3c4f30a664a440e44887a42a19944434de5803a4afa692cfc500723f62454c8a923d24ffa37ac7630de91d1e1d08746915708cc69241d583aa22aa6cac3c11b2937662be94a69b1f198c6c744f58ebe13d26ebc43526152eb61e08bac9b9f132c1ff855707f6009c621c55908c9072610381c8890b)) (q (ReplayFast.packedGroup 6 0x1cb42d643cd825e501c7564385870a0f32201c403137d3ade11590c09d6b1d9425786d69d670b645994235846a3e541188f40846b08d411790c09aab35547d682311e8d39661e78d59a3b601a2693d16f1f2642fc1aa919c9a070edc69a4cf78ba2340a23ac95319ed0f5e1eb84748e7f08ac39f43758d520dd20a0c76502811d8618e876089af029426b4c8383f6320a225c33308952c4e32d8b129a071d8c6ac4c1583f2305267bc6a319ed27566818d268f8f396458c44958f8e12544ea437386e60342748c1bd038a3a4224ac43d09293ab6082848e9d57304c15a4ea782aa055c793473f8d761cfa353c5610d4e519274bd3b90569209e3968826880700f42014d859b0a3d62722ce452a0131de1148c769c8b1af435f91a486eb0dd42434acd895e2b321b8ce4516f505ae1b886270841029e0b580a693533a5c4d444238fb6108c31383829d4b018c6314d3fa3da476c69f4997932e562c96d499d92261f6a4cbc997085a2672750cea11d4700e401f8fd49d43409401d8fc08d4b3e3c85d916b06aa463a0a1c6a502853a7e0ca818f042139ee00e92de8b2b39ec2ca90a90ae642926cecd9d0306348a068c0d1084d09f618f827c9d3b05c46a04e9b89424fda1f4c02d01a20fa24d5c9ab13653a660db860a99e33374678401380260dfa706c0e1250526ae4d589b08947128c58e48418a6621026b5ce0d17a506460c8883c9a7f108c21080d32a810e9623b8462832f35ac0cb83a507460ebc7b643a5832e455c1d28f94935710c421e89aa92df10d45c140d181a225ba522cd3f237e2eda2d6c72f0b590ea630986111489065e1d5839d07523dc20c8c1970322027a394c01b0e513a56ac292229d23029c2b54e8b81c2322a178c09f05e2393a73dc5950b0215dc8b3437f895e12ac1bf4cc1954a33044c34e6f838a37ca72ccb1f09ca2c5a6b2cd65156938362728bca9bef2a3403e89bc9b830064aa04da1813625626bbc03d1fa935c6869954522c5209e39a873d0e82209a60bcc170c093556117823521a9350633384e09a5718fc37a466ba82219ac58e4cfd944a10cc50f4ceb930610e454e4a7f9d0229ea09fc13f14fd2aae5558cc2964b150c91f866c87af0f5c6bb8f3a87af0e241d08f3c83770974aa341418d424c02036c01d19f901a60a0806d0ed201a40dd84ab07ae12bc3b4890504ba2c9452641bb828201a403687690376231412e88bd260e0f5a462c25d152906ee3b484a9079e190c91d825d118a551c30d81ba87af0e1cabc923b1aa60f5c68a4cd18cb6303a662ca13171a13a45ca41bb804223fa0a0c06d12d201a412e81bb028232561908a5c82831da464a85cb0d8a18fc0a085d1061624141848e34992b14f44c6c1b51bed06ee12e896900d21b1412f863f0bae0504143862f131a0c8400a946f1af6296c0dd807f1986322c555c9ed19292636036896900d2097436289050c7e10142e585d104aa1da42fb8d210821050668d8321181e30cc0a0832c928b3f84aa28ffc8cfb19f44c6406d928a33440368aab0ec63312668c25d1a3533166078c330d464c1c0a281410dae1b44a2482ef0716187c67584b2995b4a7c3464c2b8e1a17c25f2c9050c3618746684bc783261432592c6ad0c85299e6628b78824b1d4409249c7978e271c2198be492fb0b641648b248d3f1a7c73d494580da2aac34cc9050d5a2f72196c763120a1bd427341bb92fa25fa036caab0bae01b4615825d1a360974555863f120a01b436286f514ce0c2c0dd8a6904ba0a1c00a832d047207cc6bd8a630612465434c84e30816297234cc62f25921a644a24c5387123e0a0ddcaab0c7e01b412e830903762972615d307096527b62f689848377174448285cb0ec61b1406286670376355233fc67f1bb5262e2f689ec9303262c5b548d391a6260260bd2210689304e0e28c2a96cf2de416e8c12955701a412e84b5260e22f234cc69914d5299e248806894932d9c2508da0891709548ed406980d23a0c03483d304ba095445e8a95047a2f446b5406992d2175c2e885cb091647ac00c837d00d11f866078d1a80d3122c03689690bae17448f58049005e00743b489050c5e097430581b51866346c52d8287195a17942b293db108e01a469584cd930a314a245c48b12d2172c2eb806d04aa09748ed88a718b21a8ca328a4d053e4fa2245c9690bae01b43b4825d0c1606d46198a5b18b201a452e437d84aa0872034c7690a6e13cc1be860b037218fc2e585d10bae241403484cd195a39649f4437d8ed2182c0dc81b7036a18fc2e885d7120a1a841a6837d091617dc3ed959689171bc416a87e1091526162be948324451276558849d157125a612e89659b560b644b1c2df1725117e22b845e9097113c240467d85b2370223fc01d27b506665338a4882c300641c1406d8332097412a81612a8e17442e5835108fe19f462c91db070601b46fb467d8332058412e8d3288ff08f452e4161833218fc320825d04aa18bc0b0867708fe172c33e884b18b2296c52686a328ca0a84369484b801e172c2e88677120a18bc8ed84cd0dea1b4c5a1844f1cb20964607891f050e296c2f289651efe480a33ec62f04aa0974320819902c219dc23f863f120a19f48ed84cd0dea1b4c5a18c0f082119f662c89e72b3e071c1bec5cb0ba218fc320890506fa212a266c5cb120a) (q (ReplayFast.packedGroup 6 0x4412556c63522812a2e9ad913293f34fe489848e58ae217149a2922a8903161436588e509011ace06285f127121aca4e5d30723b609aa4c9c06904c51a06388870b0d020d642ed48e58e221c2c2278e6682c30d441a9855502c122562c38ce490af2ff45f48bff139619c454d46af88f2027a343c72b0e3119ce01d94431db519564728dd88c5b160414b8db90405159e31a839f182d0f4e3008350870b0e141e944f984be024a1e9c4a906de215c74c8426816b02fc91480b50f390e161b7872f0e7a12a494e437b870a0f4a181ce4d080a49840624029860600a41e09001175a0dec048804504be3b34ab94487a7b6346a181c02904a636520ccccb1084d00a60148199039b096caa34199860600a40cc80ef2aea07342438bf68913097c16c94d0890f374c149876714b9073601481cd0d4613e20e6c253266a066418180ef2aea00a40e693f904be1b4c3ad876714ba079c159828704ee0c242b386ef091234cc16c84868acf38441c38ad28607094c2c2802904be159caa386550bb60c0c6a7456d94ba08f45fb45678d8200a499a825b14ba079c14f82b289f3096c52e4361938a0acc32d82d4867f096c45e419984be0f2401481990bc2094c99a825b0d8a0cfc18482f914ba0acc132836089133884689448784be29e45bd8ad5112a2de21b0cc1d16e90cfe014820184b6079e5788a7905a2293a0ccc25f0792178436686c50d96411401480ed0332109ca758745184a0c2c71584cb09ea12cc9e789368333097c1e485e11c221024a6d825b04a64cd431681990a361bb418582830fc1066612d8c950053097c0cc80290792178436586cd03ce4fe42028c81067d079e014825f079217843628e11208a06649fc8e4d11fe3424259848f038e146c1298ec080534fe4202802903c7096c4b240298332078c014833f19f6079c33980ef04be55d42ea85cf04020fbc4998e050baa121a100c0ef2aea06640f1833f010e00a404483870ce60d849fc80ed1b7a264c016813d029e098408692bb01ae246c10040298ace00a41fe44878a0e1e14387433f84be0cfa0f1ccfb03c615b41f684cb011a122427c84868adb4fe420241e3a7f2101412d81e289f3097c2f08d2905561aba0f1c3eb0d0e33ec27c86730332097c129862d1c0e27e40778253266a19cc0768cfb09a2027c1f6868709f213cc0f3836103324fe412f89450822246c0fd856d0112078cab58c91217a2754a9b49f999f613cc7014945854a339a357c0890d5d1a1e67d93f9099e10120f3c25b03ce0d84339819927f203bc07683090d0e094c99a468784be094c18782fb0d0e251472787e18fc2180a4a2c25f08120e1c4a28d1b260e380a4a2c25f12362e044b3491b84be319c5d4478583525152339c73317c24f74682800f0ca2071c18e8e3886c34fe41b087850e6619cc0078d0527ba19442cd8a8a8ce701141e494db0ce51e1607780ed01fe0d840228673861204aa19fd0451c220ff2100cadd0402246caa2833f100e204440687710fd2210c3cd888b128a19cc83c907b20ea1e14838467393f219cc3f1909493f3424c8448fd705520014a2646738c961af433949459ae2420c8598c972195246e48d894521de443c85482232505246e48d910d2ad63fe494190a292371af448d89f91fee3fcc5568fec93f314ac623809b0c96442a48dc6bd211a4284556909c840308048b491610d7a3042100d54521b643447ef90990c9a1af41004361a7f203bc076891b06c2066c205491b863a0c8468d459b8de6102a0ccc0ed04be4f1c2138deb266a166c31189f9011206642c29455123632e64828ca692371cf4491893680832fbc0204199a78e4cd407684270e7a022449180ef010e246c1e4874504be32e4155802d01fe0a940cc49f9a7f203b412f85e129d64f1c99a95131d9627e47688ece9da74b246d94ed185a23892767c25b15ea0b4c53e49f9981e099420584e307aa0c2c139825b061230744fc4a75959229d45a98a00983b30747678b5305b229ca767c2d913fd307616c8aba96a7307474049f996a62e5450989f917193b2e765804501da109c12f94a11d9b161420494db27b624da765d3f901da109c205825f294216142048745278e03bc0488061042206442df81a1126f096c68d48af926e22bc9874c9983ba076c5bc4971a30242f4803897123312c363e7888b0ce64ff4325913695c70b141688ae2955b11ac64c4a59955a54821bcc379091904fe09f8a5896172c2c21b8b0c8b3346cc8668599202d30ee80590c11876468a762c5a32a4933161cd8ffe88f311e46664c418b26084a058c0b10b8d274669493828d0f1a1c4e486c713a12576283895d0a192f7e2be931b2a411d6636a8b310d1918a63148382892715f45ef41e3956a2a9453e8a4715622a340f18759092530ee4b891829833088c1794add987649ea063c94f17ce2b746208c19187e331430980c69d8716240514ec1a79a528257ccaf925922c8275fc827091d3af60cb940d18b13aee11190ec97bf2f7c86b857921b12f7e2bb85730ae2436a161c5790585287621b91968c6318c49894a15a66a2f7a4d5c9af136213944db496f942a2872140c9ab22fa10f44b7427d84fa0a02094c18f02510dce00c802306e53ae65d287351c753ab61058f9a9d233a44acf41c983920882293c6bf0a4d038e0ec80e28b5b) (ReplayFast.packedGroup 6 0x100637d8dd887df08e4103813325e201a21f6ce130c2d08b611687d51d190dd61838b1e867f00f42094279a45a0274a1042618d8a34aa094c107025105ce14e833e82e300eca26416f844e3cda0a7c03b284e5482097c03b044e31c2063c9ff02462942016c25b005902260e89480805b00b44b240878616180a016c02d03f207ec01288fb181e34da016c12f0612031c01482790daa04bc33d830b1c5e4a8c0778089010e24ec07683870a0e1434016885b07fe38ec7488ccc805b38bc185850702e2027c2868aa10d1e138c951895d005a15ac709816f1c060c2c5349195050e1b54334825f0b3638dc4b340c784f200a41298089010e24ec06383cb0816476c2b690fd1535031e044827900522a84076885b084e03bc0438e2f04a624ec0638261029e2b0c10c825f01ae380c87e8e372abd031e0448279005204bc5dc8813080e2a84076885b084e021c49d83090daa19ec185828704a6097c06b802d012e0fb41f7846512660b541ba86d70b5a081c0638e030b3104be13c80ef0112021c0768d1b029e00b4244812f02d200a455084010daa16249518d1b19d20c440b98cac891300a413c92a31542346c044808701de03b40a78ce904a61a8c36a893b005a176417d895c84f303bc0448087127603b40148491077e0f1413c840109c6346c0a7802d025e1a8c129848912ba0bec2ec8d5b084e246c7698af48bb31d2ca24946489131c5c71444018816079a13cc4ad078a0efc24880ef04a60224043893b01da00a418582f906122bcc24484e30a1a25742838405005a384c1f58401043229a42ec82d5194e09e47168ca88bb3465412f85ad18d2326c30686690b36298c53292c90eaa4ecc53587211185166e4be82d90dc24ecc599448988162a6c52e82771be612245fd427784ee1a9a281c4892a9911c63b38c2085b74a8c5508cde81674bcc3e887990f9247f401d85eb013a0f8c98f80b3097a11c2036c06d102503060608cd305b6148219fc10903f6214c0ca8828815b304c37b82b6814f4214056910701ae029c81d82950a0644640148f5f045e0cfc1c383b92222014ca70433f8a06446419f90dd015a441c12f88948a07029c81d80ad220e0cfc86e8577046224bc3e587750a0605447af450380c6011c42d809122220e1c1e2859128fe445a053c33f21ba035c2819119014e3d7c2ec82870b351766056910702ae445c024833f21ba035c6f693c3012a47ec083810503ca0b2c8818cdd0512238c88885ab076e531a053c0ad220e012419f90dd03f237b403180ef01da03fc01680a70255166e471854d2221140e0569107067e437412f80290b0e4bc42d08f5f19ca176c88b822f07722e6c72f8070815b0cfc86e825f1bda0cf42c18fe9222a17644df88110fa6140c7af80ad223234fc569822f10e624f4aa6903b0b364472056c5031ebe44547f485830bb226fc40887d301ae08cc4ab9275050e002c056817b0246025481d4503a22a3fa42c185d9137e20443e98029223203b40778ded046221cc468903b050e140a2ecc3a1073e3d7c0149118867f0cfc0149119044e2fa4883950522290cfe7af803500a2035c1128207222a1e3c88c85d9010a1e1c8ec825f11de44742c28bfd0bb6163410982a7067d2ff688a878f2232081c477911d0d96055c88b45d984be0e1c1d083ab072a441c88b91110b0e167c2ec86cb11de44723c7c225006a014406b85930aee0eb4a9380850f0e1e3c8ec88971d1a0b042e34be980524464113911510b644447f48f3722352b4e0148889019a07ac73049f980760a5c118862d0a964c7a477c0d7052e160486e952713f223bc88c49f981ae43740ab9117052e054481d92f1220e31ec88a493d8b0200d414b822f040523be1d6911488df426c49e90e7228227e48a1846f1ed20eb40288ff101c223ba237cad313f2450c8a0846f073e0e4c898886b226511be84d8be9127a439c4fc91430b26426c11385772282451431a846e97d300ec7f84ad393f2450c8a08ad3226624f4873909b044e3fc479b914495a72fa4569913097d3426c8a089f9228624f487382272a092b4e8a089f922862b4c1d6885b1ed12b4e42d909b01ae24f487389f9228654d47b449f993f22b4c8994afb81c234f24fcc93d21ce27e47b480512136089401a9141072a2bec04287890f964514a908ff095f727e47b48afb22812b4e49e90e713f23da484d822522822b4c89883a12a352b4e5698be18b0e2a2e1dc80a293f327e449e90e72136088c569802921362a2ca8d4b8180520f049ad4a8b808a45041c3838915152b4e5698b811ed200a45d6c3c101252e060a89046823b0cc401f81f1013a2a4c3c887990ede1f4408e4afb81c23fc2569d13315a644c482393f902a23da2569d1410712426c49e8e3d21cd2ab6029838f2ba124f65568f691fe224f457d9142927b426c5568f69127a11b43e4914523ee2b4c7f84aada28a24f41298063220a08fc045909b008a3fc48238295251124f65c09143127a2ab48a2493d9702450c84d82310aee476c7f891331db61f2c3ba947d072645021cdc577046611b41cd8cbc879b0f3449e4b819fe24cd47b48afba13645142be8afb265e476c0269133045e45040708395248d2bee8a2823f220a2bec8a04af18f3248e256ac0e125163ec4ae84485a4ea002c2424133805204ca569c23f1bfe)))) (q (q (ReplayFast.packedGroup 6 0x26444cf820915aa35b20e3c2951909066e00a87450e66066c1dc83bb28f5066e3a280150e6608340cd83c328f5066e106819b038e1d04007848d07a21f74a3b420d802a0f1c6a9802d2919066e39980150372182c1e187450c860f14a3b40b187fe0a1200ac19b0162368c00a820d1aae525470f82891921083600a80b10336368c6dd8efb292e387c1478c908163066c49f82390b2600542ba832106460c7496a8de1172e346c716820d007a02c4432953f0f960e7c3ba85c30c5e098c06b8598816302c46458015050e083401e82390b26149c007857505460a7c6918d7305520f6c1098d7f071a1e02109c3bf042612da1edc2390b26005435883db073e362a109c46908ee36442f386530fda3232106c2390b260054a47820d19aa010c43287c91a3a33848ec82a904250f6e2ba939a816300540cd82390162523c1068d111a3a33841d383da81631d1c06b8015033602c41f7474780e61d1a1f7c3ef047102c611c893f002a0c8418e92d501611d1e11c820706460c744c940b180a200dc2ba8593074e02c22cccd8b250637c21f7cda315f63aa211bc25f00d2175c049419b802a16642c18043046e0fbc3c48d7b23821f3c44587d1101e1f243f487471ce6525400a8239041a347463f8ce11bea0a4432687e318ee003c4668cff19da342ca07819b10791e26191831d0052098a3a3c0150b3208e468b8cc315f63ac21f7c0150b32160c11b823904be0fbc00787471a2e3ac4700809b15f60e742018cc32a8a05ec14392ec8e8f08dc1f7800f0b32005411c87470bda37c41ce8e3c8e8f0054317859900861d1c4ab8387132d1d1e11c820700d116662cc8015046e335401e8323063a00a4022813304c62e044ea862f1ada36a42f689568b3335ec11b801519aa2bfc6458d6d0b32026c2bf87471b15166601e8239063e322c6b68daf00a2026ca268b430f221e4c6b987890b32055c5568d91001e35fc32c92b4846f005411c823700822bcca46862f16222cb45818b131a592cb600a82391aba2c4e111861496072c0c11c4b11802a35b44c58da8960717b411184d295ff3a2c6c54af3805249aa4a6c94d1cc12bbe2d08e6c8d4f07e43cb86210d4e364a569c47728e92b168ed8e1a95870a349fe4aa980c6392401692ce950b12b41e84a6b904e367a534c0e10155299615391ca92f307640ee8978947715ec19f408b805a022a3c7d1db265e0f3a019c78f204a00cc7a0421398ca003410942859b9e204c00d801d0509275e14f94488eff15f43bf94be8b6314342d8870e8eff1f3c44587d10536192c3bf84728b330ccc2cc42f18e760bc2241c1b5090527160168a848f87161c68146eb8ebe1baa354c0670f850de6354837880830cf402049bf805a36024cbc0290125112e71a850c86c70d8c22546938d26229a4bec585162525764e28eaa92af15ec60b49559c722592331c387132d0bc633182f08f07167c3c14483838a120a49dc4ad1cbd0fae27e8de686370cd4ad2424785aa0fac6cd413590ea49b4440831b0f4a091c09a937091ab27cc6e946eb8dd653f2284cb0315fe23542198508923701248ea48ef92aa23bc6a48d4a91df35a485548e388622cb20c0c02d04be096c0c08b62912f2ee48f5418184be00b40c082d92a950606016825f04b62d8c16c81812a66097c562418184be10dc0c047a381d21e8c611478f806a00fc793474f8bd63c1cad391fd0876489a390cb6b087a2db2359c76704c5159e75d90a4890b12148608575213d12162bb858322ad05be82f90310ace3ccc0b7904b0f1e12122b3d06d02de412c2bd872120d640c402188e30acd1216117951a872747641668e8c844f0e9c2ba848482df0e4c0b787211e66089c1dc905100a60f0c833905f20622aa43598fca872705bc390874e844f417c0b785870726089c7289050844f225c0b787211e66161c1c98229044d225e0b787211e663f2c1ca805315aa40fa113cce5207105be7e5906d20be41ac44b8f332062011c47782272072018c51d809120ce0eec0b7905091df41ac82f86352062134c471c5ed207d23462bb882b23fa1f4c44c84670b7a48b244bd06d20d63f2c818823308da1f2c3ba905f10e70eb400347d58af635f21c9d03f20da17b43ea83931e6618bc5f690308fab0e4c3a7cf33045e40c21c9d0310e4241ac3a7806320720194828862f0faa0e4c82f47d5844e15dc25388970fa63b6c7e5474f84be1d3c82887d5008e022a3a7cfcb10e640c4390906b11a20e1c3a7905e91a3097c4688c6320952346439905f0f1e546c81848738e4241ac8188227091640e23ead0312096010c390906b0aee18bc3ea8aef29e51f568188721046241aa0b7c35b092216bc0b783d1207200b402392c68f1f0e841cf8f330e4241aa3a7c5771db61f2c3ba906d000f15dc31a800709a51c868188029175a1c8420693f92096160c021905f20a24f1c1c49335068a37ec81c4721a0be4fe4825900120a20e242c18043068a201c408880b0ee21e6c44e906d0e4240e46ed906d2096160c82f8fcb207e48ac21a81708e434fe482580430b060d1440391f7266a08fc81f8dff1f951b5e144846e8d6703841d592468c2f12acacf45d99e1e331480545ad8dbe13943a7459b93ae10bc21c8b108ad715ac75f459983ee518a2b6c145056112263b186d288271cb439a873d0d65) (ReplayFast.packedGroup 6 0x16640b6890501261d0c12e85988e871d0caa38a5d0d4656a23a1d54703ce55e46a88da50d5a17c22ccc16d09730c14131445b812605b612d816d0612079a0c9d51516f505b622d816d005a00a412f819309ee2dbc2de8599260e1d0c56384b918ae28723a1c02d096e56222ccc16d005a064c5b7825f09ee16f40148e23008e102c27f8ac70976312450e419382da00b422d86a31c1e011c2cc802908160c240c993070966210487e4193805a29343518e0f008e03b40148193029224e425988548b331d94a1e416d82da096c22dc30915c105b612d884b04a6476c1848c2d0d46166422d80fb038a0674663816c88b7212c1298309185a1a8c22d859917b20bec0f2825f10e61d0c5de86a9181608d42aa875909c613fc2488af725920b4c4598af890e707942b086a901e116660f2825f0b42253457786a921e226fc204445b84a6212c0f2845b1112253222dc2fb061230b4351884b04a6476c6c081c5019e0ad411a921707b651643b98a4c82db05b411e88411a1d029e04d809d014d05b60f284b3168a4f3c22d816d0b31212e1848c4d1859210616c8a488bb7161436585da9053097c16c8b348ee734541af95568ebf1aeca2b811484cf26944d189e913ca13ac13347478e8e291c1698301159d1d1e56b82d9148d1226204869d09111c661de83c304720f24034469580ca0342343c611154911064e8863f13a208963ae822486ab1a542ef421792861d7c27e821706aa1a1c3af84410d2b1c341ac43558616085c1aa890509fa1d7c34a8bdb23d6006c00e814128ea250c20989cd0bee14f40d9812d07fa24843a346e98afa4c6c8e0469589fa085c3af83550a6e14f40da81ed120a104c345865b056a2ba2343c3c30a6d085e18581ed042e2f6c301421783da29341aa9341120a13f40f6875f070e1a1c8f5801d0e32309434a86e90dda139c3b99579270206d49f0821704c51dce2d08e7085d30574174468786aa241427e875f0e321a546c7868727f2167c3b9853725e24d4a3b9c1ed0ee51a1e27e875f0e321ba41aa81ed120a326c57443558b120c2c2c3875f09fa1a1c0f68602831b350c0c683551a991fb655b8a7d19822a323eecc1921e5159e6b185668fab1f54111823121ed1f5675b90768f571eac111823121fd16c62d8822304623f9a3d5d0d7045642022d8cfdd04563f32007c00f0b61104e00784128f27003c74f406d801e01b2009c00f00250c0e00783028903003c2404681801e1a0216dc00f05b518a6007862888f3003c23c4789801e33c20c8c00f03211e0e00788408f03003c5e34747801e30aa22fc00f08bd1d16007884a8907003c2414743801e393a225c00f08951d060078e2a821b003c0864193801e064a2fbc00f0bed1cee0078cde8297003c0a54733801e3282387c00f0e1d0e0600783808e2b003c38a46af801e322232fc00f0cbd181e00786068be3003c2f8453b801e14ea28fc00f0a3d1476007851c8a37003c28d4519801e1462273c00f09cd115e0078456889f003c22745f3801e2f8a065c00f01950d6600783588683003c1a04319801e0c62186c00f06190b2e00782ca849b003c1264211801e084209ec00f027903fe00780fe818b003c062409f801e027a2e1c24b2ab1126e4f3849b186d166600786ae8b2f095499a455392fe29dc2178a7a8857154c21589808aa7260421c8d308a830a844144527929e2f9c2f98c4483af13ac0eb8e7d24d24d62281d2b3001e524422b43ef83b24d221edc25f0a050cb675394d28647468469386bb23390c862a08ddc863f003c31f832c863b2b8c2cb42eb8c222dca0d2c07f034909ee00e827b17490a3e74d8abc850b309c4ce42398c3e4f1c73a422d90e64d84a904225801e3632109c703294d083601e87d48413161c2cf83b90bb907f62c3881283971fc46cb82a4838f187c3c18bd68383012420541b98c9603e4a5c419d805a544200ac5930459003e00780150e8a1ccc3a08de105d651ea0cdc92f0f9e222c14a86bb0e06151208ec7cf111611ca081c035044a0ebc638405d8146156495a400f841a49ac106801504120a3c142805d001e31fc661810307fe32940e38414820700540cd9436801f01740cd80150426003c00a858703361d140e587db020634d4676410383961d1414787db001e33cc1048239044a066c1ca8102801f082408e857d04720894028805d041a0a148dd828f002a161c0cd874503960384a90800f248e154c1ff839523d61f6c6838e56823b345c11c8209044a014402e8285051e0054070800f07fe357408e8e8e801f0a3c0cd8015287226e41d5800e80bb00540cd9437291a0c7c14784070c5e06e414281c1033a1ccc29e820d041246ec482819b002a1cec3a281cb063a35ec469842707ce167c02e831b06220a1c6538aab03fa25143e894350f560c844f68ec91dda345c3a18d5c86430544696428f84120c8c18e8eb104c618bc1428239041a32ac1128cf92a421f3444e80350afa066c00a828f286e00541ff922d1cf10a3e67c95210fa21e646a28df0850b066c33b801484270ffca1b4209841a08246c5420da7f20052104c1cb0e8a08243ed80150b0e066c11c81b90382028ca1b8cd515fe322c6b68d2323760ffc028946b033a367446b89de841300542c3819b04720c8419193f923d6335457f8c8b003201443fc8d7f072a)) (q (ReplayFast.packedGroup 6 0x3e1c37d841b083a1e0c3c045439e860eb486345418a82404483091a91f3e46bc070829b058515061d686351f3a0aec7d1453b852e1b5a28bc1e10f450bfe17f922a87431b042fb80ea872b0e541d08c528a2b03842be8edb248e1f440058af084370c2410d847f84ba180a10dc63f0c8224142e585d108fe1bd418482550a2a086c18fc63f120a1bd4320853b1cc60c7a28ac25d04aa519468d45139d66298a23fc25f0bae024c2e886410e6a1a8c34e86c104ba095468d8d6f00d247ac33b847e8a231c2c38880c4816b04e40ec807f016914262c9875e81a71f6c0698bc88a03252428d40b5885e02d2278c463260e494a277c22b21050e2617985670faa08c41c487dc839f1ae401f829b160a37243e7854911161e9a0c8c5610cae073c110412d89ba04b43a58666815f017c0308190814f035c05380ae83274ce40c9421b84361a4c69044cb8d4635ba260d4130da90e661cc8f0f07223c2a1ccc3ab07323ffa254c57d160a1c0c958448d851230321cad15b229a0e547ba44819f321c0c7cb44598b3614221a3c2890b9219b2112c2250d1109fe2bf834683f70a7c18381e703f61c5c20541fb853e1c5c32d81fb0b120bf4141827f17760074013868b23be1164203446199fa25d222ec6a30c0d0d662c283590bb91166389870d0716248470e4453920a1e5a228d1df003a51d209ac23f01aa1892001c00302690f7e0018630871b000c8ff4137800604da1bbc0030ad10d0e00188c28627000c9d342a180061efa137c0030f7906c600181b0841f000c3d241af800622120d1c7130e1a031208fcc831749044e395873a821f2f3459c8bd281d7161422782d480ef167c4fb835680570edc9a640178b1a087a001c01712221144015800301d6243c089810f03461d240fd91c70212196c15086a3023e01dc49286c70bee06ba0d1c10f1222243c03b890f08a200ac00180eb002e2444a58890b08b221244068e72821f005c487857b01d600ac0018911007a11441a184f1100e243442181a30e92116408741af8d8e272472e83590669068e4878911002e00f41a1880723ee00ac001845116860b8ca0e8838823f0e9c9ca8926822703ac228802b150e000a087d4b1121503ae4878017123200ac001891108a2144c2888e73101a21b4277817b1dfd00ae4888017007a144c288890f0056246440a88b48057005c487857b08a203ac48586591222145c289802b124a043c47a811311e20e8c410890d0626517c265845d06de2f2a089c90f0056249408788f508a203ac4858911002e15ec32c833d0a2a144456984770226517c330890d080a13c460283870a6614d4399410f9222005c01e838d0eb100ae228858501d6242c4888017121e15ec32c85170a262084486831328be132c015810f08ba2fe41f38913104e0b54240859f091903ae488801708a621244068e73121d005e4888451002e0e1c4948ec3023e068c00189252826249c48a8233035e24641ff80ea835f060c289851109de21c43e99521121d068e22889290b12083c00b411f88a224a42c48017070e244408f835108a23b0c1ff80031232243c0c181af0bc218bc0d141af88a21b2c0aa88f08347144c28884ef08a21624434886d1086227c229854312161bec6e6411f802e2444075c90f00ef243448a85171e0e47f444c882b0fa61e6c39381a3035e1c7c2be952115264dbc9164017898224442288929000603ac00b8919030601dc42389111232060c03b84510a2e144c28a811f04de28bc51684a902e909be4888919030614541c28a28823f060c2888a3680ef11442c485170a26145428880770696047c51888f3148228fc1f2837710dd047e28b851514560e1451940778a2e144c2888a1f144a324c5114017800600e4228851704de0ffc486890f066202741ef882b0f361f4c2309413122a249c0f892f32a422d24ad3811f00ee005a230c5170a22118460d83ff08a2162442e836f08422304482865912251186289851509e627ac1c28c3484df114400191df04de011c23088f081d70c2407588f104df1144a02892702a2000a075c003092203ac48c826f08c3054c493426f88a2162428b85130a2a1444023826f23be562427d85011852313c59d846081d705ec2a0892727f2249407588690ca503ae2288771178203ac47a454182a6000a260c91108a213044948ec31bc60edc493815711e1130647a845112524bbc26089251782206440b884910da20941ef890d07fe2464151854102f6194a2a0c04908a2144c2a044c188a24bbc024851327f2249c2608819102e2124436882507be24341ff89190546194c0bd85419236150448594ab0e91194e289851109dd1166329810108b121061d185750689130628b85152bb511464888903121e114426089188e87060ca5f829b17e501761db805c89832114436889f291620e2228c903121e24542608929007a15e41a388110fa62104486845112164bcc14887428983114448580b1121a245428b8f0710561f4c3cd8451121600eca5f92f31692218c001445199962464228884d0fa62454a5f92f30982000a431c28702f6246a425c6bb13f11d663ac8342908321044884815901a060c40a4841925215fc410c3df10423b1a3acd23717811d0e43187488b3312ac5a642f18e6a0bc415a445b88b616640b684b90bae0c141848cbe8b33) (q (ReplayFast.packedGroup 6 0x7459483732a22094c10c8bd513ae03ea1b9c9cf03d34f1c48e40f18226001c18d8025078a3d642078d5b0e562f7407889cf06e64f1c359873a81e3356c08983c5000e0c6c7ac840f083e0fa42aa86a901e207a41ed43e99ab6103c0898007083e1cac1e2831b1eb2204c00c873b0ece0f6a18dc40f025a044c480831b1ab62f746f4841f2a990c6e2c4867b165237a470c954c8403157c2fb8d40825b044c23484c10402001c1e284ad095e0c6c44483e9083e53ac5ec873d0e5e356c2c491df08a2006c00f87411242143409643e984be2c1c169954c86370c6c0898201095e12b41e284c108d235443b188dd17ba55e46d28be523be1144282801b1c8e136465d8d550a410c6e0898201095e126423442018982044c36a85890636080216dc9a1167a10f459f42018402130436a811307a22a845ee83e908d215046878f5900de396c16d876517ed15066f4877703cd13060f381130bae11a43bb825b093337a4169899488d3044c2078bbf07860cb4a22840f8226103c1e28047196d103e11a8a9a87d32cec6cc8450831b2efc1e1832c822750dc1f4863d07d2211c6ad818d2af6001c248835106be0d4c2ac8019003a2ebc08987670ec6103c5fd442197522c22207c40f0641044e3958d5b092257241c592b308d230bc0898f59149e4fac689418d87d212ac1a9801d06a215649599437108e1d9436886a31ab60d7c9c7957b000e1ac4210818d08d24f6c5844469850e09f4847418da7b609f40c68afc884342b486394b71e850fa6a1b83e8881f107c52243e9908e1b5218dc85b0c0109a62c0857d234d07962ba81e482eb2db421c8ba282d313a45fc414b949622bc52141318eca1c02068c0d1008600ec7fa40d19aee427a03bcdcb107a2f12020c3b900ed00be04a830f04d1002601791bb0082150400485c9280a0f14068835307fe4fe46ad813111be21ac2104131a37601042a080090b9203449fc94051ab62f74395802f078a47ac2ac8ea106ce12ac2998535071604c40b482a503420844076814a82d350143958d5b071624da098d1bb00821504004881d0b9103460208541237600242e483c5280a00bc9ec93f90c7a15542ab85590aba356c395831b02623a842038bdd01a20f941b384ab0eca4c1429e8e7b25664eb2068d3d90aba155c31e83c502d21d94982886b243a39ec06883fc82d3149c1b3816900461a520b4c3e902d239ea098c131007e00ec7e341319fb600e481540098082150424891bb02ea0f1c36a8589026215241dd85430b223a84482838700021ac42cd84990ae218d400486590b822ca4447877106da11a420780b1204600e47e9440fab3a30e20bac491008215048dd84c1008215049fc91ba826301042a091bb27f204c424880410a8213048dd4131807e00ec24880410a8246ec00086b1070e00b41dd83c7120a3a847de86d51f9216442c482310aee171c447877106da47c4234846b081a103c7e18fbf0cb2560c0588175165204c224cc0010a9215a42cd854308d615c431a859109320db22e4cfc5007e34922cfc41f0301166e7ef8039205d15a681380391fad152681680391fb9150e7e88039204115065f78fcf0072407a28ac6210c3a187c6d694ca8a0b477c59d8847003612bca658d66884f4cbcaa0864288372a7416c8b78877b1a8c49143ad897a4ffa1d1c01d0a3d0e563a888cb183d0e0e8ed9553084d0d9e0c089ba863316446f742ef8dee2572116c0630115047608e8b04801b1fa48ec82a90456148c0068c4083f70a7c32d81fb0d1903f6018876f0f2203f2102c581052e1af456f893c81c30a5c35d93368123167c070408b811602420f2c3a310b24e64420410f821e26f45e68b651d262f3a0c7cb4512da4c1a0b0cc331a3503861de9176813f063c0ca809e81570e54a7c4011a85a2c12007c0c505de139a003d439076e0584003863d06be32d48d68011001e187cabc831880233e84809955501c24642007c161040a001c00883b706be46c4a1c91ad0c7a3e84abd9063219234bc3e88799202632d41a9802f2256026c0f280d7015605ec00788890a0a18ac76241e5948a4642008d439076e55ec0b08007040a079411691b1235a00449c78fa08023432411990c90b02404c01d906303060a6c5828c6b0fa200443cc8a69232108b61db835e83cb058400383b706be46aa0b0c3b708ee0582003c3b7271e0edc003835f06a215541a98019070611dc85d8205076e001c1af9439196a10341a8855506a600641c18477232611ec8bb801b2af646ec802822d22fe0d9c20d81e50f060eb20f2d00503ca46321d6c70f0f0108b6783882b175e1f4c46894bf20c1079682a90bb0e86464a070c3ad01c226e20b4c1e502d1001e1db820506a20d4c1af957b287218f48dd85550ade00641c184770a8208b42b48006845b3f5c7a190c701c218d45db825f1371001e28a822d1e2254849b08006845b18d411690151f8634bc14d87cb0eea17142a38f7e8a2b404428a8f9e8a830edc1a9801906a215541c184772af618f48dd943906be08142a185690a9215022b4c569046618d4794829513da3d8a2b4d01120c23e7c8d780e1053614ac04d91288a930edc1af94390c7a0d4c00c83510aaa0e0c23b854308f645dc65a801b0ade55ec8dd854920223e7c70691288a9310341d686351e223ca414a874f164a) (ReplayFast.packedGroup 6 0x2adc16c830117211206ad1874688f3030c0d8447186de0f94437440d840e099460743e98e361c8c31d43d387a6098c997954111b507de0f881f721210f268128fc120b6547481e438b870e12dc5e894de870719ac063816e86e70194314436386c6097c710437185922b9a1b3c1d112f10cae54d82d316120c0454d82d916e90ca62eb869885eb10d491442f389023e4a16dcdf7010601fc4c3421989561ada0f4d2d9114e1d8c13b84530715043610c8067070501b611886b50b1e372202fc99707820f2402f927f0052098c9e380730b5e01b455b8a99130656c453c406d80da018c045899707820f2402f927f0052098c9e3836705b20dc2036c9970792017c93f954724fe2634aba405f8052017c6f4806d05920b6a036c02900be29144e783c1278e098c6f493350792241403685d50d4611c41598c330cb639ba02fc367021a1614045806100c6017c619890509da1aaa02fc3670116018c030802901260e1c0998b8100e616bc02f959f17ee45b487a82f3153a2a7c4c184210dfa19fa02fc3670116017c014836b1bca04342c281331702241469484ed1cd21ea4a2a89d11be61a14402859d117a0fe4340876128ea3e02086c10d06ce0fa4045410d86e60d9c0998029021a098c0148479011637941b58063049e1cf43c289230ab24f6a086c02906ce04cc23c81e9081a0dcc152832b0652043417a847110ad0bd617a82a527d614642ac878488f306fc0db865e83d30dcc1b38b81005207a41b9830116e60a9413282f906120c2c5ad8a2716a62fd2210c0bf0c22145a1b9c029097e10821b3c02901260e1c0228bbf06ce231c0aa90252a360b4caa243678052024c1c38133177e454c85e951b05e70e1c9fc82d312cd095e8d3900f218a27d48c34215aa4211b48d141c38032008410a8922831b4b2453a40af870e345404980a581ae34541c384790386150c12f836704ae101420580a501de215427880250faa536c822818d0b8639342f88372814b215468a8387014a135c2688dbd09e217c4057837284af095c68a838704be11e40e183670a86035c42a82f307f2532c2fc84f10be20dcc1c4caa90fa90bce1798d15070e097c23c81c306ce035c1c4823105a630ea1c4cd15070e097c23c81c306ce035c27842579a2a0e1c82241c3870e345423c9045090e095c3b28533080a220c7268e1d03860e22299c48705b2096c5ba42579a2a15742a4838904ae2f0a243ca9b1a2a102c27988550a660e1c23c840529b641140578e4d11fe36f42b2825b0ad238742f8848689e30bcc2428c9f250632ba23ccd15070e558c20f86230c4e170c076885504b615a46ad8ca70712079c20f86270c46356c65387e10e5e13c468d8c51260a544c23c45698a9222f223cc4e31ab60cd43348ca708f2076c1688a53072a295a2aec855070e12dcaa3840508162a0c45e454984b634542a18549070e41142e1841f04a64ccc2af88ff2a8d152642a83871a71150e1c384bb10a915068ed82388a6f13cc29b4505808a022c3c9920a88eb1b5455c4393846200d42368c7107261f221a8d57b108e001c129825b28720d441a9863d0aaa155c2ac8019003a087428284750c060d4c00e83510ab218f41af9439108e001c358859925661a9223ac2a527b60be439893cf096e1d9423a450584be3d64710955517e113be9978dd5142913863658d4f0bb5136604f920a821304249e144c183ba14b49348db6850b0a146f9449989e61ada241d0c31faa421c85f90c51bfe4794a4543d384961c3a14cc53b20850a2e145829705310ae616b8ab8833b3a044309324827f097c55b84e3086e10c409f82b9151a096c0ce8aa516ee021a15cc07104b64b2453e413f89c6141c09f8a8d154a0f943b6413f8eaa096c8ca80710a5a21e4440885110060ae41f2813e85732abc53f89fc827f096c1e994eb12a20d6c4e2873d0e6e2224a8884e108c60ae498a813e88f3096c53e4469805a0f442a6845184b654444aa416182c2180a1bdc7db06f511267228ab8801b0a34006427b8bae265a013c02704f509f60e2827c887f19742414247920a091a207c17b1c290fc61c38ebc84fb06d423c400f84fa0abc0074299851a0a6480e43e98f2620f21efd0250462416a1e9c3e51a7d0c6e18d823109dd08ae1e982310456406a1e9d02d044640da145c16f051611ba1b9c2f31b0e55bc1188dbb22ad02be05792ae86c733ac544431b9abe436205ac98f155e02d455f40158ae20052126c2172a1905a6513816918010806108808a83fb19a4152412d8cd21d3409641b388920d8a096c5af025a0f7a0c6d045049904b634886ce81e3007c0dd406d85be178a00fc113025a01b42c38bbf07720f0c18580f103fa4bd400c801f031a173c2eb81b304a60c24997850d087e39ac54d41b3939e37a40cc8cb10d5224c45fb825881e3044c096806d0616173c1e183b92b3a1d94aba8acd120a06cc0da8617288a161c0fe850b003a199c078873d035251d41008e0881e304f41c580c50d3a4f6a036c12d022603c4257959d1d6a1d940a09575159a1b549518aa117721c141e9850b120a24cc03681b323be138400c83f113c503c62078113025a03c45508bb907a62f741dd831b04b615346268a5c86372a846f489cf1a1e24c45fb40f182260f14003840f025a0c6c7ac802501e216248ef867b0032))))) (q (q (q (ReplayFast.packedGroup 6 0xec14d9289297e1f3c44586691c6607040a286750c261d4c32486471a020e320e0d09f05364a240a681bf023605fc0be94bf0fa21e643e487e91c66070405e8170838306c43fa93e5059a148a0dfd09f297e00ecac241ada28e455c0578318835713dc56384371529069662191ea83470a746df4185876e2a320b5ce2705a60b4453e41498daa391414c8b1c81d7011441e808a81c702541c140d581c603546a780eb01aa39a2085c0210036022a075c6410c7e113c06a85850d0a038e06a830b0881035606e85850d8e1b0406a862f0bae18fc2e58905132e03ac08585e502d6038c1438009099a19e2071c0d502921b1c31f844f01c611f20a4c6c101aa175c4cb89050b0a1b1c31f85cb02160954075823702920a7c349416b9d862d0c0a441659692507c81d40d581aa000e12d800281ab035420841358bee101206ac6c101aa04d42e7858503f6519209ac58519ca303c14f858519ca177460786c706b225f4376874a81ab1b042c28165026a03546728c7d056d04d609a824b19a103560b285cf01aa037436081c302d6017c0c281a305664894354824b06f5068e2c281fa830b059400f816b8b9e0354360858502d60d2c0fd895c82d7173c20280d5847e035436086c70b0a0e842fb824b06c10596128841082b33c6c7828f25082a3cc20a4c06904aa2bba0a2c57d1ae904f60df81b710fe1372092c0bf0c22499499540dd8d96161409280dc826f0fcc5bf41258d9618fc320874506160892091cf6d02a24122090c6130ea618ea06ec5db28aa16740d184e0818f102c195406f860e0c2c2ac855703f2031c037830706162932063c6ef0c05021e35188a680df0e1c0438895070e265c1c380870bc21d6c18780c71272472c8ed81ad00de3184350873b060e1c3c10c8253061605240f782f0818f03740118387010e316418585e10d8a102417e80c705062bbc12993c7047e021c1eb86fb0cc64a9c9438d61045e195206ec387010e316418585e10d8a0f5c997823f278e0c1c06382530cc60f4c6b0840b045e293a063c0ab052e0f5a043c30b070e021c2d080dd0c7e09743ae82552666476c09092d90b0e3164453932f028a008c17e84e7056a4b340638cbe8243021c12a88a7120a117206ec90501ba4c2430d80e2818f13f4063410fa65e15040108e4c81770e1c27c4087920a0e1c31f80bb021e021c2e885cb129209ec48f8c3100d217ec1ff801e810f0974043410f8eba16141aa80e3920a252409e40dd866a4c22063c4b10e1d02ee2b085650ab21abca4e4015802a0c240018b8f1b6628dc0638b5d00062e3c24389e5262e1fec3f8830b18964f9413288010f721b843fe888d03be02ec27192dd254204640fe40bb80062e3c4f280c716ba28dc24393170ff61fc41858c4b26a220043dc832b27ca1b8414387fd111a20cc3d0815d0eae077c4ad895f120a038c09181210cd21a0c42781250e0e30fc2ff85fd0cce04dc1f28159030a03dc05d843b02d6043a05dc75713863bac07280b9017608ec06e87de82b3060c46c88a92512408a09bc4870eae0c544f2895b12be04da091c2a30e562fac978840a81c7038c24389e500062e3c0638b5d061628dc98b87fb0fe2312c9a893e504ca200419586e10ffa2234419875703be0c544ad895f120a0484334884f024a30fc2ff85fd024604de24a8c1b0c2214bc05f8f65035e026c327935e824719ec34183e51226137c99d85fb0be206f41bc8cb282434c5c0e587fa81c7000c5c789e5018e2d7451b8487262e0c2c40087b903be046496e852700062e3c19593b1107a2d1c0e08e12818f0be400acdb500070c04182826f03a20c141b382670006038c243801502462c5424b8531087a1d540639355097d00562438015092e01c41698b14802b10f4358853110f221d443b887b0f6249b4933879f02424dec5288ab1057e04e40ac807f04a21d1c3098e530dfa005445f4121834e06ac0ac80d90309000e0e8800301c72c641698ab48007099c0e8830506ce0bdc243843d0eaa000c5028a0d060e28f40908a2100fe4b4425082bf10f221d443d8a0b103e1fc43cf826b244a0d6c13283b307624f8c2d981a702ca0cfc0714121890e10f43aa89ff00fa04dc3d088ad034a108492e8120834b1d9c2d786d8826f03a491480bd024312045154003890e1a843b38121026e25041359225092212b44f982650a6221d43f881a502ba0ba436d8723018a18ac3a380bd000504de2438121026d06961838b5e826f0dd415f83071695048621e87550d6213ac73e887510ee22043f89267111a0694150815d0dc21ed496e87f703ae4f9459b92a1122e2b94090811b27fa04dc45880bb02750a8657582bf164d069673e88750fe225049128491095a09949f28aeb034a2d62133c1d1060a0d9c24389e512ee1d5415089e909d60c046398999062e278417b89a504ce13042488940862f13ac3aa849709820bdc4d242a186162664169898683a307443b381ed8e3a0caa0e8c30103da074458f82d3157507460e8826f940a0b4c4ff41d1890e1d340f6876703a209bc4cc8a5104a21d1c195959b16021344257853684df0b4c15f8487130e29840e882f704a229cc4e58747062e05745588613017a04e413782a10fca1fcc45f840d27c513462578c031121121e2438b1b05a62ada25fc2510e8d07b60f6832a890f) (ReplayFast.packedGroup 6 0x447c3e485ed06d1027e55483d0800b001435884910092027c1518a870d124db4a03855b0286194204fc0050d621244722858725a609540a3849c805f161c2ef400595522ae424881f9000a3b0c06a83d125460a8c3ec92ef00920254379802f278601dc3948407059610741fe40058922012436a81a917d61684acc83b912760014035c06b00ce017604f883c800b1cec3b28070800301b402680c300021244002805d21ee43ec35c847480bb017405986b9000a124406184748167001424880c31c8a0014862805d0166040c7cc40b3800a0174862900f025e0e5c42d9174811f1b54224405d8186468c00291a52182160408c9123201617b401d95210f921f443e691f70f322274a0e8dff2916090c91581710dd2507c8f181d325524b72015c5712185001615187d90b12012424880950de600bc04787291b8e29ac0384001809a01b406180490002001402e90f721f641dc2c494051d860a8c0158c9d1ea60e1c71890e1051202ca02ec005018603f40518ec30ade469486291a700920464893900f0bda4a0c01d952117be134c3e487d10c6647644218799283e05ec0e987bb2a2e11bc15494ab0672464c02e917481fb001402483c5076e04448628f410b120a8c3928c9d2176424408090ab065e01440f98fd501fa026c8434111800a0edc0618049022246948b8858905461c9464e918f091a44f2088c005078a0e1c08883931f31044600283b7078a01242c482a30e4a32740888f8f1ece12347bb41118b1201240028c9d0546164c1c380350222048c1608dee824700d42c993bd23b21f2423341118b2602ce47b88ab08260acc0884005818601248cb90f5217a466c76182a30fb232748c5913905120aa460685e722da1fac1dd91e11d1a3e42000c04d00020a7408440018cd2013403680c300021f6414c800503ee44f487090911fde44dc2b986bb0b2600ec199864b0c5a1d7c10187c90f8a17f489f40058cd2030c0a487d9051a048c35d80b3163a303c0028fe500760512091d0c121ee402c8c782a91c7d02ce14686bb163a303c83b8005851a14e2000c04d00da030c1438001218241dc84886bb0ae6003445893fc80030a1c06180b3000200ec7f28fef20160aa400287d7188102ce2c082870186080c3e58775024644f48708fef0e7e1aec1c380a32af6156489f884b0e0644ec1ff9135016613cc962814a82470a1c2c082030f92030c0918287018605162c082030f921fa48ec814521ee0aa43f18339231e01748b841458c9a160410187cf11163cfa091d197001a43d2061c58725e2030c151829d27f2048c87a8f91233644e485e893d05521f248ec8339151645b2091d3f902462f840a2414b8b022c34101414582ae3d4c7b38f771e823c3c154803b067209b46e24123a7f2055c7cc40c38b0e4bc406a80c304aa09443c2824f038a0582061c0d525e24fe497485af0092030c12f825b02e6049c55b829902962952061c095043612e2036c04d018601b41c4823480db4fe4978806d028a08fc0918f41052e35820a2d3f925e254bc036814502463d047c88f0f1ece1af470b4145a65e01ac2d086a9013e068a091c22f02ae42f2061c04d0186011c116804d01864fe43ea40c3818608fc11a80d51752048c1178d60824740940a88f408187013406193f900ae1f52061c04d018654ba090c153217901b611a80d500d9030e11a8587265e0064902832c80db43141178f9880af011c116404da21245640368f6d00ae013484f8ff5283a47dc3e492f3050e1412036cff5213e00d4026857d283a47dc3e4822f2381015e84f9049007e01342be829524461f248fb941d1fe901367fa82e30bda427c01d809b0242456c06a9157046254843e487d10f9e1f348fb87990fde227411d823f009a0a8c5a1912d0512015c192814d0d62100434440578546026c01d94031bb1013684f812122b603548ab82312a421f443cc803b283e01b4090915b213e026c06a9157046254843e887992092051438b82950bda1f248fb823b047e1f3444e87cf0fde47f43f4803b05c605ec0be817f06220a7c89680f705ce048c02682a903820b1c87485ab03590136896823f01aa455c84f8231068e09c48a8854f0c8a193c5958959009a015c06192250282353c11040c3ab06517c0df4057818644b484f834722a217b42be8e3321d2090c02b8377056210fc1594123a09244b407b909f052a03548ab8231029a1ac435f91531a9e07041a3827122a21914091827d26660ac459741c1855243a499981511ed905368ab909f04620b840d682a70552336c874406d8242456c84f809b01aa455c11895210fa21e6482481450e2e138c14a85ed0f9247dc11d803b04b609741808a57156e25ec37086130c664a8405e8343119201b43d083ee828b427c01d921f22a90486090912d029a412484f803b0afa0a5c91187cd113a522c37391548243427c148814d007615f491187cd113a522c0e087d10f320b94090818703a605c2090c03b0afa0a4491187cd113a1f443cc87c9251219342f687b30f6e49b445281210c0a184c8f1944d001a22fa090c57d24461f3c44581450cde1aec09041c1a13e00ec2be8e94837f0eb48a7414da13e0a6c944809b037e05fc0be94bf0f9e222c3e8803b03e238cc08d814d038222e415e85450a9e4f8c3bd84790fe9070684f857d0bda)) (q (ReplayFast.packedGroup 6 0x15c80590c114b2460a02bc01f012e013404d83ff00a20004750804701ae15c40538fd5216a0cc46d385eb1e2e1e6412d80ef00ae411442d808b13a638c405980610422058403587c0814f15c400f8097009a026c1ff805100023a84023806d08ce1f3444e80a71f82400c916825b01de015c822885b011638c4059806104220a540b08c0900d701ac6198645269a0682053c09700da00040268ea108ce1f443cc801f01360ffc053409b8052025c036800101ae026c0659009217e547489040cb80a2025c000804d008e035c0658fd5204a096c02b808b00c2058414382c3269a4312065c097000201b401480d70792025c000806d0052026c12f8ab700da0144000804d1d42119c3e8879901ae233c014804704b6015c822808b016601840cd816100d6403ca0288968137035c80590c1233a2b2c82d401f812e013412d801f2a8d025e04b8029067a014406b809b04b61f542428aa90a9a0f7c057896110221e6c6779545187902ce52d83bd1529026e60380d71faa430c04d9086812f035c0594053a2e6476c87c4051805a0e1c06b82530196025c19e806d019a014482e8f270afa1494923903500a6476c8264051819a025c19e806d005a032c0198253070e097c06b80fd04120edc8ed80ff01f21f443c6808500a2054c87a40ff805a094c07e91db012e0edc12f8209019a0cf403680cb00660e1c7ca8f911ea61afc63840fd819a025c19e806d005a032c019825b070e035c0a88f971e1e3ddc2be95210fa21f2c3cc87751e2e233c7c28f9307fe02c47c780fd1f3203548ef8f95003616442e386b101fe00b46639555128e0fdc27a94a481ff025c1ff825b0c060c2473f40fd805a3e5c2be829b107e047207cd1c1042a316a066c097005a032c01980d71faa3d0481280cd0f0e1e2c3ca8f17119e42d485f83ff016242ec19980f901fa42ac029813b210d03f68128f41000e0482066c02d1e820cf4036838701ae0214029815321560edc85e4097805a032c019838701ae0134024834510221e6c04b8c3d2049025e02683872a8a0a1c04b951a8197032c14380cd009201341c380d72a8a03ce7ea85ef210d032e01680cd0092013412995111112032c3c7952f005a0e1c06b951b1e82471483b40cb8196482a066c33d0001030e19e92790af615d406a91a2812f00b4036833d04a65444a9791db079e03542d0932f0d5213645d440138026096c04b83631a25025e009825b04be020c04b82d92a3d025e06b809681673c3c7cb8f610137026c4b540979e1e3e5c7a08f6101360b4c2954013998e004c12d80972aaa03340f595111112097c3c480af07161dcc1a98765003a140a009c25b04be17847088b9b128e0d44009405f830e062c0ad92388027004c05980c304be017ca8885af1932097c20d8a5d2a8e12840c98c332a2a34fc1758b7a8187097c02f80c28167004c12f805f0166030e0f580cd04be017c4448a5d2a8e253462640b384be547c16c8362813f299c21b8b3e8027004c64c80af04be027c0598b4116ce0a3c4f99515019e1f6c5bd8b7d0c1a127a059c013013e02bc06b80b3032e2a844e288df11aa299c18e84a1050e25c2059c013013e02bc2488d1312da1f5204fc0af04be54c4a8f8321019e1f6c31185a3013e356c65382d11615027e12f82dd277d004e0098425012f226caa3401383d602bc0478013015e27cc5a0408f83d655d4aa340139136004c664888880ef346c39e94650b4a1f82038c0711c825542035c5b90b7a2ae2024cadd01aa28d200bc6ff0d4603549f440058bd6164419785710f8a014c19791fd0ede11340b195d2800301340368001000a3b0c00b8677011d005e051855500921aa40359517107a025441b801680d701240ca83090a39005e1f6821e800b0134000806d000a01ac04b8077053a0a1c1db83c5070e081c024830906020be418594ef107a04ac41b80f3020a041c04f83d501660c8c061834901fa03fc08180170201040e68f90ab21823d0424190c300a61f9c3818778820309a40ff87cd113a04047ca82f31f2e212c787410184d2040410991a3199e22aa080cbb5224503fe7cc9175218a403c893832f00a600d46d040fd854e34342f280fd218a469c2378347232503f607e8f972186539c89f40fd89261c0c304889911461fa43e985230cda4242061c04910261b8c2aa8557278e0fec74b822081670ffc28684af2a8d027e024812b020a20dc41e94ef076e0f140fc809f01860d2417780fd0a0e14d41f580b301fd03f62798e9d1c76157c395856b0969030e0fc88130a1a142c2aa85350be63ae4059c2490441027e203832309b605a203bc06b076e01dc02481090fb202549e1872928b64ba40ca81050596027c25a88bb0a7a1cb45d28ae8813f4f3c247872d0e6a09240e440778212025c1db83c5095e012497487d903f21cac03b95a505321f1c191409783f201242c482a303f6104c04b86c9012a4f0c094872928e206541878105174a06443464097854616240fc841325de0edc1e280491d0a085c1e64005809a01b4000806b000a0eec04f4005809a01b40008005012e162415181fb227200143ec918b00d60f447c89197217a00d414488650f921fa453285e6812f01340368001011e01ae035800525e242f41e38f91006a161c02495bb265e3464351823f2332047c2be80972382) (q (ReplayFast.packedGroup 6 0x482015c00701aa0034317801109a601342f585ed287200ac0a9911e8063097400380d5001a3e5c86191a7224a004414d806d0c32293c53c80df06160be4551887d14dd00ae7cc8f851f2202c43bf8f8e800f001c31791a32182448c2f6803d00223e540368bec800f00c4008800100620034008806d00563b6c3e587750f9a22743e88799009a00f401a862f09a60114915803f0a8e3d842e2839b075e444c88f800707fe448403f88ce807f48b46719114806300d402190b50bd6003404e8331007a3d0401f8053000240940188255005618bc843922d1b4e09e444c807901be05f48fb91fd02761d1c94d83e307c203d407b8dc30fea4962021c5af007a00fc4778053009a3d041d790bd000e0004812800d006200d4015862f07fe24d417f9086807f014c0368255006a00ac317803f0086224a029c03d1e8200d431783a70aa2421a01fd47d094e42ac8ed9076806b430c01f8035007e014c008804d0b5e097c1e294051d4a00046678ba919ae43e201fc053002201b4026857704be18bc1c3800120ba00fc0318f97280a3a948d3850921f1018e008800102a2417201acf97006a004403685770c5e119c3e58775094e018c87c4053802201b42bb862f2332003412a803d00763e5c1d784670736014c3e54063a18618bc245839b22e5004619e803d04aa018c03980d5002235640554073867a00f412a807280c70cf401e825500c601ce11a806923b602bca8d405393de014a031c33d007a0954034932f0046018c334833d00d25514143853b0c7e1904007406384aa0cf401e806923b619a4a7d8c90807b097ca4d803c808b18bc82e922b207900f6022803d27f2013403182972a89018e022803d27f2013412a933501aa38f487d4045807a4fe402680d524f218bc00690c30a1e202c021c89d2456421a015c577005500f605d82550c5e0034021803b007a4304843806d0089010e021806d00c6421c89291230aee119c50484d280c701148608e772345011602290c311ca16342c9933320ed01162bb8edb0f9a1f2c44e8775245651f425380528087550c1a2881110161f4c44e80432456468c26290c28087421c6c19122802318bc8d38f990aa2449a006c011001a3f5416f82d7022d00360088097200e003406e900b01963f5411886151f8201140458011067a03447ea900b0046018c03280af00e60a1c14a93951f8100360658097200e04cc80580cb012e401c7ea8011201e15fc0218297022a08c477c87c90f9e3ffc44583bf019a31d423b8fe5001a118c7f740cb812e004419e8f0f1faa05441178fc101964f2407086f30dce0a64a2940e180220cf406340cb9faa08bc0088583200e03748078297127a1f3c44580cb1fde03341d28fff071e351a066d00f08e64012065c0dd201e24f43e7888b0022160c561409782ae3c3c0aa8fc1012e403c008833d01a20354554900b03ca3f9204bc011067a05540ab8fc11e1e3f54068829715523f9447e81e528a60e1c4cb900a80230044803800102aa3f02008c0011f8200447fa9405019500467ea900f019a402c008809700023f02066cff525e23f049fc80cb82a23c3a008c06d070e00047e08b050f92210c14d85810f9e222c0dc9005019611dc008900c81972c143e7888b053616042318fef20d24ff2008c5af00da0e1c0008fc1160a1f244218ff5053616043e7888b037240147ff85d9065e164431e80cb20060ffc8048703002215142a585b90951032e8fe858103e217ac3e2864d1fde199425e93ff1fd5025e0368ea30b5e025c807806d039e401c0c28ff48137026c53640a78c5616fa04dca9716a627ea04bcfff20163f54070900e810b0efc062847b06e501ce718841880d726244e3405b98be2bf202bd3c7021901461ea84048093088c7ae401f808e0802005c00b00da0cf400f807301ae0124a97854d00a208bc079405180da0cf40398d788017007c00580d500a20cf4000805b00ae0544812405b82a205ba02bc01f0b02054406b8051067a00047e092832079014600f91ef009a002c06a80d700a23f54862827f10221e6ca26908680a3301c026400b8016013400f80d700a20e9c02b951b009a089c7ea40578016013400f8051074e121406b823301e501460058485009a007c03980d700a254a42a68d1500ad014600590c12016121406b92832245002e00f805101ae016c005833d000243048058073006601b407c87d10f323c5c8c180b107fe0d7c8c7400b80b6007c06b800b218611b43e8879900d60ffc8068a93230901ae00f800b218615dc06b824122e6001c8cc8153067a000400f80d7204a0904826854d000e40d482b83af0a49002e2b8805b003e01cc19e8001006601b406b806b204a3f0423682410bd2053c3e8904d20a6002c3c683ff010a001c1d7905680d7054400f405b867a007c12d805b092201b453e806d2a2a2ad40f5853d0eca018616e8ab880b70004039832c80af402c2f79122803f025c03680d7003e3c3c02b8f412a3a3d8202bc09700da097c00f8ab71e1e01440008f2704a6096c02680d71f2a225406a82090b0e524cab38f531f323ddc2c6841f00b60ea47a080390b020cec2f4928324ee09147b28a7a803f007c0148097009a01b400080d700ae403486191a320ba37e42bb81830bd2467c1ff918480af007c0148097009a01b406b809b07fe) (ReplayFast.packedGroup 6 0x241401440738022094c013800b0816361409f4029861222f41a4834b0051019e0138011158e002c12f84f7086222f4a88830900ce0d24205813f2502208a033c2ab09da4b4c3554065861605aa031c0112a22009c54a8a5b149a03ec5ea826506120c2c03182d90135018e5b58a0f16e20d745a7404b8016097c06b8809083e0b645b14027804e0044032825b2aaa002c12f8a9509ee10b409b4027804e018c0088cc70d52157c2aa951103d6094c44487151a1a0324aaa825b0a9a01949ce8463027a0ff4221402780c6004466386a903d6094c444871500ce253412d854d00ca012c3c783d12a8e16a40fc81eb00220d2c1f5802710a5012e12d80650c06018c0088cc70d52157c2aa951103d6094c44487151a1a16a44a680c900ce096c2a6806504e6239c14e804b00e6051c1c58a9480e70fac1a8406580c607ac008876504a6331ca88888900ce1aa438a894d11d215542af81fb1a19018e008845080933d6406a806300923d32031c22f2a910116022859880ab00440494053810e2bba027c763116e4a8c12a84ca809b50dc034404581aa050201fd281060500ee12f8ab70016004452d842d086e297caaa8512806b144c005825f1c6e20a416488e2805b002c12f8bab08622e9a014c0110016097c27b8ac708625444a0c80291c3204da014c00b04be551c27b8ac70862153423480ad076e309c2058823027d001600287908027097c1c380290bc20e1c00895111866153462a8012805302940e6801f802215346264011805200b401a801f007600fc05280110eca2ec201fc03b005a4bfc01a8029152a04c452d403b803e094c01a800b0052035c0c08ac5007e1ac46ad86d50b3e377c2ca8045009a1eac2d88567063608ac2f78dbb20de00ec845404d801600b497f8045149a0c2400f8d33081604fc5484045805a007c0058035005200fc6ad859f25fe1b5439580850eb606040768045086e106c6da868f0e72102a022c01f001600d4014803f1ab6167c36a8ddf04a60604562825f01ae2adc3d585b10ace0c6c115820d073e36ec845403f805a4bfc01ec0530015007e01692ff01de00d4005802910b6007c0de803d0302167c6ad80a7117900f601f804507fe03bc00f802d10b6011c045810b024e321c29e803d0e5a107c02391eb096e155c90884d507f9011601f80ef003e00b4023808b13e2536c08592ff006a002c63c8407030213fc27980eb02f20bb42b68043854a346a01fc02d271d00d6195802d25fe00d401f854d1a7600b401a8043007e556c022840b02161b0c36485f10a2217dc22784cf1c9a1be417d92810956500417c874a807f00d4022802d25fe536c02680432ac6042c12980ed005202bc54a8a5b149a1b0c36493cf04ee1a0c2fb84b31be623fa01ac045001600d40c08b9b04b600b40148a95117a27cc0524035808a00b412992ff158a00d4047800b005a00a412f8e21007e2d82026c94b008500d6016956304a64bfc06780450052013401a823d07ba22f455088df07ce329c68d40358032094c562802d25fe033c022842307ca013ca00803509862e6c6a7403580aa00b40148063006a43f2031c02d2802169c0148b310016097c55b8a8f00c62a4453b8d6b2591018e21b85131b6a0a7c6074055801600b4029c25f0355013e01692ff005202bc20f8aa1152901360858253158a00b497f80290116019405780b2808b00b4a094043a826101201fc567073a43f201ec0ef008e022c01694db0e7a1cbc29e860b06a612dc27981a5242100ee31a8054806f00dc27c830904ba180c2eb8e82806f13e4184825d006e2374301403784be13e41b5825d078a0c24482803711c2155c2b28b290c0500de015825f0002148412a845a806b126c25089e680670c84000402b89f209740158031aa8e0ca40f3402b84ba00c4015825f06d6241447f85570aca2ca44b2403184ba1da448280f109f20d241e283c70a7e35443218eb5036a186c2e186ab117900ae3b4923b0e320f0429f81b7249900460f18092800f095450a81e88003001c317802b001a00f406a8011218642fc7a090c523ba11144508799101e09fc0008183283e421a008c00701aa0034008803b04d201b476d87d10f3200c40008183283e449c14d8bb280630034008806d000e03541348edb0f9a2274015862f233e48ac8904001800e01349fc8001006601b4015862f20b2409482e82bb02dd00ae018803d0056001c317800d01aa004401d8269009a01b400091c120ba3c9c0b787cd113a48b482983ff016250e482a90570c960812018c03d005640940008f41006e430c3178034805700f42718007001a03548dc802b00623abc7cb90c3234e07c40088269297e013403687c90fa20ffc8fb91fd10861e648c28a93066219cc04e80df01b205f401f820f0362449443388350fea206c94d93ff014217d40218166806300ac8dc800701aa0034271862f0062013403683ff04ae011426985eb0bda4452022c579237200343178d891e8242d419885eb1b4e48b413c809d01be036444c817d23ee47f44218f072ba6421c0fa823b25561b9401f820f0362219c41a87f5098e010e34d92590366502a01fc04f01ea1dba018c62f007d00ae8dc84e30c5e00c4015806d007f004401ac98b210d00ae00380d50c5e00ac7a09087218a17b42bc86051142203c90d804d2872)))) (q (q (ReplayFast.packedGroup 6 0x1da405683410db601fc65182550bca17dc213840709c600440608037016a2a3201bc62f26961d444c2832710021ff43dc888d0e0e2cdc30288991142227c4218799111600dc0dc81591f72017c0b240118c5e01247a585790c0a261444c88a1113e210c3cc888b006e06e40084037a16e3f5c6e88f428067006c017825d000e4df412680ad062100be017869904ba2932017cd5100360dfc057802f00634d346d2402f800e02bc3b486431aa20d3c2298da50ed2190c30d861d1d0e32e432d825d00ed006e00d8019019200c200dc01b00aa005c0008033005e0d5cacc89dc8067065c9a694c48063006c02a80170ed200c4abc838129bd00c60038055002e3c4c00d89c109e61da4017863f01aa0fc422f80472b31006e93f80331519005e00b8a8d0922005c00d87690061006e54684a51571005e248801b002e49fc54a40178036005a019c2d916c9005e248927f002e296a00dc4910ed2006c018c0311542190a018c00700020e441d58491138213cc02a8769005e0d5c62a83990c7e0354acc845f04163de2017c0070ed2182c0da89c109e6185c1a687f92b2e0064010959911fd006e00387690922182c0da805517a2006cae086f1005e315464788fe8037001c4e084f300aa1da47438643110e364c7ac400784ba00c40008007006634fc00d403380aa03ca003c00701360154019804d091600cc11c8006806703c4003923b000e026c02a806909161d8c3b580af1529003e041804a800f03c4003810b07f217e4a65825d0376395452e4007812a001c079802b04ba02c2003c597001e00cc2e980370786001a01bc0330ba6095427740338002006e12e8b7505b234cc54c842f00c5003e04f8055003650dc00780688037027c019876900aa040c723851500360d4c034400f81aa18fc12a809f006609743b4803707ea4cbc37580230622003c0bb409f820200046a880ff020614547ac809f1d6a11fa07fc1011aa211fc3b185f701fd04062eb847e806f086c01b81010207190c3b4803304aa03c472c4101806e1454ab28f590002276c04f40ff82160fe2058c27b01610256034851509160f3c7058032800f035412a80690b42229c60a8341000e0abc04a82a4809f1d8c12a804f01fb229c35180d50da503e604b8ac7086604da07bcac70872025a07ac0df08c903ce0788068805300a450b8439086610f45078a1101362862058c0b1000103be185830702d503b6126832a8007097400140418f860102075c09b038d0386000806e808f011c75640df80fe091a06cc4892939009e21d8437004d035e21e88310a610346390803c80af472c02b40c782ea00b204dc8dd12d1025610d805d02664bc403485cd107a0df202ec05d0ba21b34362813325e201a42d08095080a17dc03c809b0a360954087409b9b26188435382ad2832516c10e4095812a017437385d10d8a04cc97880690b421a9c066821b0135025697880c680bb04cc97880690b42570425b84bb00ba1da4394809528b63a249be821f07f6063a02ec5a1053a4894add921319ea0172005c00b0fd9033e005846080d7002c03540158016005205ac00b016901664828058819b241428040cb80161162064c00b05b5030600585528177241414240b3801610aa058c00b018102b648282608157002c4d540a780160a02052c00b1351028600588d2813f002c290409b920a112a04bc00b0cf9024e005840e811f241467b408b920a1ab2044c9050de9021e0058c6c810b241441d407f920a199a03cc905123d01ce005950280e3002c4ec406f8016098a033c00b13310196005899a80c7002c4c1404b801625fa01fc90505a900f600589a68077002c4c34035801626b2016c00b136500a60058972804f002c4d84025801626d200fc00b136d004e00589ae80230044114822f203500467328f1a8017002c00882532a22096c0128387004e097c01e80131866007c44a804b1ab637049a6400b8022544412d8025070e009c01e80131866007c05785a10015004e1c3802d0075002e009840507aa096c0088025070e009c01e95110016097c06a85dd006a2adc01d9519086e30cc01483e515022804560806f033a2b2201ac0130022097c12d8025070e177406a8027007a094ca88816d005a1a8c619801f00de4cbc62c80210d9a00fa016c00b0a2610dc4144013839a096c012838704be002c013951f0226004c162809e804b00940b5402980222f62012c06500c600a4033802d004a254c039801f0069009601680cf00ce009c0088a5d17b24a041a48025050a19ec36a8d5b076e107a01ace19083e1a0c6ad402d80ce009c008951104a601c40b682d9006a007c5ea80fb150a09940164071804e002c1ed801104a65444033825f1c6e254c00f8bd501f62a141e7807104ca09d41a588eb1b0200b46b2818c80cf009c005801104be173ca88825300ce01e400f8c3317aa03ec72186a904ca360401682d9156e29d42188aaf1b6229c2016c07f005a28445c4835d16a100b6005825f086200b450c835d16ad01fe5c18ba716aa285c5cc8ad927ca04e404487f480cf01fc013800b04be0094033803505b238da033c011004e033c5ec80672501009601288f9058a23ea03fc02700160f6c52e807992a601cc2ea801f1c3101ce129827680cf0f0c1dc8198805301940319547004e2b1c033830900e6) (ReplayFast.packedGroup 6 0x401a843d006d0006000817b005a009c011800f14fa003400f8013015614a443a885f16ea0074015c3d5285601b2010d1ed01c1007636f83872646067c018400d801a2e5200dc0bf26f5003653e801b004e14c443d88a5008200041c3817b003a02e4036840300190076298887b0f3e4dea002c0051691006e000838702f600b4013802314fa006c0048011005607840274001807a003c000817b005a009c53e801d005602ac29885bd010221e443d80d7103e1e7c45280b9076a008451d954e803b00f4007800102f600b4013802314fa14a443c887b103e1e7c452801d00222e8400985bd0082020401080d7076a02e419f401d804e07740078001007a05ec00e800f00020032010c08101c9007601380230a5221ec3cf8879103e29f4028801b0012020436f922901d2007405b81a7017a02e4264802107aa18ac214835b07660ec42db833e80a3009c0118a7d006a16f499c860f0c2214a443d88a507d221e440f808101ae0ed40d380b909924d7490791f4807b003c000817b005a009c0118a7d007a07645e98dfd16d2013e36f8030808316d42ff8636806301b400680c30806026404e84c8805b00b453e807d006900b601a800f004e00c40178041005900c601380e100462dd43be931916fd009e0078015004b258c53e40018002009c018400f809e009453e800f00fa00f2007ca7d0102003a027c02500aa0144027803714fa00d4169843b19223d02028c02516c9013e0128b6514fa01b401b843b0069011630891e2804b009401b4043a64a0f540214025808a2e4c5ba80251926013c3a68765095e317caba8a13171a06dc02880530baa0d242c540538176159402c40518cd2024c00b867b0d0602ea022c2df14f9009653e8025095e00d45bf8671172500965bf8025086a00d2012c03516fe2dd453e806d067a0094027804506b64b842b1805c808b1d341e585af00a20492012cb752b12013c53e805700b601145cf8025170e286c36f8435017e13a40368053105d01763088c6f24c6478a02dc4991725015e5bf804f14fa2dd43a680350b7610d4036812500a70cf4028404f81da2e52026c309002d011e1b780468097005c61682b8807f0c543848395007e3a0200bc0171c4a0c1457a4017802e389457a80031859005e00b80ed1c4a2bd4001868901c5012605f86110eae077c18a88010ff61ffc3d08833114a0bd420b863900ea16442ff85fd2742171c36e888f035e1dc434b836c802f019c025800700961d1c528801703c200dc3aa804926aa14c400184a28097094471340398bfa17fc9468877111a499c43a885f105a1eb40c486df29d24c9401c811b01524a84239864b116247f442187c50ede52ec22a836518dd005e02582f714aa30b41838b2306e21a8c0328017060a281c029804915da1b840ae804f017a0132027c04f26f5014e0ec8064809f0c4c3ce404d84a22b42024c049010d012e6d98af48093019c0258b1d0006012457a404b85be2942024c32b009a03b40248a05163e2c5c3d780db0095013621d804d159a016a026c2dd1639012e21a843b140a2c0458b8b0f03aa0e1409c8b148093324c279959d2b15011e9e380e0808747b40034041a632001a01fcf65025a1fea000c00101a1002e000800a806f0004243401580020052019c001156d00c600080c6805f0004053402d80020292015c0011c95008e000892c8043000456d401d80022e1200dc001005900660008a18802f0004590401180022e72004c0011755001e037800184ba001c00480111aa200043b48e870c86187430d802b1d6a39641a4803f117a09dc301400180120044000809b01f21a640b5401184ba00242eb8964801309740048a95002e03dc000400984ba00245ee80110012022a008c019002e0004050801d0165002631f80090046005c00c801b00120004059801700020284008801d859e032a008c0170002028413d804f1e96012412c876301aa1b4c06c85d10b96001c185806b0e060c2434f80df07aa0ffc038819d18ba033a004c01d00320334362851b011200bc00b827b00d2000405085d10146172c03f86c501ba1d8c0048021063e328c14385e50bee0042017c5d10ec600bc12a9479084d00be2e585d10a3601fc3628089019a00bc651825500a500be3628763026a001a00ec763000e115c03c801d005e1b1409a402f803a008e13d80690ec6095407e401d8ec6115c2e885cb000e566400e80f480430a9414580ca803717442e580190ec61fe41ab80230d42031403f851f2b8a09ec020806880331d8c003923b04f617442e5861f0042033428d80ad00fe0064202806907ce08e402b8ca3012203ea00cc7632476172c2e8861f0042146c03f8019003500863b18007247603542e8829300b20f9c075401b8ec6001c91d9599003a172c2e8861f0a3601fc05686c500ba033406a801709660cdc048801b01f6063c1f38ca2803714640214017800e1da4126937d002e187c91d80d512d2172c06983e7010a01e404780c5061a09745f5805d054a0c4200cc3a32b31005e00c825d002e000404b842f026d00664628017800e1da400b80190042006c6a886430c3600c447f401b802e008400c801b000e1da43629599080a17dc47f4017803612ac0038033005e037402e86c5054a118c004828726fa097403985d10b96015400b8001049a)) (q (ReplayFast.packedGroup 4 0x674559400f80020184077800f002a00ec00080331aca3a4a007c00105a20132006c301009500260248044800b0b64000ca7d004e00040028023006a002401b8b9509ca1b7c007800d087a07841c38030801f009c01a8025000200140048037087a07845ca93df10ea217c416849129d2111c0078b8b011a00341ad836f18de2dfa007c027006a00040028009006e10f40f08b9527be21d442f932507aa53a4416846b18de00845bf4009806e009c01a8001001e29f421e8b7500222e3427d8cd9001a0024238879d16fe20b40158dd6802300145ca8027006a004443d879f0013000401380090019004621e8e7d142500362508b648013003c0008cd9004e00d421e8a7d008e006c5bf40018002001653e830b05a6005a000cb95005a2e3401a8009004e008c0078001232a00b44b7852d10f622943cf887510be20b453e800d003223b400983d500222844073877d0c7228e463783d900f60012009c6df0992069c9bd4011a32a14b400c935523da280a006c0270046003c0009195005a25bc296887510be4c94198803510ee499c01286b1006e24ac0af80390b5900260138023001e00048ca802d12de14b443a885f005e00a4004843d003e010c0094009801e00bc0008029004e008c8ca802d12de14b443a885f0012010c0084001804e) (q (ReplayFast.packedGroup 2 0x5c180800480030004001800c8003003c6d5876503da27fc0778001001e36ac01d832b157600cc0ed9315000e1d940058387095e567429b84e30026004435881db00660024343803e80131ffc45280331212241c0048aa6802700cc21a80111549002e077800f06562aec00380010016324c008d1ed07aa) (ReplayFast.packedGroup 0 0x82d30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33991 : (runProg 6 (evenMask 217) (s33991,get4 s33991 0) p33991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4233 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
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
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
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
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h28 h38 h42 h76 h84 h86 h88 h94 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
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
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33991 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,(R Z7006 u70 70),(R u1 Z3 1)⟩,⟨(R Z887 u22 22),(R Z5069 u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R (R Z5801 u38 38) u42 42) u106 106),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R Z2774 u38 38),(R (R Z6342 u85 85) u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z160,Z3764,(R (R Z7186 u82 82) u118 118),Z160⟩,⟨Z1285,(R Z5264 u84 84),Z1285,Z1285⟩,⟨Z2230,(R Z5955 u70 70),Z2230,Z2230⟩,⟨Z3004,Z6608,Z3004,Z3004⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4218 u38 38) u84 84),Z7396,(R u1 Z426 1)⟩,⟨(R u94 (R u86 Z1537 86) 94),(R (R Z5544 u42 42) u106 106),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨Z2394,(R Z6079 u70 70),Z2394,Z2394⟩,⟨Z3189,(R Z6711 u118 118),Z3189,Z3189⟩⟩,⟨⟨Z686,(R Z4774 u84 84),(R Z7798 u104 104),Z686⟩,⟨Z1814,Z5727,Z1814,Z1814⟩,⟨(R u49 Z2550 49),(R Z6199 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3328,(R Z6854 u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3661,(R Z7044 u82 82),(R u65 Z24 65)⟩,⟨Z969,(R (R Z5150 u42 42) u106 106),Z969,Z969⟩,⟨(R Z2024 u104 104),Z5823,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2841 127),Z6439,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3816,(R Z7251 u82 82),(R u1 Z213 1)⟩,⟨Z1324,(R (R Z5283 u38 38) u84 84),Z1324,Z1324⟩,⟨(R u12 Z2260 12),Z5995,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u127 Z3050 127),(R Z6636 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u12 Z470 12),Z4462,(R (R Z7470 u85 85) u104 104),(R u12 Z470 12)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5581,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2454,(R Z6100 u70 70),Z2454,Z2454⟩,⟨(R u63 Z3237 63),Z6735,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4829 u38 38),(R Z7829 u104 104),(R u15 Z728 15)⟩,⟨Z1831,Z5746,Z1831,Z1831⟩,⟨(R u113 Z2624 113),(R Z6220 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3397,(R Z6872 u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3696,Z7098,(R u1 Z44 1)⟩,⟨Z1141,Z5183,Z1141,Z1141⟩,⟨(R Z2052 u38 38),(R (R Z5844 u42 42) u106 106),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u88 Z2903 88),Z6552,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z315 15),Z3868,(R (R Z7275 u82 82) u104 104),(R u15 Z315 15)⟩,⟨(R u28 Z1398 28),(R Z5303 u84 84),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2302,Z6020,Z2302,Z2302⟩,⟨Z3099,Z6659,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4593 u38 38) u42 42) u106 106),(R Z7617 u104 104),(R u79 Z550 79)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5623 u38 38),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u49 Z2509 49),Z6139,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3259 127),(R (R Z6757 u82 82) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4863,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1854,Z5764,Z1854,Z1854⟩,⟨Z2668,Z6256,Z2668,Z2668⟩,⟨Z3463,(R (R Z6894 u70 70) u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,Z7160,(R u65 Z116 65)⟩,⟨(R u88 Z1228 88),(R (R (R Z5240 u42 42) u84 84) u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2131 u106 106),Z5869,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2955 113),Z6579,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z366,(R (R Z4022 u42 42) u106 106),(R Z7325 u104 104),Z366⟩,⟨(R u28 Z1416 28),Z5510,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨Z2347,(R Z6050 u70 70),Z2347,Z2347⟩,⟨(R u63 Z3128 63),(R Z6684 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4660 u42 42) u106 106),(R Z7761 u118 118),(R u15 Z630 15)⟩,⟨Z1782,(R Z5708 u38 38),Z1782,Z1782⟩,⟨(R u113 Z2531 113),(R Z6164 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3294 127),(R (R Z6786 u85 85) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4883 u42 42) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1894 u38 38),Z5783,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2698 u84 84),Z6290,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3525,(R (R Z6916 u70 70) u82 82),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3633,(R (R Z7018 u70 70) u104 104),(R u1 Z7 1)⟩,⟨Z922,Z5116,Z922,Z922⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z5805 u38 38),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6410,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z180,Z3771,(R (R Z7196 u82 82) u85 85),Z180⟩,⟨(R u28 Z1290 28),(R (R Z5268 u38 38) u84 84),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2237,Z5960,Z2237,Z2237⟩,⟨(R Z3014 u106 106),Z6616,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4235 u84 84),(R (R Z7446 u85 85) u104 104),(R u65 Z440 65)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R (R (R Z5552 u38 38) u42 42) u106 106),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨Z2398,(R Z6084 u70 70),Z2398,Z2398⟩,⟨(R Z3201 u30 30),(R Z6715 u70 70),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4780 u84 84),(R Z7815 u118 118),(R Z695 u30 30)⟩,⟨Z1819,Z5731,Z1819,Z1819⟩,⟨(R u113 Z2575 113),(R (R Z6205 u82 82) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3352,Z6858,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3668,(R Z7048 u82 82),(R u65 Z29 65)⟩,⟨(R u28 Z978 28),(R Z5159 u38 38),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2029,Z5828,Z2029,Z2029⟩,⟨(R u127 Z2850 127),Z6448,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z249,Z3829,(R Z7256 u82 82),Z249⟩,⟨(R u28 Z1343 28),(R Z5288 u84 84),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2273,Z6000,Z2273,Z2273⟩,⟨(R u127 Z3061 127),(R Z6642 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4518 u38 38),(R Z7476 u85 85),(R Z506 u76 76)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5598,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2475,Z6106,Z2475,Z2475⟩,⟨(R u63 Z3247 63),Z6742,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4850 u38 38),Z7837,(R u15 Z734 15)⟩,⟨Z1835,Z5750,Z1835,Z1835⟩,⟨(R u113 Z2635 113),(R (R Z6226 u82 82) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3417,(R Z6876 u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3703,(R Z7130 u104 104),(R u65 Z70 65)⟩,⟨(R u88 Z1161 88),(R Z5222 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2095,(R (R Z5848 u42 42) u106 106),Z2095,Z2095⟩,⟨(R u49 Z2917 49),Z6560,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3878,(R (R Z7281 u82 82) u118 118),(R u79 Z328 79)⟩,⟨(R u28 (R u12 Z1402 12) 28),(R Z5309 u84 84),(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨Z2319,Z6025,Z2319,Z2319⟩,⟨Z3109,(R Z6666 u118 118),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z557 79),(R Z4606 u38 38),Z7736,(R u79 Z557 79)⟩,⟨Z1750,(R (R Z5636 u42 42) u106 106),Z1750,Z1750⟩,⟨(R u49 Z2515 49),(R Z6144 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3264,(R Z6761 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z753 79),(R Z4868 u38 38),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1864,(R (R Z5768 u42 42) u106 106),Z1864,Z1864⟩,⟨Z2673,(R Z6266 u104 104),Z2673,Z2673⟩,⟨Z3488,(R Z6898 u70 70),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3742,(R Z7170 u118 118),(R u65 Z127 65)⟩,⟨Z1241,(R Z5246 u84 84),Z1241,Z1241⟩,⟨Z2189,Z5883,Z2189,Z2189⟩,⟨Z2965,Z6587,Z2965,Z2965⟩⟩,⟨⟨(R Z378 u24 24),(R Z4122 u84 84),(R Z7355 u104 104),(R Z378 u24 24)⟩,⟨(R Z1470 u30 30),Z5519,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2358,(R Z6063 u70 70),Z2358,Z2358⟩,⟨(R u127 Z3152 127),Z6691,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4694,(R Z7768 u118 118),(R u79 Z645 79)⟩,⟨Z1787,Z5712,Z1787,Z1787⟩,⟨(R u113 Z2537 113),(R Z6171 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3298 127),Z6817,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4888 u42 42) u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1901,(R (R (R Z5789 u38 38) u42 42) u106 106),Z1901,Z1901⟩,⟨(R u49 Z2705 49),(R Z6312 u85 85),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3553,(R (R Z6938 u70 70) u85 85),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R Z7024 u70 70),(R u1 Z12 1)⟩,⟨Z940,Z5140,Z940,Z940⟩,⟨Z1983,(R Z5811 u38 38),Z1983,Z1983⟩,⟨(R u63 Z2814 63),(R Z6423 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3794,(R (R Z7220 u82 82) u104 104),(R (R Z191 u76 76) u84 84)⟩,⟨Z1297,(R Z5273 u84 84),Z1297,Z1297⟩,⟨Z2242,Z5966,Z2242,Z2242⟩,⟨Z3018,(R Z6623 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4342 u42 42) u106 106),(R Z7453 u85 85),(R u65 Z449 65)⟩,⟨(R u94 Z1549 94),Z5562,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6090 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3215,(R Z6725 u70 70),Z3215,Z3215⟩⟩,⟨⟨Z704,Z4803,(R (R Z7821 u104 104) u118 118),Z704⟩,⟨Z1823,(R (R Z5735 u42 42) u106 106),Z1823,Z1823⟩,⟨(R u49 Z2597 49),(R Z6210 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3372,(R Z6864 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3684,(R Z7052 u82 82),(R u1 Z36 1)⟩,⟨(R u28 Z985 28),Z5168,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2038,Z5834,Z2038,Z2038⟩,⟨Z2860,Z6540,Z2860,Z2860⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3842,(R Z7262 u82 82),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1388 u92 92),(R (R (R Z5292 u42 42) u84 84) u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2289 u106 106),Z6007,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3071,(R (R Z6646 u104 104) u118 118),Z3071,Z3071⟩⟩,⟨⟨(R Z510 u106 106),Z4542,Z7596,(R Z510 u106 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5603,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2479,(R Z6112 u85 85),Z2479,Z2479⟩,⟨(R u127 Z3251 127),(R Z6746 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4855,(R Z7842 u118 118),(R u15 Z741 15)⟩,⟨Z1840,(R Z5755 u38 38),Z1840,Z1840⟩,⟨Z2653,(R Z6231 u82 82),Z2653,Z2653⟩,⟨Z3434,Z6880,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,Z7144,(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R (R Z5228 u42 42) u84 84) u106 106),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2104 u42 42),Z5854,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2929 49),Z6566,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3882,(R (R Z7285 u82 82) u118 118),(R u79 Z341 79)⟩,⟨(R u28 (R u12 Z1406 12) 28),Z5427,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨Z2330,(R Z6031 u70 70),Z2330,Z2330⟩,⟨(R Z3119 u92 92),Z6672,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R (R Z4622 u42 42) u106 106),(R Z7748 u104 104),(R u28 (R u12 Z579 12) 28)⟩,⟨(R Z1759 u106 106),Z5655,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2522 49),Z6151,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3268 63),Z6770,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z4873 u38 38),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R Z1869 u104 104),(R (R Z5772 u42 42) u106 106),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2684,Z6274,Z2684,Z2684⟩,⟨Z3495,(R (R Z6908 u70 70) u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z139,Z3749,(R Z7175 u82 82),Z139⟩,⟨Z1259,(R Z5250 u84 84),Z1259,Z1259⟩,⟨Z2210,Z5930,Z2210,Z2210⟩,⟨(R Z2988 u42 42),(R Z6595 u118 118),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z4162 u42 42) u106 106),(R Z7363 u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1492,(R Z5533 u38 38),Z1492,Z1492⟩,⟨(R Z2372 u38 38),(R Z6068 u70 70),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3163 127),(R Z6696 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4726,(R Z7779 u104 104),(R u79 Z657 79)⟩,⟨Z1797,Z5716,Z1797,Z1797⟩,⟨(R u49 Z2542 49),(R (R Z6176 u82 82) u85 85),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3318,Z6845,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4895,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1911,(R Z5793 u38 38),Z1911,Z1911⟩,⟨(R u49 Z2713 49),(R (R Z6322 u85 85) u104 104),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3589,(R Z6970 u70 70),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,(R (R Z7034 u70 70) u118 118),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),Z5145,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2003,(R (R Z5818 u42 42) u106 106),Z2003,Z2003⟩,⟨(R u63 Z2826 63),Z6431,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z199 1),Z3810,(R (R Z7225 u82 82) u118 118),(R u1 Z199 1)⟩,⟨(R u28 Z1304 28),(R (R Z5277 u38 38) u84 84),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨Z2250,Z5979,Z2250,Z2250⟩,⟨(R u63 Z3036 63),(R Z6631 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z459,Z4406,(R Z7465 u85 85),Z459⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5568 u42 42) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6095 u70 70) u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3224 u118 118),(R (R Z6729 u70 70) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z4819 u42 42) u106 106),(R (R Z7825 u104 104) u118 118),(R u94 Z713 94)⟩,⟨Z1827,Z5739,Z1827,Z1827⟩,⟨(R u49 Z2610 49),(R Z6215 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3378,(R Z6868 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3690,Z7067,(R u1 Z40 1)⟩,⟨Z1038,(R (R Z5175 u42 42) u106 106),Z1038,Z1038⟩,⟨Z2048,(R (R Z5840 u42 42) u106 106),Z2048,Z2048⟩,⟨(R Z2883 u24 24),Z6546,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u15 Z302 15),Z3849,(R Z7267 u82 82),(R u15 Z302 15)⟩,⟨Z1393,(R (R (R Z5296 u42 42) u84 84) u106 106),Z1393,Z1393⟩,⟨(R Z2293 u76 76),Z6012,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3085,(R Z6652 u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z4561 u42 42) u106 106),(R Z7613 u104 104),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5607,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2502 u104 104),Z6131,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3255 127),(R Z6751 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4859 u38 38),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1847,(R Z5759 u38 38),Z1847,Z1847⟩,⟨Z2664,Z6242,Z2664,Z2664⟩,⟨Z3456,(R (R Z6884 u70 70) u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3727,(R Z7154 u104 104),(R u1 Z103 1)⟩,⟨(R u88 Z1218 88),(R Z5236 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2109,Z5859,Z2109,Z2109⟩,⟨(R u113 Z2946 113),Z6571,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z354,(R Z3982 u84 84),(R Z7291 u82 82),Z354⟩,⟨(R u28 (R u12 Z1411 12) 28),Z5460,(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨Z2342,(R (R Z6036 u70 70) u82 82),Z2342,Z2342⟩,⟨(R Z3123 u92 92),Z6679,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u12 Z587 12),(R (R Z4654 u42 42) u106 106),(R (R Z7752 u104 104) u118 118),(R u12 Z587 12)⟩,⟨(R Z1763 u106 106),(R (R Z5665 u42 42) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2527 113),Z6159,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3274 63),Z6776,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z4878,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z1886,Z5777,Z1886,Z1886⟩,⟨Z2694,Z6282,Z2694,Z2694⟩,⟨Z3505,(R (R Z6912 u70 70) u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z148,Z3760,(R Z7182 u82 82),Z148⟩,⟨Z1271,(R (R Z5259 u38 38) u84 84),Z1271,Z1271⟩,⟨Z2219,Z5942,Z2219,Z2219⟩,⟨Z2992,(R Z6602 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z415 1),(R Z4202 u84 84),(R (R Z7381 u104 104) u118 118),(R u1 Z415 1)⟩,⟨(R u94 (R u86 Z1531 86) 94),Z5539,(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨Z2382,(R (R Z6074 u70 70) u104 104),Z2382,Z2382⟩,⟨Z3175,(R Z6704 u118 118),Z3175,Z3175⟩⟩,⟨⟨Z669,Z4764,Z7788,Z669⟩,⟨Z1808,(R Z5721 u38 38),Z1808,Z1808⟩,⟨(R u49 Z2546 49),(R Z6194 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3324,Z6850,Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5062 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1920,(R (R (R Z5797 u38 38) u42 42) u106 106),Z1920,Z1920⟩,⟨(R u113 Z2743 113),(R Z6332 u85 85),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3613,(R Z6996 u70 70),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R (R Z7009 u70 70) u104 104),(R u1 Z4 1)⟩,⟨Z888,Z5091,Z888,Z888⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5802 u38 38),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R Z2775 u22 22),(R (R Z6344 u85 85) u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u12 Z161 12),Z3765,(R Z7187 u82 82),(R u12 Z161 12)⟩,⟨Z1286,(R Z5265 u84 84),Z1286,Z1286⟩,⟨Z2231,(R Z5956 u70 70),Z2231,Z2231⟩,⟨Z3006,Z6610,Z3006,Z3006⟩⟩,⟨⟨Z429,(R Z4222 u84 84),(R Z7415 u85 85),Z429⟩,⟨(R u94 Z1539 94),Z5547,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R Z2395 u106 106),(R Z6080 u70 70),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3194,(R Z6712 u118 118),Z3194,Z3194⟩⟩,⟨⟨Z689,(R (R Z4775 u38 38) u84 84),(R Z7800 u104 104),Z689⟩,⟨Z1815,Z5728,Z1815,Z1815⟩,⟨(R u49 Z2551 49),(R Z6200 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3342,Z6855,Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3663,(R Z7045 u82 82),(R u65 Z25 65)⟩,⟨(R u28 Z972 28),Z5152,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z2025 u104 104),Z5824,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2846 127),Z6440,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3817,(R Z7252 u82 82),(R u65 Z233 65)⟩,⟨(R u94 Z1333 94),(R (R Z5284 u38 38) u84 84),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u12 Z2261 12),Z5996,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u127 Z3051 127),(R Z6638 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u12 Z471 12),Z4466,(R (R Z7471 u85 85) u104 104),(R u12 Z471 12)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5583,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2465,(R Z6102 u82 82),Z2465,Z2465⟩,⟨(R u63 Z3238 63),Z6739,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4831 u42 42) u106 106),(R (R Z7830 u104 104) u118 118),(R u15 Z730 15)⟩,⟨Z1832,Z5747,Z1832,Z1832⟩,⟨(R u113 Z2632 113),(R Z6222 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3399,Z6873,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3697,(R Z7100 u104 104),(R u1 Z45 1)⟩,⟨Z1142,(R Z5208 u84 84),Z1142,Z1142⟩,⟨(R Z2053 u38 38),(R (R Z5845 u42 42) u106 106),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6555,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u15 Z317 15),Z3873,(R (R (R Z7276 u82 82) u104 104) u118 118),(R u15 Z317 15)⟩,⟨(R u28 Z1399 28),(R Z5305 u84 84),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2303,(R Z6022 u118 118),Z2303,Z2303⟩,⟨Z3100,Z6660,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4594 u38 38) u42 42) u106 106),Z7631,(R u79 Z551 79)⟩,⟨(R Z1735 u38 38),(R (R Z5625 u42 42) u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2510 49),Z6140,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3260 127),(R Z6758 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4864,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1858,Z5765,Z1858,Z1858⟩,⟨Z2669,Z6258,Z2669,Z2669⟩,⟨Z3464,(R Z6895 u70 70),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3737,(R Z7161 u118 118),(R u65 Z117 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5243 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2133 u106 106),Z5875,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2956 113),Z6580,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z375,Z4034,Z7329,Z375⟩,⟨Z1447,(R Z5512 u38 38),Z1447,Z1447⟩,⟨Z2348,(R Z6051 u70 70),Z2348,Z2348⟩,⟨(R u63 Z3138 63),Z6686,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4662 u42 42) u106 106),Z7762,(R u15 Z631 15)⟩,⟨Z1783,Z5709,Z1783,Z1783⟩,⟨(R u113 Z2533 113),Z6167,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3295 127),(R Z6787 u85 85),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4884 u42 42) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1896 u38 38),Z5784,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2699 u84 84),Z6292,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3536,(R Z6919 u70 70),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3635,(R (R Z7019 u70 70) u104 104),(R u1 Z8 1)⟩,⟨Z924,(R (R Z5120 u42 42) u106 106),Z924,Z924⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R Z5806 u38 38),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6411,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3773,(R (R Z7199 u82 82) u85 85),(R (R Z188 u76 76) u84 84)⟩,⟨(R u28 Z1291 28),(R Z5269 u84 84),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2238,(R Z5962 u82 82),Z2238,Z2238⟩,⟨(R Z3015 u106 106),Z6619,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4238 u84 84),(R Z7447 u85 85),(R u65 Z441 65)⟩,⟨(R u94 (R u86 Z1544 86) 94),(R Z5555 u38 38),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R Z2399 u106 106),(R Z6086 u70 70),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3209,(R Z6722 u70 70),Z3209,Z3209⟩⟩,⟨⟨(R Z696 u30 30),(R Z4781 u84 84),(R Z7818 u104 104),(R Z696 u30 30)⟩,⟨Z1820,(R (R Z5732 u42 42) u106 106),Z1820,Z1820⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z6206 u82 82) u104 104),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3353,(R Z6861 u118 118),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3670,(R Z7049 u82 82),(R u65 Z31 65)⟩,⟨(R u28 Z979 28),(R (R Z5165 u42 42) u106 106),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2035,Z5829,Z2035,Z2035⟩,⟨(R u127 Z2852 127),Z6535,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z268 u22 22),Z3830,(R (R Z7258 u82 82) u104 104),(R Z268 u22 22)⟩,⟨Z1356,(R Z5289 u84 84),Z1356,Z1356⟩,⟨Z2274,(R Z6002 u104 104),Z2274,Z2274⟩,⟨(R u127 Z3062 127),(R Z6643 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4525 u42 42) u106 106),(R (R Z7477 u85 85) u118 118),(R (R Z507 u76 76) u106 106)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5599 u38 38),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2476,Z6108,Z2476,Z2476⟩,⟨(R u127 Z3248 127),Z6743,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4851,(R Z7838 u118 118),(R u15 Z735 15)⟩,⟨Z1836,Z5751,Z1836,Z1836⟩,⟨(R u113 Z2636 113),(R (R Z6227 u82 82) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3418,Z6877,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3704,Z7136,(R (R Z87 u70 70) u82 82)⟩,⟨(R u88 Z1162 88),(R Z5224 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2096,(R (R Z5849 u42 42) u106 106),Z2096,Z2096⟩,⟨(R u49 Z2920 49),(R Z6562 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3879,(R Z7282 u82 82),(R u79 Z331 79)⟩,⟨(R u28 Z1403 28),(R Z5310 u84 84),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2326,Z6027,Z2326,Z2326⟩,⟨Z3111,(R Z6667 u118 118),Z3111,Z3111⟩⟩,⟨⟨(R Z562 u76 76),(R Z4610 u38 38),Z7738,(R Z562 u76 76)⟩,⟨Z1751,(R (R Z5637 u42 42) u106 106),Z1751,Z1751⟩,⟨(R u49 Z2518 49),Z6147,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3265 63),(R (R Z6762 u82 82) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4869 u38 38) u42 42) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1865 u104 104),(R (R Z5769 u42 42) u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2678,(R Z6268 u104 104),Z2678,Z2678⟩,⟨Z3489,(R Z6900 u70 70),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3745,Z7171,(R u65 Z128 65)⟩,⟨Z1242,(R Z5247 u84 84),Z1242,Z1242⟩,⟨Z2191,(R Z5886 u82 82),Z2191,Z2191⟩,⟨Z2978,Z6588,Z2978,Z2978⟩⟩,⟨⟨(R Z379 u24 24),Z4138,Z7357,(R Z379 u24 24)⟩,⟨(R Z1471 u30 30),(R (R Z5525 u42 42) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2364,(R Z6064 u70 70),Z2364,Z2364⟩,⟨(R u127 Z3153 127),Z6692,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4696,(R Z7776 u104 104),(R u79 Z646 79)⟩,⟨Z1788,Z5713,Z1788,Z1788⟩,⟨(R u113 Z2538 113),(R Z6172 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3299 127),Z6839,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4890,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1905,(R Z5790 u38 38),Z1905,Z1905⟩,⟨(R u49 Z2706 49),(R Z6316 u85 85),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3555,(R (R (R Z6939 u70 70) u85 85) u104 104),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3642,(R (R Z7025 u70 70) u118 118),(R u1 Z15 1)⟩,⟨Z941,(R (R Z5141 u42 42) u106 106),Z941,Z941⟩,⟨Z1989,(R Z5812 u38 38),Z1989,Z1989⟩,⟨(R u63 Z2815 63),(R Z6424 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3795,(R Z7221 u82 82),(R (R Z192 u76 76) u84 84)⟩,⟨Z1298,(R Z5274 u84 84),Z1298,Z1298⟩,⟨Z2247,Z5968,Z2247,Z2247⟩,⟨(R u63 Z3024 63),(R Z6624 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4370,(R (R Z7454 u85 85) u104 104),(R u65 Z450 65)⟩,⟨Z1553,Z5563,Z1553,Z1553⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6091 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u94 Z3216 94),(R Z6726 u70 70),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u94 Z707 94),Z4816,(R Z7822 u104 104),(R u94 Z707 94)⟩,⟨Z1824,(R (R Z5736 u42 42) u106 106),Z1824,Z1824⟩,⟨(R u49 Z2598 49),(R Z6211 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3373,(R Z6865 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3686,Z7055,(R u1 Z37 1)⟩,⟨Z986,(R (R Z5172 u42 42) u106 106),Z986,Z986⟩,⟨Z2039,Z5835,Z2039,Z2039⟩,⟨Z2870,(R Z6541 u104 104),Z2870,Z2870⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3845,(R Z7264 u82 82),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1389 u92 92),(R (R (R Z5293 u42 42) u84 84) u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6008,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3073,(R (R Z6647 u104 104) u118 118),Z3073,Z3073⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4546,Z7604,(R (R Z511 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5604,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2492,Z6119,Z2492,Z2492⟩,⟨(R u127 Z3252 127),Z6747,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4856,Z7843,(R u79 Z742 79)⟩,⟨Z1843,(R Z5756 u38 38),Z1843,Z1843⟩,⟨Z2659,(R Z6232 u82 82),Z2659,Z2659⟩,⟨Z3451,(R Z6881 u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3722,(R Z7145 u104 104),(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5230 u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2105 u42 42),Z5855,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u49 Z2932 49),Z6567,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3885,(R Z7286 u82 82),(R u79 Z344 79)⟩,⟨(R u28 (R u12 Z1408 12) 28),(R (R Z5436 u42 42) u106 106),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨Z2338,(R Z6032 u70 70),Z2338,Z2338⟩,⟨(R Z3120 u92 92),Z6674,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u12 Z580 12),Z4634,(R Z7749 u104 104),(R u12 Z580 12)⟩,⟨(R Z1760 u106 106),(R (R Z5656 u42 42) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2524 49),Z6152,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3269 63),(R Z6772 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4874 u38 38),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1870 u104 104),(R (R Z5773 u42 42) u106 106),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2685,Z6276,Z2685,Z2685⟩,⟨Z3496,(R (R Z6909 u70 70) u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z141,Z3756,(R Z7178 u82 82),Z141⟩,⟨Z1262,(R (R (R Z5251 u42 42) u84 84) u106 106),Z1262,Z1262⟩,⟨Z2212,Z5931,Z2212,Z2212⟩,⟨(R Z2989 u42 42),(R Z6596 u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z406,Z4174,Z7367,Z406⟩,⟨(R Z1499 u85 85),Z5534,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2376,(R Z6070 u70 70),Z2376,Z2376⟩,⟨(R u127 Z3164 127),Z6699,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4757,(R (R Z7780 u104 104) u118 118),(R u79 Z658 79)⟩,⟨Z1798,(R Z5717 u38 38),Z1798,Z1798⟩,⟨(R u49 Z2543 49),(R Z6182 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3319,(R Z6846 u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4898,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1912,(R Z5794 u38 38),Z1912,Z1912⟩,⟨(R u49 Z2717 49),(R (R Z6323 u85 85) u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3591,(R Z6992 u70 70),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,(R Z7037 u82 82),(R u65 Z20 65)⟩,⟨(R Z965 u84 84),Z5146,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2015,(R (R Z5819 u42 42) u106 106),Z2015,Z2015⟩,⟨(R u127 Z2834 127),Z6432,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3811,(R Z7226 u82 82),(R u1 Z200 1)⟩,⟨Z1308,(R (R (R (R Z5278 u38 38) u42 42) u84 84) u106 106),Z1308,Z1308⟩,⟨(R u12 Z2251 12),Z5980,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u63 Z3037 63),(R Z6632 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u12 Z460 12),Z4422,(R (R Z7466 u85 85) u118 118),(R u12 Z460 12)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5569 u42 42) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6096 u70 70) u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3232 63),(R Z6731 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u94 Z716 94),Z4822,(R Z7826 u104 104),(R u94 Z716 94)⟩,⟨Z1828,Z5743,Z1828,Z1828⟩,⟨(R u113 Z2621 113),(R Z6216 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3380,Z6869,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,(R Z7074 u85 85),(R u1 Z41 1)⟩,⟨(R Z1046 u22 22),(R (R Z5176 u42 42) u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2049,(R (R Z5841 u42 42) u106 106),Z2049,Z2049⟩,⟨(R Z2884 u24 24),Z6547,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u15 Z305 15),Z3854,(R (R Z7272 u82 82) u104 104),(R u15 Z305 15)⟩,⟨(R u28 Z1395 28),(R (R (R Z5297 u42 42) u84 84) u106 106),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6015,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u28 Z3086 28),Z6654,(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨(R u15 Z525 15),Z4574,(R Z7614 u104 104),(R u15 Z525 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5608 u38 38),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2503,Z6132,Z2503,Z2503⟩,⟨(R u127 Z3256 127),(R Z6754 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4860,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1848,(R (R Z5761 u42 42) u106 106),Z1848,Z1848⟩,⟨Z2665,Z6244,Z2665,Z2665⟩,⟨Z3458,(R Z6891 u70 70),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3729,(R Z7155 u104 104),(R u1 Z104 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5237 u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2121,Z5860,Z2121,Z2121⟩,⟨(R u113 Z2947 113),Z6572,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z357,Z4006,(R (R Z7292 u82 82) u118 118),Z357⟩,⟨(R u28 Z1412 28),Z5461,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2343,(R Z6038 u70 70),Z2343,Z2343⟩,⟨Z3124,Z6680,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4657 u42 42) u106 106),(R Z7753 u104 104),(R u15 Z620 15)⟩,⟨Z1765,(R Z5672 u38 38),Z1765,Z1765⟩,⟨(R u113 Z2528 113),Z6160,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3291 127),(R Z6777 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z4879,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z1891,Z5779,Z1891,Z1891⟩,⟨(R Z2695 u84 84),Z6284,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3506,(R (R Z6913 u70 70) u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z153,Z3761,(R Z7183 u82 82),Z153⟩,⟨Z1273,(R Z5260 u84 84),Z1273,Z1273⟩,⟨Z2223,Z5943,Z2223,Z2223⟩,⟨Z2995,(R Z6603 u104 104),Z2995,Z2995⟩⟩,⟨⟨(R u1 Z420 1),(R Z4210 u84 84),(R Z7382 u104 104),(R u1 Z420 1)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5540,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨Z2383,(R (R Z6075 u70 70) u104 104),Z2383,Z2383⟩,⟨Z3177,Z6706,Z3177,Z3177⟩⟩,⟨⟨Z671,(R Z4770 u84 84),(R Z7794 u118 118),Z671⟩,⟨Z1809,(R Z5722 u38 38),Z1809,Z1809⟩,⟨(R u49 Z2547 49),(R Z6195 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3325,Z6851,Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5063 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1922,(R (R (R Z5798 u38 38) u42 42) u106 106),Z1922,Z1922⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6336 u85 85),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3614,(R (R Z6999 u70 70) u118 118),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R (R Z7016 u70 70) u104 104),(R u1 Z5 1)⟩,⟨(R Z889 u22 22),(R (R Z5108 u42 42) u106 106),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z5803 u38 38),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6347 u85 85),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z164,Z3767,(R (R Z7194 u82 82) u85 85),Z164⟩,⟨Z1287,(R Z5266 u84 84),Z1287,Z1287⟩,⟨Z2235,Z5958,Z2235,Z2235⟩,⟨(R Z3012 u106 106),Z6611,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4226 u42 42) u84 84) u106 106),(R Z7422 u85 85),(R u65 Z434 65)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5548,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R Z2396 u106 106),(R Z6082 u70 70),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R Z3199 u30 30),(R Z6713 u70 70),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4776 u84 84),(R (R Z7801 u104 104) u118 118),(R Z692 u30 30)⟩,⟨Z1817,Z5729,Z1817,Z1817⟩,⟨(R u113 Z2569 113),(R Z6203 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3345,(R Z6856 u104 104),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3665,(R (R Z7046 u82 82) u104 104),(R u65 Z26 65)⟩,⟨Z973,Z5153,Z973,Z973⟩,⟨(R Z2027 u104 104),Z5825,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2847 127),(R Z6443 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3823,(R Z7254 u82 82),(R u65 Z238 65)⟩,⟨(R (R Z1338 u82 82) u92 92),(R (R (R Z5285 u42 42) u84 84) u106 106),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R u12 Z2262 12),Z5998,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u127 Z3056 127),(R Z6639 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4486 u42 42) u106 106),(R (R (R Z7472 u85 85) u104 104) u118 118),(R Z484 u42 42)⟩,⟨Z1606,Z5587,Z1606,Z1606⟩,⟨Z2468,(R Z6103 u82 82),Z2468,Z2468⟩,⟨(R u63 Z3241 63),Z6740,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4842 u42 42) u106 106),(R Z7831 u104 104),(R u15 Z731 15)⟩,⟨Z1833,Z5748,Z1833,Z1833⟩,⟨(R u113 Z2633 113),(R Z6223 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3405,Z6874,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3699,Z7104,(R u65 Z63 65)⟩,⟨(R Z1153 u24 24),(R Z5214 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2054 u38 38),(R (R Z5846 u42 42) u106 106),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2912,Z6556,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z318 15),Z3874,(R (R Z7277 u82 82) u104 104),(R u15 Z318 15)⟩,⟨(R u28 (R u12 Z1400 12) 28),(R Z5307 u84 84),(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨Z2304,(R Z6023 u118 118),Z2304,Z2304⟩,⟨Z3105,Z6663,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4596 u38 38) u42 42) u106 106),(R Z7632 u118 118),(R u79 Z555 79)⟩,⟨(R Z1736 u42 42),Z5627,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2511 49),(R Z6142 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3261 127),(R Z6759 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4865,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1859,Z5766,Z1859,Z1859⟩,⟨Z2670,Z6262,Z2670,Z2670⟩,⟨Z3465,(R Z6896 u70 70),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3739,(R Z7165 u118 118),(R u65 Z118 65)⟩,⟨Z1235,(R Z5244 u84 84),Z1235,Z1235⟩,⟨(R Z2134 u106 106),(R Z5879 u70 70),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2958 113),Z6583,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z376 u24 24),Z4038,(R Z7330 u118 118),(R Z376 u24 24)⟩,⟨Z1464,(R (R Z5514 u42 42) u106 106),Z1464,Z1464⟩,⟨Z2351,(R Z6052 u70 70),Z2351,Z2351⟩,⟨(R u63 Z3140 63),Z6687,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4666 u42 42) u106 106),(R Z7766 u118 118),(R u15 Z632 15)⟩,⟨Z1785,(R (R Z5710 u42 42) u106 106),Z1785,Z1785⟩,⟨(R u113 Z2534 113),Z6168,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3296 127),(R Z6792 u85 85),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4885 u42 42) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1899,Z5785,Z1899,Z1899⟩,⟨Z2700,(R Z6310 u85 85),Z2700,Z2700⟩,⟨Z3540,(R (R Z6925 u70 70) u104 104),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3637,(R (R (R Z7020 u70 70) u104 104) u118 118),(R u1 Z9 1)⟩,⟨Z934,(R (R Z5131 u42 42) u106 106),Z934,Z934⟩,⟨Z1977,(R Z5807 u38 38),Z1977,Z1977⟩,⟨Z2806,Z6412,Z2806,Z2806⟩⟩,⟨⟨(R Z189 u76 76),Z3774,(R Z7217 u82 82),(R Z189 u76 76)⟩,⟨(R u28 Z1292 28),(R (R (R Z5270 u42 42) u84 84) u106 106),(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨Z2240,(R Z5963 u82 82),Z2240,Z2240⟩,⟨(R Z3016 u106 106),Z6620,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4242 u84 84),(R Z7448 u85 85),(R u65 Z446 65)⟩,⟨(R u94 Z1545 94),(R Z5556 u38 38),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R Z2400 u106 106),(R Z6087 u70 70),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u94 Z3210 94),(R Z6723 u70 70),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R Z697 u30 30),(R Z4782 u84 84),(R Z7819 u104 104),(R Z697 u30 30)⟩,⟨Z1821,(R (R Z5733 u42 42) u106 106),Z1821,Z1821⟩,⟨Z2594,(R (R Z6207 u82 82) u104 104),Z2594,Z2594⟩,⟨Z3357,Z6862,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,(R Z7050 u82 82),(R u65 Z34 65)⟩,⟨Z980,Z5166,Z980,Z980⟩,⟨Z2036,Z5830,Z2036,Z2036⟩,⟨Z2855,Z6536,Z2855,Z2855⟩⟩,⟨⟨(R Z269 u38 38),Z3831,(R Z7259 u82 82),(R Z269 u38 38)⟩,⟨Z1381,(R Z5290 u84 84),Z1381,Z1381⟩,⟨Z2276,(R Z6003 u104 104),Z2276,Z2276⟩,⟨(R u127 Z3063 127),(R Z6644 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4526 u42 42) u106 106),(R Z7590 u104 104),(R (R Z508 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5600,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2477,(R Z6110 u85 85),Z2477,Z2477⟩,⟨(R u127 Z3249 127),Z6744,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4852 u42 42) u106 106),(R Z7840 u118 118),(R u15 Z737 15)⟩,⟨Z1837,(R Z5753 u38 38),Z1837,Z1837⟩,⟨Z2645,(R (R Z6228 u82 82) u118 118),Z2645,Z2645⟩,⟨Z3420,Z6878,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z88,Z3706,(R Z7138 u104 104),Z88⟩,⟨Z1174,(R Z5225 u84 84),Z1174,Z1174⟩,⟨Z2099,(R (R Z5852 u42 42) u106 106),Z2099,Z2099⟩,⟨(R u49 Z2921 49),(R Z6563 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3880,(R Z7283 u82 82),(R u79 Z334 79)⟩,⟨(R u28 (R u12 Z1404 12) 28),Z5418,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨Z2327,Z6028,Z2327,Z2327⟩,⟨Z3114,(R Z6668 u118 118),Z3114,Z3114⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R Z4611 u38 38),Z7740,(R u28 (R u12 Z568 12) 28)⟩,⟨Z1754,Z5643,Z1754,Z1754⟩,⟨(R u49 Z2520 49),Z6148,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3266 63),(R Z6763 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4871 u38 38),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1866 u104 104),(R (R Z5770 u42 42) u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2679,Z6270,Z2679,Z2679⟩,⟨Z3491,(R (R Z6901 u70 70) u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3746,(R Z7172 u118 118),(R u65 Z129 65)⟩,⟨Z1247,(R Z5248 u84 84),Z1247,Z1247⟩,⟨Z2203,Z5915,Z2203,Z2203⟩,⟨(R Z2986 u42 42),Z6591,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u88 Z385 88),Z4145,Z7359,(R u88 Z385 88)⟩,⟨(R u94 Z1479 94),Z5528,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6066 u70 70),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3154 127),(R Z6694 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4710,(R Z7777 u104 104),(R u79 Z648 79)⟩,⟨Z1789,Z5714,Z1789,Z1789⟩,⟨(R u113 Z2540 113),(R (R Z6174 u82 82) u85 85),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3300 127),(R Z6841 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4892,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1906,(R Z5791 u38 38),Z1906,Z1906⟩,⟨(R u49 Z2707 49),(R Z6318 u85 85),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3560,(R Z6961 u70 70),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3644,(R Z7026 u70 70),(R u1 Z16 1)⟩,⟨Z960,Z5143,Z960,Z960⟩,⟨Z2001,(R Z5814 u38 38),Z2001,Z2001⟩,⟨(R u63 Z2820 63),Z6428,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3799,(R Z7222 u82 82),(R (R Z193 u76 76) u84 84)⟩,⟨(R u28 Z1302 28),(R Z5275 u84 84),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2248,(R Z5970 u85 85),Z2248,Z2248⟩,⟨(R u63 Z3025 63),Z6627,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4378,(R (R Z7461 u85 85) u104 104),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5566 u42 42) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6092 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u94 Z3219 94),(R Z6727 u70 70),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u94 Z709 94),(R Z4817 u38 38),(R Z7823 u104 104),(R u94 Z709 94)⟩,⟨Z1825,(R (R Z5737 u42 42) u106 106),Z1825,Z1825⟩,⟨(R u49 Z2608 49),(R Z6212 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3375,(R Z6866 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3688,(R Z7061 u104 104),(R u1 Z38 1)⟩,⟨(R u28 Z990 28),(R (R Z5173 u42 42) u106 106),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2040,(R (R Z5838 u42 42) u106 106),Z2040,Z2040⟩,⟨Z2871,(R Z6543 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3847,(R (R Z7265 u82 82) u104 104),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1390 u92 92),(R (R (R Z5294 u42 42) u84 84) u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2291 u76 76) u106 106),Z6009,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u28 Z3080 28),(R (R Z6648 u104 104) u118 118),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z512,(R Z4554 u38 38),(R Z7605 u104 104),Z512⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5605,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2493,Z6120,Z2493,Z2493⟩,⟨(R u127 Z3253 127),(R Z6748 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4857,(R Z7846 u118 118),(R u79 Z743 79)⟩,⟨Z1844,(R Z5757 u38 38),Z1844,Z1844⟩,⟨Z2660,(R Z6234 u85 85),Z2660,Z2660⟩,⟨Z3452,Z6882,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3725,(R Z7152 u104 104),(R u1 Z101 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5231 u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2107 u42 42),Z5857,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2940 113),Z6568,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3886,(R Z7287 u82 82),(R u79 Z346 79)⟩,⟨(R u28 Z1409 28),(R Z5455 u38 38),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2339,(R (R Z6034 u70 70) u82 82),Z2339,Z2339⟩,⟨(R Z3121 u92 92),Z6675,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z4638,(R Z7750 u104 104),(R u28 (R u12 Z581 12) 28)⟩,⟨Z1761,Z5659,Z1761,Z1761⟩,⟨(R u113 Z2525 113),Z6156,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3272 63),Z6774,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4876 u42 42) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1871,Z5774,Z1871,Z1871⟩,⟨Z2687,Z6278,Z2687,Z2687⟩,⟨Z3498,(R (R (R Z6910 u70 70) u82 82) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3758,(R Z7179 u82 82),(R u12 Z146 12)⟩,⟨Z1264,(R Z5254 u84 84),Z1264,Z1264⟩,⟨Z2214,Z5935,Z2214,Z2214⟩,⟨(R Z2990 u42 42),Z6599,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u1 Z408 1),Z4178,(R Z7378 u104 104),(R u1 Z408 1)⟩,⟨(R u94 Z1527 94),(R (R Z5535 u42 42) u106 106),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2377,(R Z6071 u70 70),Z2377,Z2377⟩,⟨(R u127 Z3165 127),Z6700,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4758,(R Z7781 u104 104),(R u79 Z659 79)⟩,⟨Z1799,(R (R (R Z5718 u38 38) u42 42) u106 106),Z1799,Z1799⟩,⟨(R u49 Z2544 49),(R Z6183 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3320,Z6847,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4899,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1918,(R Z5795 u38 38),Z1918,Z1918⟩,⟨(R u49 Z2719 49),(R (R Z6324 u85 85) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3595,(R (R Z6994 u70 70) u104 104),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R Z7040 u82 82),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),Z5147,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2016,(R (R Z5820 u42 42) u106 106),Z2016,Z2016⟩,⟨(R u127 Z2837 127),Z6436,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3813,(R Z7248 u82 82),(R u1 Z201 1)⟩,⟨(R u94 Z1320 94),(R (R Z5281 u38 38) u84 84),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u12 Z2252 12),Z5991,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u127 Z3045 127),(R Z6634 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u12 Z462 12),Z4426,(R Z7467 u85 85),(R u12 Z462 12)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5570 u42 42) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6098 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3234 63),Z6732,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z719 u70 70),Z4823,(R Z7827 u104 104),(R Z719 u70 70)⟩,⟨Z1829,Z5744,Z1829,Z1829⟩,⟨(R u113 Z2622 113),(R Z6218 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3392,Z6870,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3692,(R (R Z7075 u85 85) u104 104),(R u1 Z42 1)⟩,⟨(R Z1048 u22 22),(R (R Z5177 u42 42) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2050,(R (R Z5842 u42 42) u106 106),Z2050,Z2050⟩,⟨(R Z2885 u24 24),Z6548,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u15 Z308 15),Z3861,(R (R Z7273 u82 82) u104 104),(R u15 Z308 15)⟩,⟨(R u28 Z1396 28),(R Z5299 u84 84),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2295,Z6016,Z2295,Z2295⟩,⟨(R u28 Z3087 28),Z6655,(R u28 Z3087 28),(R u28 Z3087 28)⟩⟩,⟨⟨(R u15 Z530 15),Z4578,(R Z7615 u104 104),(R u15 Z530 15)⟩,⟨Z1712,(R Z5621 u38 38),Z1712,Z1712⟩,⟨(R Z2504 u104 104),Z6135,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3257 127),(R Z6755 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4861 u42 42) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1852,Z5762,Z1852,Z1852⟩,⟨Z2666,Z6254,Z2666,Z2666⟩,⟨Z3460,(R Z6892 u70 70),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z113,Z3732,(R (R Z7156 u104 104) u118 118),Z113⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5238 u38 38) u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2122,Z5863,Z2122,Z2122⟩,⟨(R u113 Z2952 113),(R Z6575 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z360,Z4010,(R Z7299 u85 85),Z360⟩,⟨(R u28 (R u12 Z1413 12) 28),(R (R Z5489 u42 42) u106 106),(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨Z2344,(R Z6040 u70 70),Z2344,Z2344⟩,⟨(R u63 Z3125 63),(R Z6682 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4658 u42 42) u106 106),Z7759,(R u15 Z621 15)⟩,⟨Z1770,(R (R Z5689 u42 42) u106 106),Z1770,Z1770⟩,⟨(R u113 Z2529 113),(R Z6162 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3292 127),Z6778,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z4880,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R Z1892 u38 38),Z5780,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2696 u84 84),(R Z6286 u118 118),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3517,(R (R Z6914 u70 70) u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3762,(R Z7184 u82 82),(R u12 Z158 12)⟩,⟨Z1282,(R (R (R Z5261 u42 42) u84 84) u106 106),Z1282,Z1282⟩,⟨Z2224,Z5951,Z2224,Z2224⟩,⟨Z2998,(R Z6604 u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u1 Z421 1),(R Z4213 u84 84),Z7389,(R u1 Z421 1)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z5542 u38 38),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨Z2388,(R (R Z6076 u70 70) u104 104),Z2388,Z2388⟩,⟨Z3182,Z6707,Z3182,Z3182⟩⟩,⟨⟨Z676,(R Z4771 u84 84),Z7795,Z676⟩,⟨Z1812,(R Z5723 u38 38),Z1812,Z1812⟩,⟨(R u49 Z2548 49),(R Z6196 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3326,Z6852,Z3326,Z3326⟩⟩,⟨⟨(R Z885 u22 22),(R Z5065 u84 84),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1923,(R (R (R Z5799 u38 38) u42 42) u106 106),Z1923,Z1923⟩,⟨Z2755,(R Z6339 u85 85),Z2755,Z2755⟩,⟨Z3615,(R Z7000 u70 70),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,(R (R Z7017 u70 70) u104 104),(R u1 Z6 1)⟩,⟨Z917,Z5111,Z917,Z917⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z5804 u38 38),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6348 u85 85),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z174,Z3769,(R (R (R Z7195 u82 82) u85 85) u104 104),Z174⟩,⟨Z1288,(R Z5267 u84 84),Z1288,Z1288⟩,⟨Z2236,Z5959,Z2236,Z2236⟩,⟨Z3013,Z6612,Z3013,Z3013⟩⟩,⟨⟨(R u65 Z437 65),(R Z4233 u84 84),(R Z7445 u85 85),(R u65 Z437 65)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z5551 u38 38),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R Z2397 u106 106),(R Z6083 u70 70),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R Z3200 u30 30),(R (R Z6714 u70 70) u82 82),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z694 u30 30),(R (R (R Z4777 u42 42) u84 84) u106 106),(R Z7802 u104 104),(R Z694 u30 30)⟩,⟨Z1818,Z5730,Z1818,Z1818⟩,⟨(R u113 Z2570 113),(R Z6204 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3351,Z6857,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3666,(R Z7047 u82 82),(R u65 Z28 65)⟩,⟨Z974,(R (R (R Z5158 u38 38) u42 42) u106 106),Z974,Z974⟩,⟨(R Z2028 u104 104),Z5826,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2849 127),(R Z6444 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3826,(R (R Z7255 u82 82) u118 118),(R (R Z244 u70 70) u85 85)⟩,⟨Z1341,(R Z5287 u84 84),Z1341,Z1341⟩,⟨(R Z2263 u42 42),Z5999,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3057 127),(R Z6640 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z502,Z4502,(R (R Z7473 u85 85) u104 104),Z502⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5591 u42 42) u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2469,(R Z6104 u82 82),Z2469,Z2469⟩,⟨(R u63 Z3244 63),(R Z6741 u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4849,(R (R Z7832 u104 104) u118 118),(R u15 Z732 15)⟩,⟨Z1834,Z5749,Z1834,Z1834⟩,⟨(R u113 Z2634 113),(R Z6224 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3412,Z6875,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3701,Z7106,(R u65 Z65 65)⟩,⟨(R Z1154 u24 24),(R (R (R Z5215 u42 42) u84 84) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2083,(R (R Z5847 u42 42) u106 106),Z2083,Z2083⟩,⟨(R u49 Z2914 49),Z6559,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3875,(R Z7280 u82 82),(R u15 Z320 15)⟩,⟨(R u28 Z1401 28),(R Z5308 u84 84),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2318,(R Z6024 u118 118),Z2318,Z2318⟩,⟨Z3108,Z6664,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z556 79),(R Z4602 u38 38),(R Z7734 u104 104),(R u79 Z556 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5634 u42 42) u106 106),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2514 49),(R Z6143 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3263 127),(R Z6760 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4867,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1860,Z5767,Z1860,Z1860⟩,⟨Z2671,Z6264,Z2671,Z2671⟩,⟨Z3467,(R Z6897 u70 70),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3741,Z7166,(R u65 Z126 65)⟩,⟨Z1236,(R Z5245 u84 84),Z1236,Z1236⟩,⟨Z2135,Z5882,Z2135,Z2135⟩,⟨Z2961,Z6584,Z2961,Z2961⟩⟩,⟨⟨(R Z377 u24 24),Z4042,Z7331,(R Z377 u24 24)⟩,⟨Z1465,Z5517,Z1465,Z1465⟩,⟨Z2352,(R Z6062 u70 70),Z2352,Z2352⟩,⟨(R u127 Z3151 127),Z6688,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4670 u42 42) u106 106),Z7767,(R u15 Z634 15)⟩,⟨Z1786,Z5711,Z1786,Z1786⟩,⟨(R u113 Z2536 113),(R Z6170 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3297 127),(R Z6811 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4886 u42 42) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1900,Z5786,Z1900,Z1900⟩,⟨(R u49 Z2701 49),(R Z6311 u85 85),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3542,(R Z6929 u70 70),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3639,(R (R Z7021 u70 70) u104 104),(R u1 Z11 1)⟩,⟨Z936,Z5138,Z936,Z936⟩,⟨Z1978,(R Z5808 u38 38),Z1978,Z1978⟩,⟨(R u63 Z2808 63),Z6416,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z190 u84 84),Z3793,(R Z7218 u82 82),(R Z190 u84 84)⟩,⟨Z1296,(R Z5271 u84 84),Z1296,Z1296⟩,⟨Z2241,(R Z5964 u82 82),Z2241,Z2241⟩,⟨(R Z3017 u106 106),(R Z6622 u118 118),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4246 u84 84),(R Z7452 u85 85),(R u65 Z447 65)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R (R Z5559 u42 42) u106 106),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨Z2401,(R Z6088 u70 70),Z2401,Z2401⟩,⟨(R u94 Z3213 94),(R (R Z6724 u70 70) u104 104),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4783 u84 84),(R Z7820 u104 104),(R u94 Z703 94)⟩,⟨Z1822,(R (R Z5734 u42 42) u106 106),Z1822,Z1822⟩,⟨(R u49 Z2596 49),(R (R Z6208 u82 82) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3359,(R Z6863 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3682,(R (R Z7051 u82 82) u118 118),Z35⟩,⟨(R u28 Z984 28),Z5167,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2037,Z5832,Z2037,Z2037⟩,⟨Z2859,Z6539,Z2859,Z2859⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3832,(R Z7260 u82 82),(R (R Z270 u22 22) u38 38)⟩,⟨Z1382,(R Z5291 u84 84),Z1382,Z1382⟩,⟨Z2285,(R Z6004 u104 104),Z2285,Z2285⟩,⟨Z3068,(R (R Z6645 u104 104) u118 118),Z3068,Z3068⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4538,(R Z7595 u118 118),(R (R Z509 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5601 u42 42) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2478,(R Z6111 u85 85),Z2478,Z2478⟩,⟨(R u127 Z3250 127),Z6745,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4854,Z7841,(R u15 Z739 15)⟩,⟨Z1838,(R (R (R Z5754 u38 38) u42 42) u106 106),Z1838,Z1838⟩,⟨Z2647,(R Z6230 u82 82),Z2647,Z2647⟩,⟨Z3433,(R Z6879 u118 118),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3716,Z7142,(R u1 Z90 1)⟩,⟨(R Z1181 u85 85),(R (R Z5226 u38 38) u84 84),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2102,Z5853,Z2102,Z2102⟩,⟨(R u49 Z2927 49),(R Z6564 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3881,(R Z7284 u82 82),(R u79 Z335 79)⟩,⟨(R u28 Z1405 28),(R (R Z5424 u42 42) u106 106),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2329,(R Z6030 u70 70),Z2329,Z2329⟩,⟨Z3118,Z6671,Z3118,Z3118⟩⟩,⟨⟨(R u28 (R u12 Z577 12) 28),(R (R Z4621 u42 42) u106 106),(R Z7741 u104 104),(R u28 (R u12 Z577 12) 28)⟩,⟨Z1757,Z5653,Z1757,Z1757⟩,⟨(R u49 Z2521 49),Z6150,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3267 63),(R Z6764 u85 85),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4872 u38 38),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1867 u104 104),(R (R Z5771 u42 42) u106 106),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2681,Z6272,Z2681,Z2681⟩,⟨Z3493,(R (R Z6907 u70 70) u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3747,(R (R Z7173 u82 82) u85 85),(R u65 Z130 65)⟩,⟨Z1248,(R (R Z5249 u38 38) u84 84),Z1248,Z1248⟩,⟨Z2204,Z5922,Z2204,Z2204⟩,⟨Z2987,Z6592,Z2987,Z2987⟩⟩,⟨⟨(R u88 Z396 88),Z4158,Z7361,(R u88 Z396 88)⟩,⟨(R u94 Z1480 94),Z5532,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6067 u70 70),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3162 127),(R Z6695 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4722,(R Z7778 u104 104),(R u79 Z656 79)⟩,⟨Z1796,Z5715,Z1796,Z1796⟩,⟨Z2541,(R (R Z6175 u82 82) u85 85),Z2541,Z2541⟩,⟨Z3317,Z6843,Z3317,Z3317⟩⟩,⟨⟨(R Z810 u76 76),Z4894,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1907,(R Z5792 u38 38),Z1907,Z1907⟩,⟨(R u49 Z2712 49),(R Z6320 u85 85),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3585,(R (R Z6964 u70 70) u104 104),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,(R Z7027 u70 70),(R u1 Z18 1)⟩,⟨Z961,Z5144,Z961,Z961⟩,⟨Z2002,(R (R Z5817 u42 42) u106 106),Z2002,Z2002⟩,⟨(R u63 Z2824 63),Z6430,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z194,Z3800,(R Z7224 u82 82),Z194⟩,⟨(R u28 Z1303 28),(R Z5276 u84 84),(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨(R u12 Z2249 12),(R Z5972 u85 85),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u63 Z3030 63),Z6628,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z455,(R (R Z4395 u42 42) u106 106),(R Z7463 u85 85),Z455⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5567 u42 42) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6094 u70 70) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u94 Z3222 94),(R Z6728 u70 70),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z710,Z4818,(R Z7824 u104 104),Z710⟩,⟨Z1826,Z5738,Z1826,Z1826⟩,⟨(R u49 Z2609 49),(R Z6214 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3376,(R (R Z6867 u104 104) u118 118),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3689,Z7065,(R u1 Z39 1)⟩,⟨Z1037,(R (R Z5174 u42 42) u106 106),Z1037,Z1037⟩,⟨Z2047,(R (R Z5839 u42 42) u106 106),Z2047,Z2047⟩,⟨(R Z2882 u24 24),(R Z6544 u104 104),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z300,Z3848,(R Z7266 u82 82),Z300⟩,⟨(R Z1392 u92 92),(R (R (R Z5295 u42 42) u84 84) u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6011,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3082,(R Z6651 u104 104),Z3082,Z3082⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4558,(R Z7612 u104 104),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5606,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2501 u104 104),Z6130,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3254 127),(R (R Z6749 u82 82) u85 85),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4858,(R Z7852 u118 118),(R u79 Z744 79)⟩,⟨Z1846,(R Z5758 u38 38),Z1846,Z1846⟩,⟨Z2663,(R Z6236 u85 85),Z2663,Z2663⟩,⟨Z3455,(R Z6883 u118 118),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3726,(R Z7153 u104 104),(R u1 Z102 1)⟩,⟨(R u88 Z1216 88),(R Z5234 u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2108 u42 42),Z5858,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2943 113),Z6570,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z353,Z3979,(R (R Z7290 u82 82) u118 118),Z353⟩,⟨(R u28 (R u12 Z1410 12) 28),(R (R Z5457 u42 42) u106 106),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨Z2341,(R (R Z6035 u70 70) u82 82),Z2341,Z2341⟩,⟨(R Z3122 u92 92),Z6676,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R (R Z4653 u42 42) u106 106),(R Z7751 u104 104),(R u28 (R u12 Z585 12) 28)⟩,⟨(R Z1762 u106 106),Z5660,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2526 113),Z6158,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3273 63),Z6775,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4877,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1885,Z5775,Z1885,Z1885⟩,⟨Z2690,Z6280,Z2690,Z2690⟩,⟨Z3500,(R (R Z6911 u70 70) u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z147,Z3759,(R (R Z7181 u82 82) u104 104),Z147⟩,⟨Z1265,(R Z5258 u84 84),Z1265,Z1265⟩,⟨Z2217,Z5938,Z2217,Z2217⟩,⟨(R Z2991 u42 42),Z6600,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4198 u84 84),(R Z7380 u104 104),(R u1 Z414 1)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5538,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨Z2378,(R Z6072 u70 70),Z2378,Z2378⟩,⟨(R u127 Z3166 127),(R Z6703 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4761 u42 42) u106 106),Z7784,(R u79 Z660 79)⟩,⟨Z1800,(R Z5719 u38 38),Z1800,Z1800⟩,⟨(R u49 Z2545 49),(R Z6184 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3321,(R Z6849 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4900,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1919,(R (R (R Z5796 u38 38) u42 42) u106 106),Z1919,Z1919⟩,⟨(R u113 Z2738 113),(R Z6330 u85 85),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3596,(R Z6995 u70 70),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3654,(R Z7043 u82 82),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),Z5149,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2019,(R (R Z5821 u42 42) u106 106),Z2019,Z2019⟩,⟨(R u127 Z2840 127),Z6438,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3814,(R (R Z7250 u82 82) u104 104),(R u1 Z211 1)⟩,⟨(R u94 Z1321 94),(R (R Z5282 u38 38) u84 84),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2259,Z5992,Z2259,Z2259⟩,⟨(R u127 Z3049 127),(R Z6635 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z465,(R (R Z4442 u42 42) u106 106),(R (R Z7469 u85 85) u104 104),Z465⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5571 u42 42) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6099 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3235 63),(R Z6733 u85 85),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4828,(R (R Z7828 u104 104) u118 118),(R u15 Z726 15)⟩,⟨Z1830,Z5745,Z1830,Z1830⟩,⟨(R u113 Z2623 113),(R Z6219 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3395,Z6871,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3694,(R Z7081 u85 85),(R u1 Z43 1)⟩,⟨Z1129,Z5179,Z1129,Z1129⟩,⟨(R Z2051 u38 38),(R (R Z5843 u42 42) u106 106),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u88 Z2892 88),Z6551,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z309 15),Z3866,(R (R Z7274 u82 82) u104 104),(R u15 Z309 15)⟩,⟨(R u28 (R u12 Z1397 12) 28),(R Z5302 u84 84),(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨Z2300,Z6019,Z2300,Z2300⟩,⟨(R u28 Z3091 28),Z6656,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4590 u38 38),(R (R Z7616 u104 104) u118 118),(R u15 Z531 15)⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5622 u38 38),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R Z2505 u104 104),Z6136,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3258 127),(R Z6756 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4862,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1853,Z5763,Z1853,Z1853⟩,⟨Z2667,Z6255,Z2667,Z2667⟩,⟨Z3462,(R Z6893 u70 70),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,(R Z7157 u104 104),(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5239 u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2130 u106 106),Z5864,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2953 113),(R Z6576 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z364,Z4018,(R Z7304 u85 85),Z364⟩,⟨(R u28 (R u12 Z1414 12) 28),Z5509,(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨Z2345,(R (R Z6042 u70 70) u85 85),Z2345,Z2345⟩,⟨(R u63 Z3127 63),(R Z6683 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4659 u42 42) u106 106),Z7760,(R u15 Z622 15)⟩,⟨Z1774,(R (R Z5692 u42 42) u106 106),Z1774,Z1774⟩,⟨(R u113 Z2530 113),(R Z6163 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3293 127),(R Z6785 u85 85),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4882,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1893 u38 38),Z5781,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2697 u84 84),(R Z6288 u118 118),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3524,(R (R (R Z6915 u70 70) u82 82) u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3763,(R Z7185 u82 82),(R u12 Z159 12)⟩,⟨Z1283,(R Z5262 u84 84),Z1283,Z1283⟩,⟨Z2229,(R Z5954 u70 70),Z2229,Z2229⟩,⟨Z3002,Z6607,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z424 1),(R Z4214 u84 84),(R Z7395 u118 118),(R u1 Z424 1)⟩,⟨(R u94 Z1536 94),Z5543,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2389,(R Z6078 u70 70),Z2389,Z2389⟩,⟨Z3188,Z6708,Z3188,Z3188⟩⟩,⟨⟨Z682,(R Z4773 u84 84),(R Z7797 u104 104),Z682⟩,⟨Z1813,(R (R Z5725 u42 42) u106 106),Z1813,Z1813⟩,⟨(R u49 Z2549 49),(R Z6198 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3327,Z6853,Z3327,Z3327⟩⟩,⟨⟨(R Z886 u22 22),(R (R (R Z5066 u42 42) u84 84) u106 106),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1955,(R (R (R Z5800 u38 38) u42 42) u106 106),Z1955,Z1955⟩,⟨Z2764,(R Z6340 u85 85),Z2764,Z2764⟩,⟨Z3617,(R (R Z7002 u70 70) u104 104),Z3617,Z3617⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33991 ok33991)
