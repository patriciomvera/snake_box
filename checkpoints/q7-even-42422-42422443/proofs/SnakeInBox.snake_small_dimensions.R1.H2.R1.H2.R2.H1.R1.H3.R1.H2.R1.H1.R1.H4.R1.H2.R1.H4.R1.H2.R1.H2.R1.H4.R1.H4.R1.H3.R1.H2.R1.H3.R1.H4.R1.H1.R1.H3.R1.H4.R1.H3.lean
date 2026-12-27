import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s32214 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539313) (lf 972885283597484082) (lf 57349)) (node (lf 1581217) (lf 7379481339386699038744) (lf 1581217) (lf 1581217)) (node (lf 63227757748243) (lf 1117005965339246668) (lf 63227757748243) (lf 63227757748243)) (node (lf 66528306077753) (lf 882798990016725000) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 42333143932933) (lf 1135014318682636312) (lf 972892980850081852) (lf 42333143932933)) (node (lf 16443220147) (lf 7084369465202851627036) (lf 16443220147) (lf 16443220147)) (node (lf 121510733373595) (lf 105012756152332) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445872510601273245884) (lf 7231790286609372577804) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10182981044251920580612) (lf 927851479636181027) (lf 1062968273408983122) (lf 10182981044251920580612)) (node (lf 1135012671898730652) (lf 900815588086579246) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047274535) (lf 1062942977796333610) (lf 7047274535) (lf 7047274535)) (node (lf 3195157) (lf 990910674673303564) (lf 3195157) (lf 3195157))) (node (node (lf 85835946946058649289785356) (lf 9297861653864642740240) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1477237857281687620) (lf 9298059835337991585850) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16040714415) (lf 111057654505546) (lf 16040714415) (lf 16040714415)) (node (lf 3260741) (lf 97860293378086) (lf 3260741) (lf 3260741)))) (node (node (node (lf 872488965) (lf 3375485) (lf 118759872757816) (lf 872488965)) (node (lf 129204361715851) (lf 837753099212242968) (lf 129204361715851) (lf 129204361715851)) (node (lf 46734814781461) (lf 981897974504915022) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615707) (lf 108856349229064) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956875) (lf 878301994572759086) (lf 8707755023276515573828) (lf 9731956875)) (node (lf 104465887019158) (lf 864776895999770652) (lf 104465887019158) (lf 104465887019158)) (node (lf 68725718605853) (lf 1062926485121916940) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056383) (lf 6567806579146423091212) (lf 2056383) (lf 2056383))) (node (node (lf 10268893319) (lf 136352529055820) (lf 9003074078436385194076) (lf 10268893319)) (node (lf 12953559201) (lf 1116988373153251374) (lf 12953559201) (lf 12953559201)) (node (lf 7315742795) (lf 14497079352) (lf 7315742795) (lf 7315742795)) (node (lf 3359007) (lf 6936741465019331723284) (lf 3359007) (lf 3359007))) (node (node (lf 121506572181645) (lf 837748701165731856) (lf 121506572181645) (lf 121506572181645)) (node (lf 99740291233317385788735498) (lf 8043681241621995257920) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2105585) (lf 129756869156972) (lf 2105585) (lf 2105585)) (node (lf 3391821) (lf 107759119400998) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13745036271621) (lf 117660831105059) (lf 1062958370958917688) (lf 13745036271621)) (node (lf 25841409253391) (lf 8855337958876459368472) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804116164807) (lf 76972189384712) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732084829) (lf 1098981670956531720) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1224996691971768328) (lf 900827140072210486) (lf 1098997069488488516) (lf 1224996691971768328)) (node (lf 94905178124558541550600218) (lf 981870486714155036) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 118757188689940) (lf 778319) (lf 778319)) (node (lf 17249018097) (lf 945832893065134092) (lf 17249018097) (lf 17249018097))) (node (node (lf 10330428900450345598984) (lf 1135024766928781398) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 97926681115943860034904130) (lf 9150449851752004452406) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 62129722712141) (lf 103361072848956) (lf 62129722712141) (lf 62129722712141)) (node (lf 3522861) (lf 7305793440084505690132) (lf 3522861) (lf 3522861))) (node (node (lf 778267) (lf 9298059812248247402512) (lf 778267) (lf 778267)) (node (lf 59928551661581) (lf 1116998268757901376) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007157) (lf 1099008059235991647) (lf 2007157) (lf 2007157)) (node (lf 3473751) (lf 93465468141610) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13624254603) (lf 1135014318145765392) (lf 7305793462074738245692) (lf 13624254603)) (node (lf 131954281660560) (lf 1116976278525345816) (lf 131954281660560) (lf 131954281660560)) (node (lf 16711884953) (lf 115455096930312) (lf 16711884953) (lf 16711884953)) (node (lf 139105067180221) (lf 990907372917112840) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12013707411) (lf 1080971125435793466) (lf 9003002008747719229510) (lf 12013707411)) (node (lf 8389107771) (lf 9298239962830412316700) (lf 8389107771) (lf 8389107771)) (node (lf 1925351) (lf 14496292902) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 972885281047347212) (lf 3350935) (lf 3350935))) (node (node (lf 12550643867) (lf 7895891089861657165840) (lf 12550643867) (lf 12550643867)) (node (lf 98531217821732469624815622) (lf 1116992771199762486) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16913400045) (lf 1098986074036666436) (lf 16913400045) (lf 16913400045)) (node (lf 3391803) (lf 945837292588253204) (lf 3391803) (lf 3391803))) (node (node (lf 855771900466610318) (lf 9150666003643397701648) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 131405532717255) (lf 9298086864632337252424) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147495) (lf 81367618715656) (lf 8121147495) (lf 8121147495)) (node (lf 3162467) (lf 1062968270724628522) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 548869) (lf 3309941) (lf 9002893911361545863218) (lf 548869)) (node (lf 56628540137479) (lf 9297942723055982067736) (lf 56628540137479) (lf 56628540137479)) (node (lf 102158438020455122562727954) (lf 131948912214092) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872528070710259417144) (lf 97860293378056) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 85771571798154) (lf 878307490923020316) (lf 118759873118268) (lf 85771571798154)) (node (lf 1548437) (lf 8855256896282189807644) (lf 1548437) (lf 1548437)) (node (lf 138003407790235) (lf 882810539720867852) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056863) (lf 8117234002149041668108) (lf 1056863) (lf 1056863))) (node (node (lf 10537312403) (lf 963880284506996808) (lf 9003002015344788996178) (lf 10537312403)) (node (lf 516151) (lf 9150485876150976970798) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 118760075051058) (lf 16040911047) (lf 16040911047)) (node (lf 3375385) (lf 990868890815528972) (lf 3375385) (lf 3375385))) (node (node (lf 85837127663780156267462668) (lf 7895990169053459496976) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 119310502125765) (lf 1135009369000869946) (lf 119310502125765) (lf 119310502125765)) (node (lf 70926084186217) (lf 118761350226002) (lf 70926084186217) (lf 70926084186217)) (node (lf 3211591) (lf 115454224302118) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630618117) (lf 3473789) (lf 1098981670956531768) (lf 4630618117)) (node (lf 128655344099466) (lf 7379562404179991855128) (lf 128655344099466) (lf 128655344099466)) (node (lf 64327672045589) (lf 8043744299713359953998) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980599027) (lf 120952453529608) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892706443) (lf 107214061273134) (lf 8117477227315245695044) (lf 13892706443)) (node (lf 35737953558553) (lf 9298023790048298139676) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718491165) (lf 81370236108820) (lf 68725718491165) (lf 68725718491165)) (node (lf 1153058960071049406) (lf 765688909446594572) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 14429642899) (lf 981897981551394894) (lf 14429642899) (lf 14429642899)) (node (lf 565315) (lf 9298276001523035996206) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 6980100152) (lf 16040960235) (lf 16040960235)) (node (lf 3490079) (lf 909808493555810324) (lf 3490079) (lf 3490079))) (node (node (lf 8117288054694580748428) (lf 7379562399781945344016) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 981897982089117834) (lf 927847081589702720) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8255332403) (lf 134154915053663) (lf 8255332403) (lf 8255332403)) (node (lf 3408207) (lf 1098999263142838310) (lf 3408207) (lf 3408207)))) (node (node (node (lf 9740205138888510980100) (lf 878301992559493136) (lf 118761349333048) (lf 9740205138888510980100)) (node (lf 11745452175) (lf 83568521478168) (lf 11745452175) (lf 11745452175)) (node (lf 972895731106496662) (lf 6375653384) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 68727329366077) (lf 990899676335603720) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10805715085) (lf 963877534855512118) (lf 1062957271447568452) (lf 10805715085)) (node (lf 138001260109995) (lf 927827290783072284) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810593) (lf 1062954525352886292) (lf 1810593) (lf 1810593)) (node (lf 17248952513) (lf 1062926485121597452) (lf 17248952513) (lf 17248952513))) (node (node (lf 972865490711134356) (lf 1117024662070427760) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 97926681115943859833552900) (lf 900819986669961270) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7584194661) (lf 1062952873400983612) (lf 7584194661) (lf 7584194661)) (node (lf 3457327) (lf 8117450179329202356244) (lf 3457327) (lf 3457327))) (node (node (lf 778255) (lf 1080943082922934288) (lf 778255) (lf 778255)) (node (lf 12249124504285601103884) (lf 9298239982621621616704) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 66528306045013) (lf 801717702841434120) (lf 66528306045013) (lf 66528306045013)) (node (lf 3391835) (lf 972880885014036522) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13624369291) (lf 878304192119652376) (lf 8117450201319434911804) (lf 13624369291)) (node (lf 11289668611578869858322) (lf 9298140881439586730008) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 51133398278219) (lf 120952655151112) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224653533) (lf 14496366600) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12013756563) (lf 900827140743299136) (lf 8117513259410799607882) (lf 12013756563)) (node (lf 68723839311901) (lf 819750794793762862) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925315) (lf 129755190755366) (lf 1925315) (lf 1925315)) (node (lf 3293449) (lf 9002893890470824935436) (lf 3293449) (lf 3293449))) (node (node (lf 12550627467) (lf 9297843639466133225488) (lf 12550627467) (lf 12550627467)) (node (lf 127008023109831) (lf 7379562422871689527354) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211023) (lf 945864779774967878) (lf 7584211023) (lf 7584211023)) (node (lf 3522875) (lf 1062968269248233492) (lf 3522875) (lf 3522875))) (node (node (lf 2214797329) (lf 6862891440528599253016) (lf 2214797329) (lf 2214797329)) (node (lf 1695889) (lf 1135017065582329928) (lf 1695889) (lf 1695889)) (node (lf 7986667575) (lf 945837291111350280) (lf 7986667575) (lf 7986667575)) (node (lf 3178857) (lf 846774590507515954) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 118759202029618) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 819738700165857304) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 981902380672499858) (lf 1080981565829988428) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1153058410315284696) (lf 945853783786012680) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1171471) (lf 107212853313564) (lf 8707854098070271393852) (lf 1171471)) (node (lf 134153036513428) (lf 837755297698627612) (lf 134153036513428) (lf 134153036513428)) (node (lf 1126020867820175514) (lf 945860934504169484) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 909407) (lf 765688905285812236) (lf 909407) (lf 909407))) (node (node (lf 1677910035) (lf 1135017065582231587) (lf 120960775422044) (lf 1677910035)) (node (lf 1564855) (lf 1080959575597350958) (lf 1564855) (lf 1564855)) (node (lf 66528037642341) (lf 105015977410616) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490073) (lf 1098955282677825548) (lf 3490073) (lf 3490073))) (node (node (lf 103914386186381) (lf 7084369458605781860368) (lf 103914386186381) (lf 103914386186381)) (node (lf 1663051) (lf 9150566947541339553850) (lf 1663051) (lf 1663051)) (node (lf 1657395039200723052) (lf 115455701016658) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3375433) (lf 882808885621522470) (lf 3375433) (lf 3375433)))) (node (node (node (lf 4764803079) (lf 3383707) (lf 118760409694264) (lf 4764803079)) (node (lf 7315218445) (lf 7896071238244798824472) (lf 7315218445) (lf 7315218445)) (node (lf 12618104422856248672278) (lf 1080983764853276756) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846315739) (lf 882808885621522440) (lf 16846315739) (lf 16846315739))) (node (node (lf 7600842263877932630150) (lf 981891932828155950) (lf 972892981386952772) (lf 7600842263877932630150)) (node (lf 1405158271937331224) (lf 7896107269240841109532) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 12839492372788972978204) (lf 860290892853379092) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 8658067521) (lf 972875385442549772) (lf 8658067521) (lf 8658067521))) (node (node (lf 7896026202252887867526) (lf 117660831105108) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1614019) (lf 8855274924974350483510) (lf 1614019) (lf 1614019)) (node (lf 16040943819) (lf 134148203995192) (lf 16040943819) (lf 16040943819)) (node (lf 3260711) (lf 1062930883168108564) (lf 3260711) (lf 3260711))) (node (node (lf 8117414157133615890572) (lf 8855301925681393827856) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 51132458688581) (lf 1080969471202000960) (lf 51132458688581) (lf 51132458688581)) (node (lf 16443662547) (lf 1062970465587028060) (lf 16443662547) (lf 16443662547)) (node (lf 3539279) (lf 7231925411090868355114) (lf 3539279) (lf 3539279)))) (node (node (node (lf 2885787659) (lf 107212048007184) (lf 129756868476984) (lf 2885787659)) (node (lf 1433745) (lf 1116976278525280280) (lf 1433745) (lf 1433745)) (node (lf 14564384969) (lf 4228317192) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672658419772) (lf 909835981346619400) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1543675923) (lf 1135014320695902262) (lf 972892981521170502) (lf 1543675923)) (node (lf 9224227824150620029082) (lf 981870486714220572) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843877) (lf 105015306240038) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 7748479264659274694668) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 6420151563962208682000) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 927841584031563830) (lf 1630279) (lf 1630279)) (node (lf 7315693645) (lf 909834883244310596) (lf 7315693645) (lf 7315693645)) (node (lf 3195187) (lf 7748524305053594992660) (lf 3195187) (lf 3195187))) (node (node (lf 1319055) (lf 963849490866536464) (lf 1319055) (lf 1319055)) (node (lf 12322920488879339945998) (lf 963880277192048712) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13724936101522781798484) (lf 891789696731021320) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3539291) (lf 972885283060613162) (lf 3539291) (lf 3539291)))) (node (node (node (lf 15944059559947) (lf 927825091356811288) (lf 7748524327043827548220) (lf 15944059559947)) (node (lf 12550856883) (lf 6862972507520915324956) (lf 12550856883) (lf 12550856883)) (node (lf 50033349713947) (lf 129749620613128) (lf 50033349713947) (lf 50033349713947)) (node (lf 139104664527037) (lf 1062970465587003400) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1220629) (lf 927848738507571264) (lf 1062968272872112202) (lf 1220629)) (node (lf 139101174472891) (lf 7379535394676855488558) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852597349) (lf 882810541734133802) (lf 7852597349) (lf 7852597349)) (node (lf 3326221) (lf 972888579582279692) (lf 3326221) (lf 3326221))) (node (node (lf 1286173) (lf 7379400270195359711248) (lf 1286173) (lf 1286173)) (node (lf 8486430125394151096454) (lf 8855301948771138011194) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 110620845065368920025317422) (lf 108858631249990) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3440961) (lf 9003001981259928535060) (lf 3440961) (lf 3440961))) (node (node (lf 10805813393) (lf 7600761203478323494936) (lf 10805813393) (lf 10805813393)) (node (lf 131955221397648) (lf 9150566955237920948296) (lf 131955221397648) (lf 131955221397648)) (node (lf 16712130743) (lf 1098959680723648520) (lf 16712130743) (lf 16712130743)) (node (lf 3211631) (lf 97863514652722) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1204363) (lf 3506553) (lf 9003074055346641010738) (lf 1204363)) (node (lf 7181033515) (lf 9297978751853001097240) (lf 7181033515) (lf 7181033515)) (node (lf 51132995625029) (lf 1135026961187029068) (lf 51132995625029) (lf 51132995625029)) (node (lf 140754200477912) (lf 1062947375842476040) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 5301739535) (lf 981891931620196380) (lf 7748524331441874059332) (lf 5301739535)) (node (lf 30239992635415) (lf 9297996768450533867548) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718605909) (lf 990896930777956364) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105583) (lf 118756651352076) (lf 2105583) (lf 2105583))) (node (node (lf 3691175955) (lf 13086916684) (lf 134154915053672) (lf 3691175955)) (node (lf 11806492703664705601592) (lf 9150512897748741242926) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13282196222757368004680) (lf 108864469516344) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3440925) (lf 882786895388786708) (lf 3440925) (lf 3440925))) (node (node (lf 121506840682645) (lf 9150404794865009737744) (lf 121506840682645) (lf 121506840682645)) (node (lf 99740291233317385855918146) (lf 900825483691229248) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1974511) (lf 120960776134748) (lf 1974511) (lf 1974511)) (node (lf 3195211) (lf 103361072824358) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13355901063) (lf 3506559) (lf 1098986069003108408) (lf 13355901063)) (node (lf 164933992267788) (lf 9298023787849274884120) (lf 164933992267788) (lf 164933992267788)) (node (lf 135804250415315) (lf 1135043453861691476) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846119099) (lf 118759872757768) (lf 16846119099) (lf 16846119099))) (node (node (lf 10035172900632860393480) (lf 878304194132918326) (lf 9002956971651933814852) (lf 10035172900632860393480)) (node (lf 33539064487979) (lf 9298059818845317169180) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353181) (lf 909808494965243924) (lf 16980353181) (lf 16980353181)) (node (lf 17249050873) (lf 846753699786588172) (lf 17249050873) (lf 17249050873))) (node (node (lf 31337759285257) (lf 138551552344148) (lf 31337759285257) (lf 31337759285257)) (node (lf 1613893) (lf 864791189114060854) (lf 1613893) (lf 1613893)) (node (lf 15772246187) (lf 945860937725395004) (lf 15772246187) (lf 15772246187)) (node (lf 3375405) (lf 972880883537641492) (lf 3375405) (lf 3375405))) (node (node (lf 778273) (lf 7600959357463881646096) (lf 778273) (lf 778273)) (node (lf 51132458688525) (lf 9150512907644345892928) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846315731) (lf 129749620686943) (lf 16846315731) (lf 16846315731)) (node (lf 3342675) (lf 882798990016839722) (lf 3342675) (lf 3342675)))) (node (node (node (lf 5033517067) (lf 963877532305375248) (lf 1098999263142838328) (lf 5033517067)) (node (lf 1581201) (lf 9150512885654113337368) (lf 1581201) (lf 1581201)) (node (lf 119311441666201) (lf 107764957872136) (lf 119311441666201) (lf 119311441666201)) (node (lf 114852675792886373586534460) (lf 1062958370958917640) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3422773267) (lf 927848738104918074) (lf 118760544206918) (lf 3422773267)) (node (lf 4362575931) (lf 8855401011470265925660) (lf 4362575931) (lf 4362575931)) (node (lf 942183) (lf 107758515421222) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 8707709956493916209164) (lf 3285391) (lf 3285391))) (node (node (lf 3959644179) (lf 7379382255796850196496) (lf 3959644179) (lf 3959644179)) (node (lf 47834057990151) (lf 1116992771199696950) (lf 47834057990151) (lf 47834057990151)) (node (lf 138554573168874) (lf 990899676537126980) (lf 138554573168874) (lf 138554573168874)) (node (lf 3359031) (lf 8707773011286746021908) (lf 3359031) (lf 3359031))) (node (node (lf 1564827) (lf 1134986279256752144) (lf 1564827) (lf 1564827)) (node (lf 13893197967) (lf 1135017065582264392) (lf 13893197967) (lf 13893197967)) (node (lf 16980582645) (lf 990868890009567240) (lf 16980582645) (lf 16980582645)) (node (lf 3293533) (lf 891806191687614506) (lf 3293533) (lf 3293533)))) (node (node (node (lf 1140957189) (lf 963877532842246168) (lf 8707755018878469062716) (lf 1140957189)) (node (lf 16308986035) (lf 8855220867485170778140) (lf 16308986035) (lf 16308986035)) (node (lf 121510733439179) (lf 666609717040283660) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513900345131196) (lf 1099008059235991560) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 46731190542357) (lf 1080971125838446656) (lf 9003002010946742485066) (lf 46731190542357)) (node (lf 12953559197) (lf 9297996778346138517550) (lf 12953559197) (lf 12953559197)) (node (lf 7852564549) (lf 118760074985514) (lf 7852564549) (lf 7852564549)) (node (lf 3457297) (lf 972892977628856332) (lf 3457297) (lf 3457297))) (node (node (lf 33537050976269) (lf 7895909104260166680592) (lf 33537050976269) (lf 33537050976269)) (node (lf 57729259987013) (lf 900822185693216826) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943823) (lf 118760813355082) (lf 16040943823) (lf 16040943823)) (node (lf 3547567) (lf 93462246801446) (lf 3547567) (lf 3547567))) (node (node (lf 12953329817) (lf 9297861658262689251352) (lf 12953329817) (lf 12953329817)) (node (lf 47834460741651) (lf 113255335444556) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577781943) (lf 129749620146184) (lf 16577781943) (lf 16577781943)) (node (lf 3441009) (lf 846774593460338738) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 90117) (lf 3178869) (lf 8117450195821876772914) (lf 90117)) (node (lf 319523) (lf 783709903146827800) (lf 319523) (lf 319523)) (node (lf 102158438020456222141603906) (lf 1135020364117164108) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13872528070710259515496) (lf 891806189405683720) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5167620109) (lf 878297595318222876) (lf 945859282820808764) (lf 5167620109)) (node (lf 1466517) (lf 7379517370382741323804) (lf 1466517) (lf 1466517)) (node (lf 138003407855819) (lf 76972189745164) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056891) (lf 7453151215494289850380) (lf 1056891) (lf 1056891))) (node (node (lf 10182981046450943836164) (lf 927851479636181059) (lf 1098997070428012626) (lf 10182981046450943836164)) (node (lf 1564735) (lf 7600959373956556062766) (lf 1564735) (lf 1564735)) (node (lf 7449927719) (lf 97860763189298) (lf 7449927719) (lf 7449927719)) (node (lf 3277077) (lf 118756651892748) (lf 3277077) (lf 3277077))) (node (node (lf 85837127537679366701088780) (lf 6862972500923845558288) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1477220814650114056) (lf 102260219150394) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 8855513644349823500462) (lf 1062960575552520266) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3293509) (lf 1098976173398310950) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1409359877) (lf 3391869) (lf 990895278289027128) (lf 1409359877)) (node (lf 102266259726474) (lf 8855274908481676066840) (lf 102266259726474) (lf 102266259726474)) (node (lf 64327135158293) (lf 1080977167783460942) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615675) (lf 111055640920072) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956871) (lf 878304193596047406) (lf 9002902928456405270596) (lf 9731956871)) (node (lf 135252682399922) (lf 8043645193033766928412) (lf 135252682399922) (lf 135252682399922)) (node (lf 68725718556749) (lf 1098983321835044876) (lf 68725718556749) (lf 68725718556749)) (node (lf 2023663) (lf 765688906225369100) (lf 2023663) (lf 2023663))) (node (node (lf 12282175639) (lf 138551552344140) (lf 1099008059235991656) (lf 12282175639)) (node (lf 17248559293) (lf 1135002771931168814) (lf 17248559293) (lf 17248559293)) (node (lf 7315742763) (lf 14496292920) (lf 7315742763) (lf 7315742763)) (node (lf 3408159) (lf 9002812830075578630164) (lf 3408159) (lf 3408159))) (node (node (lf 121508719730837) (lf 8855274904083629555728) (lf 121508719730837) (lf 121508719730837)) (node (lf 129207314800843) (lf 8855337980866691924032) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990771) (lf 129756868477023) (lf 1990771) (lf 1990771)) (node (lf 3457357) (lf 1062957271447273510) (lf 3457357) (lf 3457357)))) (node (node (node (lf 40133315338245) (lf 878285499884830736) (lf 118760812396600) (lf 40133315338245)) (node (lf 61026049777679) (lf 9150485864056349065240) (lf 61026049777679) (lf 61026049777679)) (node (lf 118211661586583) (lf 105013292728328) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727732019261) (lf 909834881834975240) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 9731956877) (lf 107214598144054) (lf 990899677141106756) (lf 9731956877)) (node (lf 103916399583387) (lf 1080949679992700956) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810649) (lf 990873288258060308) (lf 1810649) (lf 1810649)) (node (lf 2105593) (lf 118756651499532) (lf 2105593) (lf 2105593))) (node (node (lf 119307280507029) (lf 1080983770423492698) (lf 119307280507029) (lf 119307280507029)) (node (lf 97926090784102505085681668) (lf 9298023804341949300790) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7584194667) (lf 105015977771068) (lf 7584194667) (lf 7584194667)) (node (lf 3359023) (lf 7453367392674450538516) (lf 3359023) (lf 3359023))) (node (node (lf 188431) (lf 79170474967056) (lf 188431) (lf 188431)) (node (lf 59929625468941) (lf 1135012667535818816) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727597867123) (lf 666609712007053320) (lf 68727597867123) (lf 68727597867123)) (node (lf 3490135) (lf 1062942977796014122) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11476787339) (lf 878287699444989976) (lf 7453367414664683094076) (lf 11476787339)) (node (lf 1466419) (lf 1134990677303263256) (lf 1466419) (lf 1466419)) (node (lf 136903761928345) (lf 14497079304) (lf 136903761928345) (lf 136903761928345)) (node (lf 139105067049149) (lf 115455700910088) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14161191059) (lf 1135014320964337722) (lf 1062958370959196230) (lf 14161191059)) (node (lf 68723570860061) (lf 9298275991627431346204) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990887) (lf 120952655151142) (lf 1990887) (lf 1990887)) (node (lf 3178761) (lf 8117450174931155845132) (lf 3178761) (lf 3178761))) (node (node (lf 14698127515) (lf 8043465042451602014224) (lf 14698127515) (lf 14698127515)) (node (lf 98531217821735768159698950) (lf 1135007169977679926) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 1098986069003329604) (lf 1957999) (lf 1957999)) (node (lf 3440955) (lf 9002956945263654748180) (lf 3440955) (lf 3440955))) (node (node (lf 2214830105) (lf 9298239956233342550032) (lf 2214830105) (lf 2214830105)) (node (lf 1071970524325265550) (lf 981894675970031688) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8121147479) (lf 846758097832804360) (lf 8121147479) (lf 8121147479)) (node (lf 3195235) (lf 8707854088174666743850) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 90119) (lf 3342709) (lf 891810589734125618) (lf 90119)) (node (lf 10846928735012479320070) (lf 6863008534118911098904) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 102158438020456222074355730) (lf 136347495596108) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13872528070710125199416) (lf 846774590507466760) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 9664831626) (lf 900827138327379996) (lf 1062968271932588092) (lf 9664831626)) (node (lf 2007229) (lf 9150404801462079504412) (lf 2007229) (lf 2007229)) (node (lf 1126020867820241098) (lf 882782499154460684) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1007735) (lf 666609717644263436) (lf 1007735) (lf 1007735))) (node (node (lf 10537345173) (lf 981894683016511560) (lf 1062964968028962898) (lf 10537345173)) (node (lf 516143) (lf 9298059828740921819182) (lf 516143) (lf 516143)) (node (lf 16577781959) (lf 990889780932476978) (lf 16577781959) (lf 16577781959)) (node (lf 3408153) (lf 8707854071681992327180) (lf 3408153) (lf 3408153))) (node (node (lf 85837127663781805736230924) (lf 8855220860888101011472) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14564270279) (lf 1080966172667183162) (lf 14564270279) (lf 14564270279)) (node (lf 13577380161132323242088) (lf 118761349439570) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3227975) (lf 14495973414) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630683653) (lf 3506557) (lf 891820483057057848) (lf 4630683653)) (node (lf 1053944579064422538) (lf 864774696439644184) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 64327135043605) (lf 8855419053356566134862) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599019) (lf 6979780616) (lf 16980599019) (lf 16980599019))) (node (node (lf 11745222791) (lf 927848737299611694) (lf 909834883848290372) (lf 11745222791)) (node (lf 66524816023607) (lf 900805692481929244) (lf 66524816023607) (lf 66524816023607)) (node (lf 12839492372788973043788) (lf 860280997248581652) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 2105473) (lf 9002776796880513089548) (lf 2105473) (lf 2105473))) (node (node (lf 12282159239) (lf 1080977173353726030) (lf 12282159239) (lf 12282159239)) (node (lf 581699) (lf 7084387493895012302902) (lf 581699) (lf 581699)) (node (lf 16846266603) (lf 129755190755384) (lf 16846266603) (lf 16846266603)) (node (lf 3522847) (lf 118757188370452) (lf 3522847) (lf 3522847))) (node (node (lf 8117414157133615939732) (lf 864770298393133072) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1053955576127045770) (lf 105558754033728) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7718199347) (lf 120959097700444) (lf 7718199347) (lf 7718199347)) (node (lf 3440975) (lf 129749620686886) (lf 3440975) (lf 3440975)))) (node (node (node (lf 9740205143286557491204) (lf 878304191582781456) (lf 990907372917112888) (lf 9740205143286557491204)) (node (lf 16040452267) (lf 963853888912982040) (lf 16040452267) (lf 16040452267)) (node (lf 1108004270019068054) (lf 105014769303560) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 68727329235005) (lf 107759119400968) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10805715085) (lf 981891933365026870) (lf 1098986069003403332) (lf 10805715085)) (node (lf 138001260044443) (lf 7896134290838605381660) (lf 138001260044443) (lf 138001260044443)) (node (lf 2105561) (lf 1062930883168428052) (lf 2105561) (lf 2105561)) (node (lf 2105537) (lf 1098955282677432332) (lf 2105537) (lf 2105537))) (node (node (lf 118757524684948) (lf 1135039060579942512) (lf 118757524684948) (lf 118757524684948)) (node (lf 13423386818) (lf 8855337975369133785142) (lf 13423386818) (lf 13423386818)) (node (lf 68727060930637) (lf 891820491177246788) (lf 68727060930637) (lf 68727060930637)) (node (lf 3506479) (lf 882786897804951572) (lf 3506479) (lf 3506479))) (node (node (lf 86441664369572614215221262) (lf 1116971880478769168) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1695823) (lf 9298276011418640646208) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250681444) (lf 76969572139016) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3440987) (lf 846770195413827626) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13624500363) (lf 878307490654584856) (lf 882808888037507132) (lf 13624500363)) (node (lf 11289920815357227327522) (lf 9150666008041444212760) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 67626206978123) (lf 12818645000) (lf 67626206978123) (lf 67626206978123)) (node (lf 141304224653501) (lf 129756868476936) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14161240211) (lf 105558217064483) (lf 9002956974950468698186) (lf 14161240211)) (node (lf 8389107741) (lf 819750795330633774) (lf 8389107741) (lf 8389107741)) (node (lf 1990851) (lf 134153237332006) (lf 1990851) (lf 1990851)) (node (lf 3326217) (lf 7748524300655548481548) (lf 3326217) (lf 3326217))) (node (node (lf 14698111115) (lf 6715317483540607893520) (lf 14698111115) (lf 14698111115)) (node (lf 127007486173319) (lf 864793388137316410) (lf 127007486173319) (lf 127007486173319)) (node (lf 7584210991) (lf 118760544919622) (lf 7584210991) (lf 7584210991)) (node (lf 3350935) (lf 1098997066267262996) (lf 3350935) (lf 3350935))) (node (node (lf 4362346521) (lf 7084252369413516525592) (lf 4362346521) (lf 4362346521)) (node (lf 1974473) (lf 8855401035659521736776) (lf 1974473) (lf 1974473)) (node (lf 16712130803) (lf 990873288056143880) (lf 16712130803) (lf 16712130803)) (node (lf 3211625) (lf 882803388063350834) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1138823) (lf 3424633) (lf 9003001997752602951730) (lf 1138823)) (node (lf 1400875) (lf 7600878297068635340824) (lf 1400875) (lf 1400875)) (node (lf 1089988771729391762) (lf 1117010363385823308) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 140754200477940) (lf 118759201587208) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1140973579) (lf 927848736091652124) (lf 1062952873401057340) (lf 1140973579)) (node (lf 1499191) (lf 837755298235498524) (lf 1499191) (lf 1499191)) (node (lf 1126020317460381850) (lf 945832893937762316) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 115457138689183988937637950) (lf 76969572352012) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1677910023) (lf 1135017065582231619) (lf 1062970472834891868) (lf 1677910023)) (node (lf 1564847) (lf 1116988373153185838) (lf 1564847) (lf 1564847)) (node (lf 66528037642313) (lf 107756703440952) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522841) (lf 9003074034455920082956) (lf 3522841) (lf 3522841))) (node (node (lf 121506572230797) (lf 7379517363785671557136) (lf 121506572230797) (lf 121506572230797)) (node (lf 50033081294923) (lf 9150666026733141884986) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657395039200723048) (lf 1062964973599031378) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3424585) (lf 891816085010481190) (lf 3424585) (lf 3424585)))) (node (node (node (lf 2617368583) (lf 3408255) (lf 990899676335603768) (lf 2617368583)) (node (lf 7315365901) (lf 8043645190834743672856) (lf 7315365901) (lf 7315365901)) (node (lf 12618104422856248573974) (lf 1135026961187029076) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846315707) (lf 891816085010481160) (lf 16846315707) (lf 16846315707))) (node (node (lf 1187857) (lf 1080971124630487086) (lf 8117513256112264724548) (lf 1187857)) (node (lf 1405189058732695606) (lf 8043681221830785957916) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 12839492372788570325020) (lf 882810540257738772) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 8658034801) (lf 801717706465624076) (lf 8658034801) (lf 8658034801))) (node (node (lf 1253401) (lf 119859854393428) (lf 1253401) (lf 1253401)) (node (lf 1630403) (lf 9150422830154240180278) (lf 1630403) (lf 1630403)) (node (lf 16040943787) (lf 882810542942093372) (lf 16040943787) (lf 16040943787)) (node (lf 3309863) (lf 1098959680723943444) (lf 3309863) (lf 3309863))) (node (node (lf 270363) (lf 9150449830861283524624) (lf 270363) (lf 270363)) (node (lf 59928551710789) (lf 1116998268757835840) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443662515) (lf 1098999263142838335) (lf 16443662515) (lf 16443662515)) (node (lf 3162451) (lf 7305712387385840779306) (lf 3162451) (lf 3162451)))) (node (node (node (lf 5033271307) (lf 927848735286345744) (lf 134154915053624) (lf 5033271307)) (node (lf 1974447) (lf 1134990677303197720) (lf 1974447) (lf 1974447)) (node (lf 16711885015) (lf 12818251784) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672658288700) (lf 945864778902454280) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1812111379) (lf 878307492936286266) (lf 8117513257211776352326) (lf 1812111379)) (node (lf 9224227824150619963546) (lf 1080949679992766492) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876645) (lf 12818251814) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 972880883000770572) (lf 3219847) (lf 3219847))) (node (node (lf 1946378251) (lf 6715299469142098378768) (lf 1946378251) (lf 1946378251)) (node (lf 47834058006599) (lf 100061195894838) (lf 47834058006599) (lf 47834058006599)) (node (lf 8389501005) (lf 945863686705791044) (lf 8389501005) (lf 8389501005)) (node (lf 3277107) (lf 891794097059708948) (lf 3277107) (lf 3277107))) (node (node (lf 1564833) (lf 981863889644453904) (lf 1564833) (lf 1564833)) (node (lf 12322920488879339913230) (lf 981894675969966152) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13724936103172250566740) (lf 909804095508938760) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3178845) (lf 882798992432857130) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1140957195) (lf 927825091357073432) (lf 972886383780216892) (lf 1140957195)) (node (lf 12282388627) (lf 7379481341585722294300) (lf 12282388627) (lf 12282388627)) (node (lf 67626072629275) (lf 134153237331976) (lf 67626072629275) (lf 67626072629275)) (node (lf 139104664395965) (lf 1098999263142838280) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15944596496403) (lf 107215269298240) (lf 1098997069891141706) (lf 15944596496403)) (node (lf 12685107357) (lf 837765193303277614) (lf 12685107357) (lf 12685107357)) (node (lf 7047258181) (lf 882798991828877354) (lf 7047258181) (lf 7047258181)) (node (lf 3375377) (lf 8117477196528920117260) (lf 3375377) (lf 3375377))) (node (node (lf 15944730714125) (lf 702640711807500304) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486466154191170060422) (lf 9150449853951027707962) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194347) (lf 1062958370959122502) (lf 16175194347) (lf 16175194347)) (node (lf 3473729) (lf 1062930883168501780) (lf 3473729) (lf 3473729))) (node (node (lf 12953329821) (lf 702645110390882328) (lf 12953329821) (lf 12953329821)) (node (lf 1728595) (lf 9150666034429723279432) (lf 1728595) (lf 1728595)) (node (lf 16577880279) (lf 93461307244552) (lf 16577880279) (lf 16577880279)) (node (lf 3285391) (lf 1062947375842525234) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597579) (lf 3539321) (lf 882808885621522488) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 7084387477402337886232) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 64327672045651) (lf 1117024657037197388) (lf 64327672045651) (lf 64327672045651)) (node (lf 140754200461528) (lf 1098976173398310920) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 5301723147) (lf 1080971123422527516) (lf 972886384317087812) (lf 5301723147)) (node (lf 93696104730989123407855638) (lf 7379562406379015110684) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398294557) (lf 990868890211549196) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105535) (lf 990868890009780236) (lf 2105535) (lf 2105535))) (node (node (lf 3691175943) (lf 117660831105100) (lf 1099008065946943596) (lf 3691175943)) (node (lf 96718788228421268288241696) (lf 963865983540953134) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196226605860044872) (lf 111063492804664) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3473693) (lf 1062930883167961108) (lf 3473693) (lf 3473693))) (node (node (lf 103914654638221) (lf 7084387473004291375120) (lf 103914654638221) (lf 103914654638221)) (node (lf 99739700883462732043010058) (lf 7600959383852160712768) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17248952557) (lf 120960775348316) (lf 17248952557) (lf 17248952557)) (node (lf 3244363) (lf 1062952873400696870) (lf 3244363) (lf 3244363)))) (node (node (node (lf 108861718642823) (lf 3539327) (lf 945864778902454328) (lf 108861718642823)) (node (lf 1351139265865924620) (lf 900803493458673688) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 119311441748119) (lf 9298276037806919712880) (lf 119311441748119) (lf 119311441748119)) (node (lf 9298289549712696230074) (lf 990895278289027080) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1224988445433233416) (lf 878307492667850806) (lf 990910678431400004) (lf 1224988445433233416)) (node (lf 67623924949035) (lf 927827290380402716) (lf 67623924949035) (lf 67623924949035)) (node (lf 138553297944732) (lf 945860935041040404) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050865) (lf 882782497342423052) (lf 17249050865) (lf 17249050865))) (node (node (lf 31338296188937) (lf 981902379597906006) (lf 31338296188937) (lf 31338296188937)) (node (lf 46734412161093) (lf 7600923349557583544374) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224444023324234301610) (lf 118760075132988) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391789) (lf 846758100785922068) (lf 3391789) (lf 3391789))) (node (node (lf 221207) (lf 900799095949033488) (lf 221207) (lf 221207)) (node (lf 59928551710733) (lf 963875879145603136) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846315699) (lf 134153237332072) (lf 16846315699) (lf 16846315699)) (node (lf 3359063) (lf 909820588183715882) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9597722763) (lf 981891930814890000) (lf 129749620686904) (lf 9597722763)) (node (lf 1974465) (lf 9298086838244058185752) (lf 1974465) (lf 1974465)) (node (lf 136903762043033) (lf 107758515421192) (lf 136903762043033) (lf 136903762043033)) (node (lf 139105067245805) (lf 1098987168514752520) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5570453523) (lf 107214866645050) (lf 1098997069622706246) (lf 5570453523)) (node (lf 35738222026781) (lf 8855419025868775440412) (lf 35738222026781) (lf 35738222026781)) (node (lf 942187) (lf 108864469516326) (lf 942187) (lf 942187)) (node (lf 3293443) (lf 7305793435686459179020) (lf 3293443) (lf 3293443))) (node (node (lf 6107389979) (lf 684626313297985552) (lf 6107389979) (lf 6107389979)) (node (lf 98531217821735768226848834) (lf 1135007169977614390) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 138554573168874) (lf 107764958167108) (lf 138554573168874) (lf 138554573168874)) (node (lf 3424567) (lf 9002920916466635718676) (lf 3424567) (lf 3424567))) (node (node (lf 1237135) (lf 8855401004873196158992) (lf 1237135) (lf 1237135)) (node (lf 16040714439) (lf 927851480038883400) (lf 16040714439) (lf 16040714439)) (node (lf 138555110105330) (lf 76972793364488) (lf 138555110105330) (lf 138555110105330)) (node (lf 3342685) (lf 8707773023381373927466) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1946296333) (lf 981891931351760920) (lf 972888582803505212) (lf 1946296333)) (node (lf 1089973376620322962) (lf 9150368772665060474908) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 138003542139091) (lf 105012756004876) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872513900345000124) (lf 666609713215078412) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10182728842672787832836) (lf 1116999922857476160) (lf 1062960569982451786) (lf 10182728842672787832836)) (node (lf 16980123837) (lf 7379562416274619760686) (lf 16980123837) (lf 16980123837)) (node (lf 1892455) (lf 118758665084970) (lf 1892455) (lf 1892455)) (node (lf 3490065) (lf 8117513225325939146764) (lf 3490065) (lf 3490065))) (node (node (lf 51129237020685) (lf 8043483056850111528976) (lf 51129237020685) (lf 51129237020685)) (node (lf 40136939708425) (lf 8043681238323460374586) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943791) (lf 118760812568650) (lf 16040943791) (lf 16040943791)) (node (lf 3178821) (lf 882798990016725030) (lf 3178821) (lf 3178821))) (node (node (lf 1319065) (lf 6715398552731947221016) (lf 1319065) (lf 1319065)) (node (lf 63228026200147) (lf 963883575726948428) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577650871) (lf 801734195516096520) (lf 16577650871) (lf 16577650871)) (node (lf 3457393) (lf 9002857882564526833714) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 155653) (lf 3195253) (lf 882803390479368242) (lf 155653)) (node (lf 352291) (lf 783709903683698712) (lf 352291) (lf 352291)) (node (lf 102157552558725185994768402) (lf 117653516222540) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13872528070710259515448) (lf 93465468026888) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 81000833945388945089052676) (lf 878301993364799516) (lf 9002956967253887303740) (lf 81000833945388945089052676)) (node (lf 2007219) (lf 819740899189112860) (lf 2007219) (lf 2007219)) (node (lf 120410684874907) (lf 860290892316508172) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056887) (lf 7748299120674179547148) (lf 1056887) (lf 1056887))) (node (node (lf 10182981046451145187332) (lf 927851487487967304) (lf 990907373722501202) (lf 10182981046451145187332)) (node (lf 532543) (lf 900815588623450158) (lf 532543) (lf 532543)) (node (lf 7986798631) (lf 882810542271004722) (lf 7986798631) (lf 7986798631)) (node (lf 3293461) (lf 1062968268711362572) (lf 3293461) (lf 3293461))) (node (node (lf 85837127663781805736280084) (lf 7379481334988652527632) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1477237857281687560) (lf 1080966172667117626) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1974385) (lf 1062960569982378058) (lf 1974385) (lf 1974385)) (node (lf 3342661) (lf 103358120001574) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 103361072824376) (lf 4630585349)) (node (lf 128655344124075) (lf 9150422813661565763608) (lf 128655344124075) (lf 128655344124075)) (node (lf 64327672045637) (lf 1117005965339295822) (lf 64327672045637) (lf 64327672045637)) (node (lf 8255332443) (lf 115454224302088) (lf 8255332443) (lf 8255332443))) (node (node (lf 13892722831) (lf 878307492130979886) (lf 7748542345840383574084) (lf 13892722831)) (node (lf 1107989974220161174) (lf 8855301932278463594524) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 51132995575837) (lf 1098955282677751820) (lf 51132995575837) (lf 51132995575837)) (node (lf 2023615) (lf 7231889365801174908940) (lf 2023615) (lf 2023615))) (node (node (lf 14429659287) (lf 113262784577614) (lf 14429659287) (lf 14429659287)) (node (lf 1153027620231151776) (lf 9150666020136072118318) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 8255266891) (lf 120952655151160) (lf 8255266891) (lf 8255266891)) (node (lf 3440927) (lf 846758097833099284) (lf 3440927) (lf 3440927))) (node (node (lf 121508719730829) (lf 9150422809263519252496) (lf 121508719730829) (lf 121508719730829)) (node (lf 120410416439435) (lf 9150485886046581620800) (lf 120410416439435) (lf 120410416439435)) (node (lf 7852679251) (lf 134154915053631) (lf 7852679251) (lf 7852679251)) (node (lf 3490125) (lf 129756868476966) (lf 3490125) (lf 3490125)))) (node (node (node (lf 40133852274697) (lf 878287698908119056) (lf 990902974870536248) (lf 40133852274697)) (node (lf 11142328850567594852366) (lf 9298059816646293913624) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804116066455) (lf 81370235961352) (lf 135804116066455) (lf 135804116066455)) (node (lf 70926889558125) (lf 945863679390810120) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 9731956877) (lf 927848737836482614) (lf 8707854102468317904964) (lf 9731956877)) (node (lf 138001394393259) (lf 1116978477548535836) (lf 138001394393259) (lf 138001394393259)) (node (lf 17248788697) (lf 105013293416468) (lf 17248788697) (lf 17248788697)) (node (lf 17249018049) (lf 990868890009927692) (lf 17249018049) (lf 17249018049))) (node (node (lf 119307817394325) (lf 1117012567442522202) (lf 119307817394325) (lf 119307817394325)) (node (lf 97926681079912863791333380) (lf 900819986133090358) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68727060930661) (lf 103361073111100) (lf 68727060930661) (lf 68727060930661)) (node (lf 3408175) (lf 7748515297854340235284) (lf 3408175) (lf 3408175))) (node (node (lf 778263) (lf 963849490866470928) (lf 778263) (lf 778263)) (node (lf 12249124504285601153092) (lf 9150566950839874437184) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 66528306159701) (lf 76968364179464) (lf 66528306159701) (lf 66528306159701)) (node (lf 3539287) (lf 1098971775351849002) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13624270987) (lf 878297595049787416) (lf 7748515319844572790844) (lf 13624270987)) (node (lf 32439284424723) (lf 9298122867041077215256) (lf 32439284424723) (lf 32439284424723)) (node (lf 1117012018962432152) (lf 14496292872) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 141304224719085) (lf 1062964968028782600) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12013723795) (lf 900825483422728227) (lf 1098987168515031110) (lf 12013723795)) (node (lf 4362575901) (lf 6863008546213539004462) (lf 4362575901) (lf 4362575901)) (node (lf 1892547) (lf 12818645030) (lf 1892547) (lf 1892547)) (node (lf 3211529) (lf 882782499758440460) (lf 3211529) (lf 3211529))) (node (node (lf 12550627475) (lf 8855121781696298680336) (lf 12550627475) (lf 12550627475)) (node (lf 127008023060679) (lf 9150666024534118629430) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584211051) (lf 909835982755938374) (lf 7584211051) (lf 7584211051)) (node (lf 3473723) (lf 990910675210174484) (lf 3473723) (lf 3473723))) (node (node (lf 2214830097) (lf 9298275985030361579536) (lf 2214830097) (lf 2214830097)) (node (lf 1695945) (lf 1080973869248577608) (lf 1695945) (lf 1695945)) (node (lf 8121147447) (lf 882786895388639240) (lf 8121147447) (lf 8121147447)) (node (lf 3309923) (lf 9003001993354556440618) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 155655) (lf 3252619) (lf 9002920932959310135346) (lf 155655)) (node (lf 10847144912193109418018) (lf 7084369463003828371480) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 120410953375891) (lf 138546787287116) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905775554777) (lf 882803388063301640) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10470137994) (lf 85767007526940) (lf 1098997068951617596) (lf 10470137994)) (node (lf 16443220117) (lf 7084387479601361141788) (lf 16443220117) (lf 16443220117)) (node (lf 990912328639266970) (lf 891789698409218060) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1007727) (lf 8707529812508821061644) (lf 1007727) (lf 1007727))) (node (node (lf 85772108734610) (lf 1080973874818842696) (lf 1098993765584797778) (lf 85772108734610)) (node (lf 1581247) (lf 95663149383726) (lf 1581247) (lf 1581247)) (node (lf 135255904018630) (lf 105015306682418) (lf 135255904018630) (lf 135255904018630)) (node (lf 3424537) (lf 9003001976861882023948) (lf 3424537) (lf 3424537))) (node (node (lf 86322065875085) (lf 9150368766067990708240) (lf 86322065875085) (lf 86322065875085)) (node (lf 14564270277) (lf 1116994970223018042) (lf 14564270277) (lf 14564270277)) (node (lf 13577380161132323242088) (lf 990907373118521426) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3293511) (lf 120952453529638) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1006706695) (lf 3539325) (lf 909834881834975288) (lf 1006706695)) (node (lf 4093992973) (lf 7600923333064909127704) (lf 4093992973) (lf 4093992973)) (node (lf 1761367) (lf 9298140911126400680014) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 129749620293640) (lf 16980599003) (lf 16980599003))) (node (node (lf 13892706439) (lf 107214061338670) (lf 8707773037675025088580) (lf 13892706439)) (node (lf 66524279136281) (lf 7600959364060951412764) (lf 66524279136281) (lf 66524279136281)) (node (lf 12839352759550854397980) (lf 81368088772628) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 8658067577) (lf 801717703244398604) (lf 8658067577) (lf 8658067577))) (node (node (lf 14429642887) (lf 1117005970372755534) (lf 14429642887) (lf 14429642887)) (node (lf 614467) (lf 7379535399074901999670) (lf 614467) (lf 614467)) (node (lf 15906726091) (lf 129749620613176) (lf 15906726091) (lf 15906726091)) (node (lf 3162407) (lf 990873288056438804) (lf 3162407) (lf 3162407))) (node (node (lf 8117414157133615939724) (lf 864770298930003984) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1053962173196812426) (lf 963875879145537600) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577896691) (lf 120953259155548) (lf 16577896691) (lf 16577896691)) (node (lf 3457359) (lf 1099008059235991590) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9740205143287027277828) (lf 878307490117713936) (lf 1098993765584617528) (lf 9740205143287027277828)) (node (lf 1071961176664260750) (lf 981868287690899480) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1108004270018969750) (lf 105015306240008) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 68726792364093) (lf 1062957271447273480) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1187981) (lf 1080971125167358006) (lf 9003074065242245660740) (lf 1187981)) (node (lf 7010609527555859234970) (lf 8043708243428550230044) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1777825) (lf 1098983322371915796) (lf 1777825) (lf 1777825)) (node (lf 3162371) (lf 7231970430594467725324) (lf 3162371) (lf 3162371))) (node (node (lf 118757994471574) (lf 1135043458626453624) (lf 118757994471574) (lf 118757994471574)) (node (lf 13423386818) (lf 9150485880549023481910) (lf 13423386818) (lf 13423386818)) (node (lf 8389533805) (lf 891820484734795844) (lf 8389533805) (lf 8389533805)) (node (lf 3522863) (lf 8707745989688981749780) (lf 3522863) (lf 3522863))) (node (node (lf 1319067) (lf 1134986279256686608) (lf 1319067) (lf 1319067)) (node (lf 61028197556295) (lf 927851479636213832) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724936103172250681428) (lf 846753699786227720) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3473755) (lf 7305793452179133595690) (lf 3473755) (lf 3473755)))) (node (node (node (lf 7453250302387237781643) (lf 900827138058944536) (lf 8707746011679214305340) (lf 7453250302387237781643)) (node (lf 11289920813158002606098) (lf 9298239960631389061144) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51133398212635) (lf 6980100104) (lf 51133398212635) (lf 51133398212635)) (node (lf 141304224522429) (lf 134154915053576) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14161436819) (lf 105558217089088) (lf 990910678834053194) (lf 14161436819)) (node (lf 12953559227) (lf 9297978763947629002798) (lf 12953559227) (lf 12953559227)) (node (lf 133056612319426) (lf 93462716678186) (lf 133056612319426) (lf 133056612319426)) (node (lf 3244301) (lf 972886380558991372) (lf 3244301) (lf 3244301))) (node (node (lf 14698373275) (lf 6862891436130552741904) (lf 14698373275) (lf 14698373275)) (node (lf 8486466157489772093634) (lf 864793388674187322) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449960527) (lf 118760544133190) (lf 7449960527) (lf 7449960527)) (node (lf 3375425) (lf 990873288862040084) (lf 3375425) (lf 3375425))) (node (node (lf 4362346513) (lf 7379400274593406222360) (lf 4362346513) (lf 4362346513)) (node (lf 1646737) (lf 9298122893429356281928) (lf 1646737) (lf 1646737)) (node (lf 16712130791) (lf 81370839941128) (lf 16712130791) (lf 16712130791)) (node (lf 3309929) (lf 909824986230226994) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1062947375842918450) (lf 1204359)) (node (lf 3959808043) (lf 819738700702728216) (lf 3959808043) (lf 3959808043)) (node (lf 1089990970752647314) (lf 1135024762163740748) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1153058410315284696) (lf 990889780730806280) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1140973575) (lf 107212853379100) (lf 1098981670956892220) (lf 1140973575)) (node (lf 31339772796967) (lf 8855274910680699322396) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 118760074739724) (lf 1810525) (lf 1810525)) (node (lf 2105595) (lf 846753699786440716) (lf 2105595) (lf 2105595))) (node (node (lf 3691192343) (lf 1135017070347386952) (lf 1098999269853921372) (lf 3691192343)) (node (lf 1581121) (lf 1135002771931103278) (lf 1581121) (lf 1581121)) (node (lf 13282196226605860044900) (lf 107764957872184) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375389) (lf 81367618863124) (lf 3375389) (lf 3375389))) (node (node (lf 121508719730843) (lf 819734302119346192) (lf 121508719730843) (lf 121508719730843)) (node (lf 58829174317131) (lf 9298239979323086733370) (lf 58829174317131) (lf 58829174317131)) (node (lf 1657395039200706664) (lf 1062964968028889170) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3457353) (lf 118759872757798) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4765048839) (lf 3441023) (lf 107759119401016) (lf 4765048839)) (node (lf 164930771042316) (lf 8855301930079440338968) (lf 164930771042316) (lf 164930771042316)) (node (lf 103367511432038389123694614) (lf 1117024657037197396) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16846250203) (lf 909830483788398600) (lf 16846250203) (lf 16846250203))) (node (node (lf 9346855575561) (lf 1135014320159031342) (lf 945863680867319876) (lf 9346855575561)) (node (lf 1405189058262908952) (lf 8855337961075482624028) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 16980353243) (lf 882786897200971796) (lf 16980353243) (lf 16980353243)) (node (lf 8658034753) (lf 8707664920497642422284) (lf 8658034753) (lf 8658034753))) (node (node (lf 13745439023113) (lf 131954482479188) (lf 13745439023113) (lf 13745439023113)) (node (lf 1663171) (lf 9297996782744185028662) (lf 1663171) (lf 1663171)) (node (lf 16846250187) (lf 882808887433527356) (lf 16846250187) (lf 16846250187)) (node (lf 3326247) (lf 7231970434992514236436) (lf 3326247) (lf 3326247))) (node (node (lf 270359) (lf 9298023783451228373008) (lf 270359) (lf 270359)) (node (lf 42336231399437) (lf 1135012667535753280) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577880275) (lf 1098999263142862940) (lf 16577880275) (lf 16577880275)) (node (lf 3195219) (lf 9002812842170206535722) (lf 3195219) (lf 3195219)))) (node (node (node (lf 2885804043) (lf 79170474631184) (lf 120953259130936) (lf 2885804043)) (node (lf 16174817455) (lf 927825091759816728) (lf 16174817455) (lf 16174817455)) (node (lf 14564384921) (lf 105015977410568) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792889672121417788) (lf 118760543928328) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3422724115) (lf 900827140340645946) (lf 945864780378947654) (lf 3422724115)) (node (lf 9224227823600260169882) (lf 1116978477548601372) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942181) (lf 105015977410598) (lf 942181) (lf 942181)) (node (lf 3227907) (lf 8117414146134136815628) (lf 3227907) (lf 3227907))) (node (node (lf 3959660571) (lf 6862873421732043227152) (lf 3959660571) (lf 3959660571)) (node (lf 56630151028807) (lf 963870381587398710) (lf 56630151028807) (lf 56630151028807)) (node (lf 110016824881924623630630988) (lf 945863680263340100) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3309875) (lf 7748542319452104507412) (lf 3309875) (lf 3309875))) (node (node (lf 1269911) (lf 1080943082922999824) (lf 1269911) (lf 1269911)) (node (lf 13893198023) (lf 1080973869248512072) (lf 13893198023) (lf 13893198023)) (node (lf 16712114419) (lf 945832893064773640) (lf 16712114419) (lf 16712114419)) (node (lf 3244381) (lf 8707746001783609655338) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1946263563) (lf 927848735823216664) (lf 8117459208518689669180) (lf 1946263563)) (node (lf 16308953267) (lf 783712102170083356) (lf 16308953267) (lf 16308953267)) (node (lf 104576584825608357357961242) (lf 134148203995144) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104127525053) (lf 129749620686856) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 46730922074131) (lf 963877535526600768) (lf 990902975675990090) (lf 46730922074131)) (node (lf 16980091067) (lf 837765193840148526) (lf 16980091067) (lf 16980091067)) (node (lf 7852630117) (lf 909820589593149482) (lf 7852630117) (lf 7852630117)) (node (lf 3408145) (lf 909804097522712588) (lf 3408145) (lf 3408145))) (node (node (lf 18143888187405) (lf 7600761199080276983824) (lf 18143888187405) (lf 18143888187405)) (node (lf 8486466157489704943750) (lf 9298023806540972556346) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194343) (lf 1098987168514957382) (lf 16175194343) (lf 16175194343)) (node (lf 3506497) (lf 1098959680724336660) (lf 3506497) (lf 3506497))) (node (node (lf 1319069) (lf 8855139800492854706200) (lf 1319069) (lf 1319069)) (node (lf 50033618231379) (lf 9298239987019668127816) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880247) (lf 3758407688) (lf 16577880247) (lf 16577880247)) (node (lf 3375473) (lf 1098976173398360114) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 909830483788398648) (lf 1597587)) (node (lf 102816082649227) (lf 7379535382582227583000) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995624981) (lf 1135039055815114828) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056315) (lf 103358120001544) (lf 2056315) (lf 2056315))) (node (node (lf 5301723143) (lf 1116999920441557020) (lf 8117459212916736180292) (lf 5301723143)) (node (lf 93696104730989123407757334) (lf 864776895462899740) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605901) (lf 105012756545548) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056439) (lf 76972793577484) (lf 2056439) (lf 2056439))) (node (node (lf 5838921751) (lf 119859854393420) (lf 1062970465587101788) (lf 5838921751)) (node (lf 11806492703664705601568) (lf 981880382318870574) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925227) (lf 111057050353720) (lf 1925227) (lf 1925227)) (node (lf 3490077) (lf 1098959680723795988) (lf 3490077) (lf 3490077))) (node (node (lf 121506840682637) (lf 7379535378184181071888) (lf 121506840682637) (lf 121506840682637)) (node (lf 99740291179273090748661770) (lf 900825484228100160) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17248952557) (lf 14497079400) (lf 17248952557) (lf 17248952557)) (node (lf 3260747) (lf 909834881834975270) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13745036271623) (lf 107214597963811) (lf 118760543928376) (lf 13745036271623)) (node (lf 164933992415244) (lf 7600959361861928157208) (lf 164933992415244) (lf 164933992415244)) (node (lf 135804250415303) (lf 14497079391) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072701) (lf 103361072824328) (lf 2072701) (lf 2072701))) (node (node (lf 1224996691971784716) (lf 900819985864507427) (lf 118760409989188) (lf 1224996691971784716)) (node (lf 94905178124558541550665770) (lf 85767544733724) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778331) (lf 945837291984273428) (lf 778331) (lf 778331)) (node (lf 2105597) (lf 891789696731381772) (lf 2105597) (lf 2105597))) (node (node (lf 10330320810210796666888) (lf 1080981571400237142) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 55531042086981) (lf 864791189650931766) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941613) (lf 118759873044540) (lf 1941613) (lf 1941613)) (node (lf 3457325) (lf 8707709960891962720276) (lf 3457325) (lf 3457325))) (node (node (lf 221199) (lf 8855337954478412857360) (lf 221199) (lf 221199)) (node (lf 59929625468997) (lf 981890277923520576) (lf 59929625468997) (lf 59929625468997)) (node (lf 16309182643) (lf 134148204068959) (lf 16309182643) (lf 16309182643)) (node (lf 3408215) (lf 118758664765482) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10403029131) (lf 1080971122617221136) (lf 134148204068920) (lf 10403029131)) (node (lf 1974417) (lf 981868287690965016) (lf 1974417) (lf 1974417)) (node (lf 16711885001) (lf 108864469516296) (lf 16711885001) (lf 16711885001)) (node (lf 139105067245789) (lf 990902974870536200) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10134659219) (lf 963877535123947578) (lf 990900776652734534) (lf 10134659219)) (node (lf 68723839311931) (lf 9298140883638609985564) (lf 68723839311931) (lf 68723839311931)) (node (lf 942115) (lf 108858027065382) (lf 942115) (lf 942115)) (node (lf 3318163) (lf 7453367388276404027404) (lf 3318163) (lf 3318163))) (node (node (lf 10537361555) (lf 7600743184681767469072) (lf 10537361555) (lf 10537361555)) (node (lf 98530627489893313900199942) (lf 9150512902146787754038) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16108069098) (lf 107759119622212) (lf 16108069098) (lf 16108069098)) (node (lf 3178809) (lf 972892978165727252) (lf 3178809) (lf 3178809))) (node (node (lf 1564823) (lf 9298122862643030704144) (lf 1564823) (lf 1564823)) (node (lf 13893165199) (lf 8043708267617806041160) (lf 13893165199) (lf 13893165199)) (node (lf 2023543) (lf 1062926485121237000) (lf 2023543) (lf 2023543)) (node (lf 3318163) (lf 8707809052178392956970) (lf 3318163) (lf 3318163)))) (node (node (node (lf 42333143965709) (lf 1080971123154092056) (lf 909830485801779260) (lf 42333143965709)) (node (lf 1548467) (lf 9297942725255005323292) (lf 1548467) (lf 1548467)) (node (lf 121510733439131) (lf 801717705861644300) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513899808129212) (lf 666609714423037964) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 83418980732527781374738436) (lf 1135014321366990912) (lf 990910679370924114) (lf 83418980732527781374738436)) (node (lf 139101174472861) (lf 864786791067549742) (lf 139101174472861) (lf 139101174472861)) (node (lf 7449944167) (lf 105014769811498) (lf 7449944167) (lf 7449944167)) (node (lf 3522833) (lf 8707809035685718540300) (lf 3522833) (lf 3522833))) (node (node (lf 51131384569877) (lf 8855139796094808195088) (lf 51131384569877) (lf 51131384569877)) (node (lf 57729259986953) (lf 8855337977568157040698) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911055) (lf 990902975072010314) (lf 16040911055) (lf 16040911055)) (node (lf 3195205) (lf 891806189405683750) (lf 3195205) (lf 3195205))) (node (node (lf 12953329809) (lf 6862972505321892069400) (lf 12953329809) (lf 12953329809)) (node (lf 50033483997203) (lf 981897974504865868) (lf 50033483997203) (lf 50033483997203)) (node (lf 9150697582724241866934) (lf 93462246801416) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 3482023) (lf 7305793456577180106802) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 286725) (lf 3277173) (lf 8707746006181656166450) (lf 286725)) (node (lf 417827) (lf 9150368770466037219352) (lf 417827) (lf 417827)) (node (lf 102158438002440724053245970) (lf 119852807913548) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13872496543863466164280) (lf 1062942977795899400) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 85771571798154) (lf 878304192388087836) (lf 990910677894529084) (lf 85771571798154)) (node (lf 16443138197) (lf 819740899725983772) (lf 16443138197) (lf 16443138197)) (node (lf 138003407855771) (lf 846753702135431180) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056879) (lf 972858892767887372) (lf 1056879) (lf 1056879))) (node (node (lf 10268876947) (lf 109964249694280) (lf 8707854110164899299410) (lf 10268876947)) (node (lf 516155) (lf 8855337970971087274030) (lf 516155) (lf 516155)) (node (lf 6912794663) (lf 882803389875388466) (lf 6912794663) (lf 6912794663)) (node (lf 3326229) (lf 1098997065730392076) (lf 3326229) (lf 3326229))) (node (node (lf 85837127663781805736280076) (lf 783705505637187600) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13490512069) (lf 1116994970222952506) (lf 13490512069) (lf 13490512069)) (node (lf 62129856946281) (lf 1098989367538212938) (lf 62129856946281) (lf 62129856946281)) (node (lf 3162439) (lf 107756703383590) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409392645) (lf 3441021) (lf 1062952873400696888) (lf 1409392645)) (node (lf 128654538793098) (lf 9297996766251510611992) (lf 128654538793098) (lf 128654538793098)) (node (lf 51132995510293) (lf 1135020364117213262) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255135803) (lf 14495973384) (lf 8255135803) (lf 8255135803))) (node (node (lf 11745222795) (lf 900827139535339566) (lf 972888583340376132) (lf 11745222795)) (node (lf 135252682399894) (lf 9150449837458353291292) (lf 135252682399894) (lf 135252682399894)) (node (lf 68725718556701) (lf 105013292875796) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958079) (lf 972870987395973132) (lf 1958079) (lf 1958079))) (node (node (lf 12282159251) (lf 963883583041880142) (lf 12282159251) (lf 12282159251)) (node (lf 1597507) (lf 9298239972726016966702) (lf 1597507) (lf 1597507)) (node (lf 7181262891) (lf 12818645048) (lf 7181262891) (lf 7181262891)) (node (lf 3473695) (lf 882786895388934164) (lf 3473695) (lf 3473695))) (node (node (lf 6936696433977169445004) (lf 9297996761853464100880) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1053962173398212802) (lf 9298059838636526469184) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7852679219) (lf 134154915668084) (lf 7852679219) (lf 7852679219)) (node (lf 3359055) (lf 1062970465587003430) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9739988966106397196292) (lf 878297594512916496) (lf 1062960569982206008) (lf 9739988966106397196292)) (node (lf 11142328850567594819598) (lf 927825091357147160) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1108004270019068102) (lf 12818104328) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 68727329366109) (lf 118760409694216) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1187983) (lf 107214598209590) (lf 9003002007648207601732) (lf 1187983)) (node (lf 102816351084699) (lf 1134992876326453276) (lf 102816351084699) (lf 102816351084699)) (node (lf 2105565) (lf 81370840555540) (lf 2105565) (lf 2105565)) (node (lf 2105585) (lf 76972793724940) (lf 2105585) (lf 2105585))) (node (node (lf 87971199107220) (lf 1135026965952036954) (lf 87971199107220) (lf 87971199107220)) (node (lf 97926681115941660810297348) (lf 7600959378354602573878) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129722662989) (lf 1062954528037240892) (lf 62129722662989) (lf 62129722662989)) (node (lf 3440943) (lf 972885281584218132) (lf 3440943) (lf 3440943))) (node (node (lf 516111) (lf 981863889644388368) (lf 516111) (lf 516111)) (node (lf 12249124504285601153036) (lf 9150666030031676768320) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68727597867093) (lf 765688905285599240) (lf 68727597867093) (lf 68727597867093)) (node (lf 3359067) (lf 7231970447087142141994) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11476885643) (lf 878301993096364056) (lf 972885284268572732) (lf 11476885643)) (node (lf 63225878437907) (lf 8855419023669752184856) (lf 63225878437907) (lf 63225878437907)) (node (lf 1794139) (lf 120959097602056) (lf 1794139) (lf 1794139)) (node (lf 141304224719069) (lf 1098993765584617480) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14161207443) (lf 900825483422752832) (lf 972892981789605962) (lf 14161207443)) (node (lf 8389140541) (lf 7084369475098456277038) (lf 8389140541) (lf 8389140541)) (node (lf 1990891) (lf 129749620351014) (lf 1990891) (lf 1990891)) (node (lf 3227913) (lf 8707745985290935238668) (lf 3227913) (lf 3227913))) (node (node (lf 14698111123) (lf 9150269686876188377104) (lf 14698111123) (lf 14698111123)) (node (lf 118210990497927) (lf 9298276005921082507318) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584211047) (lf 945864778902454335) (lf 7584211047) (lf 7584211047)) (node (lf 3506491) (lf 118757188763668) (lf 3506491) (lf 3506491))) (node (node (lf 4362346525) (lf 6715317487938654404632) (lf 4362346525) (lf 4362346525)) (node (lf 1974479) (lf 1117002666804412488) (lf 1974479) (lf 1974479)) (node (lf 7986798679) (lf 891794094777597960) (lf 7986798679) (lf 7986798679)) (node (lf 3342691) (lf 1062942977796407338) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 155659) (lf 3375481) (lf 945853785262669874) (lf 155659)) (node (lf 10847144907794593103878) (lf 7379517368183718068248) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1089990970954113218) (lf 981902372551442508) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 141303956283609) (lf 891810587452260360) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10470162573) (lf 85767007789084) (lf 990895279094595644) (lf 10470162573)) (node (lf 2007189) (lf 7379535384781250838556) (lf 2007189) (lf 2007189)) (node (lf 1126020867820241050) (lf 909804096918732812) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 974959) (lf 9002677717688710758412) (lf 974959) (lf 974959))) (node (node (lf 1237015) (lf 1117002671837872200) (lf 9003074072938827055186) (lf 1237015)) (node (lf 1564859) (lf 963865983540887598) (lf 1564859) (lf 1564859)) (node (lf 66528037642343) (lf 1062954527366152242) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473689) (lf 1062926485121990668) (lf 3473689) (lf 3473689))) (node (node (lf 121506572230805) (lf 9297942718657935556624) (lf 121506572230805) (lf 121506572230805)) (node (lf 118760746303684) (lf 1135009369000935482) (lf 118760746303684) (lf 118760746303684)) (node (lf 1657386792662171752) (lf 115461539561554) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3342663) (lf 129749620293670) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617319431) (lf 3359103) (lf 945863679390810168) (lf 2617319431)) (node (lf 7315365931) (lf 864774696976515096) (lf 7315365931) (lf 7315365931)) (node (lf 12617996332616565440534) (lf 1080981565829988436) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16980598971) (lf 134148203675656) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892968591) (lf 963877534318641198) (lf 9002920942854914785348) (lf 13892968591)) (node (lf 66524816023577) (lf 900805693018800156) (lf 66524816023577) (lf 66524816023577)) (node (lf 12839492372788973043740) (lf 105013293023252) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8658067569) (lf 7231925394598193938444) (lf 8658067569) (lf 8658067569))) (node (node (lf 14429905047) (lf 1135020368882270286) (lf 14429905047) (lf 14429905047)) (node (lf 680003) (lf 837769591886659638) (lf 680003) (lf 680003)) (node (lf 15906726059) (lf 134153237332024) (lf 15906726059) (lf 15906726059)) (node (lf 3211559) (lf 81370840236052) (lf 3211559) (lf 3211559))) (node (node (lf 8117414155484147122316) (lf 7896071233846752313360) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8634058124478159274122) (lf 981890277923455040) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846332147) (lf 1062970471157170268) (lf 16846332147) (lf 16846332147)) (node (lf 3490127) (lf 801734195918815274) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1138699) (lf 900827137522073616) (lf 14496366648) (lf 1138699)) (node (lf 1581231) (lf 1080947480969445400) (lf 1581231) (lf 1581231)) (node (lf 1108003719927611542) (lf 97862910623752) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 114852675792889672658419804) (lf 1098986069003108360) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1204243) (lf 1116999922186387510) (lf 7748542346939895201862) (lf 1204243)) (node (lf 9224227824150620029098) (lf 9150512887853136592924) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140752254075040) (lf 105014769303590) (lf 140752254075040) (lf 140752254075040)) (node (lf 3187075) (lf 7453331359479384997900) (lf 3187075) (lf 3187075))) (node (node (lf 118757994471572) (lf 5756068777307456864272) (lf 118757994471572) (lf 118757994471572)) (node (lf 1614018) (lf 9298059833138968330294) (lf 1614018) (lf 1614018)) (node (lf 7584194637) (lf 909834889686761540) (lf 7584194637) (lf 7584194637)) (node (lf 3162419) (lf 9002893894868871446548) (lf 3162419) (lf 3162419))) (node (node (lf 1319063) (lf 7896134284241535614992) (lf 1319063) (lf 1319063)) (node (lf 43435743043599) (lf 109956800544840) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724918087124272316500) (lf 882782497342062600) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3490139) (lf 7453367404769078444074) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1155085) (lf 107212584878104) (lf 9002893916859104002108) (lf 1155085)) (node (lf 11289920815357025861650) (lf 9298275989428408090648) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 67626072694859) (lf 129755190755336) (lf 67626072694859) (lf 67626072694859)) (node (lf 139104664527069) (lf 120953259130888) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 7748434236364146507923) (lf 107215269232704) (lf 118760812642378) (lf 7748434236364146507923)) (node (lf 106115557187741) (lf 7084387489496965791790) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315726437) (lf 105014769418282) (lf 7315726437) (lf 7315726437)) (node (lf 3260685) (lf 891789699013197836) (lf 3260685) (lf 3260685))) (node (node (lf 8043618171440365453450) (lf 7084252365015470014480) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7896134315035445444742) (lf 8043645209526441345082) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449731119) (lf 990900776048754758) (lf 7449731119) (lf 7449731119)) (node (lf 3408193) (lf 8707854076080038838292) (lf 3408193) (lf 3408193))) (node (node (lf 10805813401) (lf 702645109854011416) (lf 10805813401) (lf 10805813401)) (node (lf 1974417) (lf 8855419050058031251528) (lf 1974417) (lf 1974417)) (node (lf 16712130775) (lf 1062930883167813640) (lf 16712130775) (lf 16712130775)) (node (lf 3244397) (lf 990889780730855474) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1597575) (lf 3473785) (lf 1098976173398753330) (lf 1597575)) (node (lf 3154468875) (lf 8855256894083166552088) (lf 3154468875) (lf 3154468875)) (node (lf 8929206034056095482002) (lf 1117012562409111628) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905708437720) (lf 97863514603528) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 3154255887) (lf 963877533110681628) (lf 7453376426261984362564) (lf 3154255887)) (node (lf 31339772698647) (lf 9150422815860589019164) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398294605) (lf 118756651819020) (lf 51133398294605) (lf 51133398294605)) (node (lf 2105591) (lf 882782497342275596) (lf 2105591) (lf 2105591))) (node (node (lf 5838675991) (lf 113262784528460) (lf 129756868477032) (lf 5838675991)) (node (lf 11806208975238779568160) (lf 927837186387722286) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13282160193960349040712) (lf 107758515421240) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3391773) (lf 846758097832951828) (lf 3391773) (lf 3391773))) (node (node (lf 88521223348365) (lf 819734302656217104) (lf 88521223348365) (lf 88521223348365)) (node (lf 58829979623499) (lf 9298276008120105762874) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194349) (lf 1098993770618060882) (lf 16175194349) (lf 16175194349)) (node (lf 3162443) (lf 990895278289027110) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355835527) (lf 3473791) (lf 1062957271447273528) (lf 13355835527)) (node (lf 164933992415274) (lf 9150449835259330035736) (lf 164933992415274) (lf 164933992415274)) (node (lf 119311441748167) (lf 1135039055815114836) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846250171) (lf 945859281344233480) (lf 16846250171) (lf 16846250171))) (node (node (lf 18143082815497) (lf 837769590745808950) (lf 8707809066472044118084) (lf 18143082815497)) (node (lf 1531963) (lf 9150485866255372320796) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 891794096455729172) (lf 14832853149) (lf 14832853149)) (node (lf 8657969217) (lf 9002812825677532119052) (lf 8657969217) (lf 8657969217))) (node (node (lf 31337759301641) (lf 136352529055828) (lf 31337759301641) (lf 31337759301641)) (node (lf 1728707) (lf 7379562420672666271798) (lf 1728707) (lf 1728707)) (node (lf 16846250155) (lf 909830485197799484) (lf 16846250155) (lf 16846250155)) (node (lf 3162411) (lf 7453331363877431509012) (lf 3162411) (lf 3162411))) (node (node (lf 270351) (lf 900799095412162576) (lf 270351) (lf 270351)) (node (lf 59929625469003) (lf 927847081992372288) (lf 59929625469003) (lf 59929625469003)) (node (lf 16577880243) (lf 129755190755432) (lf 16577880243) (lf 16577880243)) (node (lf 3277139) (lf 846770192461004842) (lf 3277139) (lf 3277139)))) (node (node (node (lf 5033385995) (lf 107212048072720) (lf 1062970465587003448) (lf 5033385995)) (node (lf 16174669969) (lf 8855364980474223640600) (lf 16174669969) (lf 16174669969)) (node (lf 136903762043081) (lf 103360468844552) (lf 136903762043081) (lf 136903762043081)) (node (lf 114852565098911132447113276) (lf 990900775847247880) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5570207763) (lf 107214866579514) (lf 8707809067571555745862) (lf 5570207763)) (node (lf 1548349) (lf 1134992876326518812) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 107764957872166) (lf 876647) (lf 876647)) (node (lf 3260675) (lf 846753702739410956) (lf 3260675) (lf 3260675))) (node (node (lf 6107144219) (lf 7084234350616960499728) (lf 6107144219) (lf 6107144219)) (node (lf 43435608825863) (lf 1080963973643862070) (lf 43435608825863) (lf 43435608825863)) (node (lf 139104396091627) (lf 118760409915460) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326259) (lf 8117477200926966628372) (lf 3326259) (lf 3326259))) (node (node (lf 1269903) (lf 1116971880478834704) (lf 1269903) (lf 1269903)) (node (lf 16040714443) (lf 1117002666804346952) (lf 16040714443) (lf 16040714443)) (node (lf 16980549875) (lf 118756651139080) (lf 16980549875) (lf 16980549875)) (node (lf 3277149) (lf 9002893906963499352106) (lf 3277149) (lf 3277149)))) (node (node (node (lf 42333143932939) (lf 107212584943640) (lf 891816087292264508) (lf 42333143932939)) (node (lf 12550824083) (lf 783712102706954268) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357895706) (lf 860268902083624972) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513900345131228) (lf 134148204068872) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 46731190509587) (lf 981891934036115520) (lf 8707854105766852788298) (lf 46731190509587)) (node (lf 139100906021021) (lf 8855274920576303972398) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693637) (lf 945860936517435434) (lf 7315693637) (lf 7315693637)) (node (lf 3440913) (lf 8707773006888699510796) (lf 3440913) (lf 3440913))) (node (node (lf 51129505521677) (lf 702640712344371216) (lf 51129505521677) (lf 51129505521677)) (node (lf 1646665) (lf 900822185156345914) (lf 1646665) (lf 1646665)) (node (lf 16175194287) (lf 945866978798223434) (lf 16175194287) (lf 16175194287)) (node (lf 3522881) (lf 9003074038853966594068) (lf 3522881) (lf 3522881))) (node (node (lf 10805780625) (lf 9150287705672744402968) (lf 10805780625) (lf 10805780625)) (node (lf 63227757764691) (lf 9298276015816687157320) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577781975) (lf 103358119854088) (lf 16577781975) (lf 16577781975)) (node (lf 3408241) (lf 8117414167024857743410) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 106662426919046) (lf 3219847) (lf 945859281344233528) (lf 106662426919046)) (node (lf 129205167055019) (lf 837753098675372056) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327135158341) (lf 1135043453861691468) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389615731) (lf 107756703383560) (lf 8389615731) (lf 8389615731))) (node (node (lf 5301985295) (lf 1135014318951071772) (lf 891820485338775620) (lf 5301985295)) (node (lf 135801968418967) (lf 7600923335263932383260) (lf 135801968418967) (lf 135801968418967)) (node (lf 51133398229021) (lf 76972794044428) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056431) (lf 1062926485121449996) (lf 2056431) (lf 2056431))) (node (node (lf 10268893331) (lf 131954482479180) (lf 1098999263142936668) (lf 10268893331)) (node (lf 11806492703664705568800) (lf 1080959575597416494) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449976939) (lf 115461539381304) (lf 7449976939) (lf 7449976939)) (node (lf 3522845) (lf 765693304271880212) (lf 3522845) (lf 3522845))) (node (node (lf 103914386137229) (lf 837748700628860944) (lf 103914386137229) (lf 103914386137229)) (node (lf 99740291233316286277107722) (lf 7896107289032050409536) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1974509) (lf 14496366687) (lf 1974509) (lf 1974509)) (node (lf 3293515) (lf 990899676335603750) (lf 3293515) (lf 3293515)))) (node (node (node (lf 40133315338247) (lf 107215269134371) (lf 108858631045176) (lf 40133315338247)) (node (lf 1433647) (lf 900803493995544600) (lf 1433647) (lf 1433647)) (node (lf 119311441649815) (lf 105012755791880) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727732084845) (lf 1062952873400696840) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1224996691971784712) (lf 900819985864613942) (lf 1062968272469459012) (lf 1224996691971784712)) (node (lf 94905178124558541550665754) (lf 963856087936237596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 118760074805268) (lf 778327) (lf 778327)) (node (lf 17249050817) (lf 909804095509299212) (lf 17249050817) (lf 17249050817))) (node (node (lf 10330428900450345598996) (lf 1117010368419266646) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 46734412128261) (lf 8855301946572114755638) (lf 46734412128261) (lf 46734412128261)) (node (lf 68727060930667) (lf 990895278490615868) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506477) (lf 9002857866071852417044) (lf 3506477) (lf 3506477))) (node (node (lf 516123) (lf 9150485859658302554128) (lf 516123) (lf 516123)) (node (lf 51132458639373) (lf 1080969471202066496) (lf 51132458639373) (lf 51132458639373)) (node (lf 9224480056519836713138) (lf 1099008064269221996) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3424599) (lf 990885382684344362) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11476770955) (lf 1116999919636250640) (lf 1099008059235991608) (lf 11476770955)) (node (lf 16174817425) (lf 1080947480969510936) (lf 16174817425) (lf 16174817425)) (node (lf 14564270233) (lf 111057050353672) (lf 14564270233) (lf 14564270233)) (node (lf 139105067180253) (lf 1062960569982205960) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10403094675) (lf 981891933633462330) (lf 8707854103567829532742) (lf 10403094675)) (node (lf 4094124061) (lf 9150666010240467468316) (lf 4094124061) (lf 4094124061)) (node (lf 106994141370981130044981282) (lf 14497079334) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 7748515293456293724172) (lf 3326211) (lf 3326211))) (node (node (lf 10537361547) (lf 684626313834856464) (lf 10537361547) (lf 10537361547)) (node (lf 98531217785703672605851654) (lf 1080963973643927606) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16913375466) (lf 1062957271447494724) (lf 16913375466) (lf 16913375466)) (node (lf 3359035) (lf 8117513229723985657876) (lf 3359035) (lf 3359035))) (node (node (lf 1564815) (lf 9298140877041540218896) (lf 1564815) (lf 1564815)) (node (lf 16040714383) (lf 9150512912042392404040) (lf 16040714383) (lf 16040714383)) (node (lf 8121147507) (lf 1098955282677071880) (lf 8121147507) (lf 8121147507)) (node (lf 3514795) (lf 118758665158698) (lf 3514795) (lf 3514795)))) (node (node (node (lf 5167521805) (lf 1116999920173121560) (lf 8707773033276978577468) (lf 5167521805)) (node (lf 12685041813) (lf 6863008536317934354460) (lf 12685041813) (lf 12685041813)) (node (lf 138003542139083) (lf 76970042261516) (lf 138003542139083) (lf 138003542139083)) (node (lf 9335178535360133824700) (lf 6936642381429482881036) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10182981046451145187346) (lf 109964249628744) (lf 118761349513298) (lf 10182981046451145187346)) (node (lf 16980091037) (lf 864786791604420654) (lf 16980091037) (lf 16980091037)) (node (lf 7047274567) (lf 1062954526829281322) (lf 7047274567) (lf 7047274567)) (node (lf 3178773) (lf 9002956940865608237068) (lf 3178773) (lf 3178773))) (node (node (lf 51131384569869) (lf 9150287701274697891856) (lf 51131384569869) (lf 51131384569869)) (node (lf 57729259970569) (lf 9150485882748046737466) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911023) (lf 111063493050442) (lf 16040911023) (lf 16040911023)) (node (lf 3227973) (lf 118758664650790) (lf 3227973) (lf 3227973))) (node (node (lf 1319057) (lf 7084333434206809341976) (lf 1319057) (lf 1319057)) (node (lf 50033618214931) (lf 1080977167783411788) (lf 50033618214931) (lf 50033618214931)) (node (lf 2039929) (lf 846770192460890120) (lf 2039929) (lf 2039929)) (node (lf 3506545) (lf 7453367409167124955186) (lf 3506545) (lf 3506545)))))))
set_option maxRecDepth 524288 in
private def p32214 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdbe199836e87570cd41d543ad866a0eb220ac33708290c961868324a25f0cd489751638622458a386c8150e19487e7498f8f04623de2391c723039548760158346a43746c41a347c38fbe1f0a3adc8150eb548662e78347242f1e0c404521581aa47c2909c24900c6089a908c7051011483e0fd845f029948360b58fce815702ac053801e868f0ca41a34f5d9eba108c20f8f469ebb3d7421590b088270cdc209520b82aa0612904c4232165481e0b580a103c11c7e3bc871ea40b06141198182a407056c31383f508e9480631782cea3ff01ec8c18182a3fb087c16751fb8aea15cc27651f98622048c1504813902a204a8fbd1f723f205f40bf8dc2a3f337ac0bc8dd8a3ef378c6e6817b1c7547d67b890c7084244228f9c6970d3a19da8f8c329005604048d88346882716f42095085a3ba2a9c16c8a969e7f3cfc842842120dd104e0768412a3df28dc16c8a24a3db117c8f5c1fb0d7a133a168c30f05a147a60e681d5028d479e22f91e583f6133a8f1d1df03de07540d551e181c61052136c20704d9477e0f78146a3bb0b7c1728b72a3b70cdc0718412a3b318bc16851d78d7e0c928eac3370825474e27f80310a32474602591cf8fda1ba63ee86e8a2bf0c340fc82fb06491d0e8af8742a39b025c12342d3861e0b4a8e5c30f0c5e0b4a8e4c1610359471e29c806b045147162798518a38715fc2bd84ec86870ca41a151c1871e0f6c1ba50d9936e01ec5554ef79dee42f41be909a9def0dfc1bd90d89d0f3b0c09c8e869de73bcc77b8ee307663c2a77bcef31dee0ec477351bf86fe13cc1a34ef7876e3bce77b8ef3077a3b728dec69d0d2a18628ddc125089546e61dc83b5218946de01491b589ee0d223c1c7dd0f0546ce0e681d502991c163ee8704a3631e14383c76b0e0d46be7308e73083e39228d6c3bd077e37728d5c4e109c618ea8d4c30d0d96080419251a7897e1e9c3d688310ffa1bcc3e080bd036a10ca8d2c56b0616025c12251a3904620943fb51a18ad615342c8519f8d620c6a3a7c24d00ca02bc1d5414f903a1d3a0a5c14b039e053a14dc30905354676372877ca33700941a25199866600dc0578374a32f01841d4519582c6057c1d45193a282007c0ae81e0a32320c43a14717904a1c5a8c7c125029946368af87a6a31718ac31484eca31314c42c1518780c20eaa8c2c535074e18c42765183837a02f28c0c15708ed45fe03083aca2fb14b42ae517b824607e40a651798c4e056c15f41b1861e18e435441af835e07340d851778856035408151758a0e00d41b046e5903e1b9230dc0cd0115185e30d86970c2d45ce35d8676a2e31e1c3bd516f8b3e45b633a8560a2d7191c21485d0a2d305c40815167810e06340cb81e08fdf1dfc40687eea2cb19242e846d98db2201c2e851638bf604bc15247978f2e20743bd515989f200ac2158348a2a7108c06b8102a2a30cbc2d280d708111c0e3f98702a29318247ebc7110fbe20627e7c62d091d3c6602f80868f3f0cd429c806b07551cd6145827d1e451cb631b82ce800f037c06e81e0800302440598041012e001c3cf834f00020094045805f011e008c3968cb31e9a167c2b0855d05fe14a412682610d7e07cc192472d8116017c04781a1033e1cb2397c74f103a200a396c28f05061cb48669037200e3e8c30091488e5b167c2b0855d0a5614a433d869b0d7e093413046d38a321a068a9872c800300940118f4b00021cd2003c09700860264059800722b119fe2c083e2801319fc34a8680800f001c1a78fd7004a008c045805f00c23d0c7e780091e311b3e0918146801313bc00480030a024544396872f0d9e1b4c3f487990a2e153c1ce4fd7804a0a24147808b1fae017c8b18f7b045e3e427ebc08f0116067c02f906f045e3f5a8b1c4ef0a02454439686cf0fd214643008fa1a03608bc7dc4007800e0d3c01280231e96009439ac28f2195001e1a780068dc31b8439a478d8e661d463ee878c800f00940118f4b00030a0c81a8007000a000480287511f410d2e198834aa2b3025c8ac51618d26164c417915f90621fd28aec72f103e1e628adc81d0f2d4566020879e8f0f1b3c3c35151800e0004280820e8f3f1e7c1a79150a2af1e1c8a9c81d0fd14546012802122a23a5a3cfc79f22a51e8e3fe87a28e6f207439b434b871a0d2a8aac12503c13f3e29185211f9d1ede36c87b68fd71b4c3f5515380423a723a9c6d90ea51e263698788a2a3009401080231d023aec8a8828f22921804774434d86620d323cfc0210046001c00280010f3e3a2c1478ec71e221d4614a85a7041609b4397881f0ea1454674082831d5d453e40f872e869f0cc41a7479f9d660a0c74546dd8dba1e7a8a6c6b30c09452e198838b069945260038001052a0ad48a2820aa28f207439651458e5a20743ae51438a02146237cc7fd0df14506094812d003d44fe0958127003d44f6090811f003d44ee0b1848ea273025c05f51378aa601fc1e341c7838e06f431182c10caa44d63af883110410c76182831c817301ec05c5133839e07540d65131a26240cc1da9044a2630ee41df902ca25f057c0b183aca25b44b482383c1205944b61dd83b5206d44ae1e09062a253109420c904ca24f449c76c83bf2121449e1e083bd1da939561bc837f1ca944961fa891aa227449478283bf222544961e083bd1e01) (ReplayFast.packedGroup 6 0x1c9c05e5305805e0842981c04502814c0629b8228a5ff188432a52e9a5d2061297ec12705414bee097844ca5f3049422641c7842a071a97bc337066a1232973c215234a4b9c16052f582c206aa979c5e905354bc635781e50a9a4bbe03d919ea5134a243d552ed8e4a1ec290cd219017d4bae92c8186a5d31c743b352e78ec21d1292dc1550c46496c0c352e58e1a1c82971c02f0a0246d2970d2590ca54b7e0ab8474a5bb1fac26f52a787a60f4427f92a7073d4b6e28c92d98fd61df296bc70d0ee20c7a96ac50b06e54b4e0918148a5a3058c25b81aca59f09742b052cd81f2060a965c31d030e4b2638e8774a58f026405e52c58a964a8a94bc155252d05760ae815f003d4b0e2a78590a52f0b8c94b52c1822a0502393c6f90e4d4afe3e487a8a57b1fd42c852bb82c2472a954c56b012e1ec43d386fd0e9a1fd48d292a901794ae634b869d0cf94ade35882e725194ad635e862f0cf94ace3d383d0a56317cc35452af87264ab62b783d08b6f16dc35452ab8ade0912954c2310b214a9e36e8728a54b18b425a867ca547025c2b5919ea543055416d8186a49b0ba4926529fa43202f294ec09701794a6e10991a4a533055494bc62305814a562978224a5271ac4948c31d0caa4a3e403876ea51b07b403f9262a517085416052898f7e10ca943c455231d4a1602280bea4ff01ec93f52618d6e4982941c70d0ded4a060de9262a4ff025c10a80bd234a4644379527d83b6051a23bc627072611da93dc31b0e22050293cd13f054d49de04f83d2a4eb025c2b586af24e715348cf52718c72124a937c0f9027d49b62f4926b823a10ca934c123054948ce2b49232a4cf02641e9837d0b25499604b9263863a48e405e5261a482497e9148590a4bb152c35784a902ae18841c98655248a11da38ac7c70e29496e32a92598e3e20b292bc15b0c4e0b0292ac18723ff47fc05e525382b611da928c123054d460e8c18186a49f48e418e524d8d620c72925c163092149262b483d0a48f188423b52458ed620aa911c623106e15ac10a87f523221d7c9118244838f188c32a81c710424644122524382da18e4248459581f206122c7c5950d0e163a920c1e7247f1adc18e523d8caa48ee3468590a4731bec3ba5237863a08f491ac73d0ee548ce04c83d0a4631fec2c9522f82aa061a916c061011948ae2b4835307a548a63bb8800a44f020c2a7823ca44b03c40d447118e221dd2911c1bd058148861fa8474a337466c05f52198f4e1bca901c56f048d47fe37c871aa3fb1edc3c051d38c4211d28e6d1a30ca946fe0ed814ca3731e0c39451b7822e04fa8dac6db0e5146860e587e6a33f02f42c8919b8dfa20028c2c73b0479460627c9218a2ef18843ef516b813202fa89cc213058120ee0f291fe90730df48e9474f866a1d3a41bc6af234120d627a916a8173079405c4833897a480a418c31323f920961dd91b890470f048db481f804a46fa40ec30b23992056182919e901b0ca48da47fd8652466a3efc4bd23011f7619a91848f9f00ac8bb473585121cd2134c20704d10c7e182831e848b0c2c122421b840a086a1d0c32d07411de60f6913886b70cac1ad436186560d8214ec309053908461018210841b080c106420f8406083a105c2030415091e1858246873b0cb41ce42bd860e0af2137c20704dd09ae103826a86370c1418d4319860a0c6218bc305062d0d16194834486830ca41a0434986520d22203c32f080d0d76195835c86bf0cac1af436386560d8a201c32f0805102e197840a880b0cbc2024477897a11da1e8c4c107a11c963bc87248eef1de43bb47698ef21da23a6c7790e991d063bc87408e271de438946fd8ef21bf20e5c7df03951c763ef871c8f4b1f7c3d247af8fbe1eba3b5c7df0f9d1bee3ef86fa8e231f7c38840118ed60042378c76b0de11bae3b586ea8eaf1dac3ab46db8fba1b6a3ecc7dd0fb11fee3fe87fa8f5b1ff43d647958ffa1e523a4c7fd0e911cf63fe873c8f7f20543df4793902a1e4a403c82510451f2641287c88f4320943d04761904a1d8239dc8250e751f8e41887e28dbf20c436f47c790621f1a3ddc8310f751e9e41887a68ebf20c43af475990621d623f9c7f3100d1f5e3f987d68fab20343ea479b901a1e6a376c80d0dd915c640f85708fc320743f046cd903a1b323d9c81d0f651a4e41b8692905f20ec34947f190661a4a3f3c8390d251f9641a86928fc720bc34945718fe215c226fc7e309bd1f863f084de8e571f9c26f47298fca137a0e5c72903951c9e39381ca8e4b1cac0e547218e4a072a36fc7210395004636f80108db71b6c00846d78dae004236ac6d500211b4636880108d9b1b3400842bf860e0afa160c307058111d625e8474886312fc2184435897e10d2217c4bf085d10ce25f843287a713041e9439b865a0e6a1cfc32d073d0e66196839888130cbc2045201861e48028ebc30d23ad476618791d8a3c30cdc8f05195866a46528cbc335232d45fe19a917ea2b30ca48ac5179860e45e28c3c335230d45d619591748e5b0c3c396424d862609321d7c335075d0ea619a83a8874f0cd41d342a386220a8a153c311054d103e19b840e85ab0c3c16a42cf861e0b3a166c30f0599105e19b841688230cdc208437386660dca150c31105410a9618882a486eb0ccc1ba437186660dc21b6c33306d9)) (q (ReplayFast.packedGroup 6 0x14b41d553c38a720eb29dfc16309254ef6280802f041d4596029852122c94eee27f837d00620d7a9ccc62f0cf14cbe2809304a61b13fc1be8518a3df453c36851dd898644828b2c3bb07391ee63dc91538e0e04026dfc3c10689365e2fd932e9b27004c1d54d8f85ee4c3269cc26f0f9e0b8c2e84cbb8d6a0c6c65d8604965f0a545974d1f834a346268dc1e725953466066808e99ef079c35b92ca965f0c3c1888313165e08545754cd7852a34aa666c0db0b561022664c37f009532ee3bb881a99631ad4302881b0eee0c7a59ac6b5063d00ce10180550066004253fc30f06220c345958b3505d229fa655c6e10f09328e26c826c9933006430d4c9185c62db2642c171011931de36686fe900b068404648039006172a382cca305064ef463d8755040609f466487051a2a32bc68f8c811a220ca4015842b0b4a035c41c916519de200c40485230f661f843c1840709f6141c8ac8347085a34641d9837706da0f5468d4705999209f46518283277a31ec3aa82030e0a32246a98cb31a6620e419785a522ca33c440185230fc214046ad47058eaa080c1948705197631dc65885a5083e20e43248cab0ba2148c40187e10a023312382c8051b1e1c1441c8cfd045e350a382c02b190a4594404870522a605f464c84c3192920163aa82030a02180440285a5192234e441c822f19ed201621583290b9e200c40488050fc21e0c3f591590a821452664c28505064ef463d93bb199a365c6979399084236ec6398139277d328e1428cc91b7e328a664c283277a31ec187869b0d4a0c342e091ef19ae33246c9802b0856035c2d28d2b04fa351c30991dd1b6d335e1418cd7190209f40e981d9190a069c2e0830f0d361a941868c9d0c264f063009084a77f0dfc8f851dd8c0247742e79211020547be2e081dd061e1a6c0e986a5061a0a0c13e8cb31a6634546ad861318b2051c300813923dd4ef69de84f109f2356a9ded3bb09e60a146dd53bb850a35829dcc01301154ede0b8808ea76b00640455399819e4e629d9c2ad055e2cf2023c02f0272011a8b2c4230b4a45929d8c54b233d4ebe35992a2a75b107c2e753ab8c02173a9d4c0cd011136fe66b8dbea74f03349b253a588d20e7a9d1c049239e145a9d0d3a1004a008464453a198b200a461f539f89fe145a6a5cc5906fa352a9cec5b123a94e6e59b82ad17494e6606b830f062231ec13d85b31b2d4e5e028805319e24dd46a753958ea21ca29c9c0250f0a1df437587eb00960ab48e253918dd6012a62ec37906fe31726d7cdbf084a36ba9c7c4e10abd4e363ad8720a71713842ac53898f5a1f029c3c5db270b139c2ac538389c215729c0ccd7187d4cb608b932d26ff3f5c09f537d89ce157a9bdc7f30b9d48562159214a6f300c40255377806204e40254c67877a319a9bac30f06264dce29c806b04554dc63e187e6a5bb4b7428c536f8a4e0e72675ca5119d32d6415482ad17653396260809f0395337e3c486d092a7254c155895699b734846d386011b39335e189830d0b3e03341304cd5a5920612669c4ff06b5334623c917e999f0164293839e994f0b6c1748b8e98f70c3c1888c4781da16f413d4b3f8a5a15624ffcbc7055a2cfa3aac7551072333c669830f0d360c44352830d19ca27fc653828f05060a24675861319a23354300908505722ccc0858b73055247ba4ffc7551072333c66981dd061e074c188830d01e227fc63d82850516334466a82b9188e051c09c8a0b05560b9c8f785d9144d31ee0788ce50eaa20e46678cd303ba0c3c34d81d30d4a0c4c67586130c02311c0a38139140e085451249ff81e21d5441c8ccf19a6077418781d306260c3462381470272286c10a89fe90730c3c189936a8eab334c0ee869b03a61a941868ce905120a2c6538ceb0eaa33943098601188e051c09c8a368eab339463d8ce90512329c013828b19d609f46688cd309e218043aa842b19be335c1a68389188e336c09c883899d331ec66a8233045a33a46679295861e0c4c94a47558b4e03549b7826d0eaa053c382880302020abc2e7536f85560aa49b6c1012422173a9b5c05f04454da61be84ff06c300c41b0536786f213fc8e2536586260c341305363886e476a9b0c5ab01b6101a9afc5b123c14d762b58590a6b70c1c31187e2a6b31adc931c1ed24c54d5e3bb882e8b770fd41c9849721d116de2dd85b6a6ab188c32a535380fa07940c3535183f60494267869708994d3e2f18602a69b1b3437f8100a55b027c956534b805e0094025919d06854d260b68639091d4d1e3618614a68b1b0c99f5343a4720c7a9a0c1550c460afa99fc1f5099d4cf62f4811d05394cee175821525314ce608b85e308614cde254925aa66b29bc512925b85c6496a999c5690b212cc6596851316614cc615681150bca0a72997c12f089d4cb62f18604a6573bcc41290a9078243da994c0eb01ce0782993d0f11e0a0ed485f5113a22642ea992c115022e2d52991c6b10c4212749485321861e05840f0531f82c20b4a98ec45f06994c6e02292c0a63307cc8eb52f3823a4bca92bc2d9042a495a98bc2c1262b0c74989c7610edd4c4602f9310a5b74b6c1a253118a5e089a95dc2f725754c3e0b091d8a61b12e40fa91c8a61746443b6831ea5cf189c973530983ca1abc03e92c4a57b1f8c95e518383ca1bec38e9182a60f) (ReplayFast.packedGroup 6 0xc6aa60c1eb0d6a1a7c34c811526fe507c2e094c0902b03e40f582e9094e2054a42c7710eea1c3438e9484a6ff04542f2937e99cb05546725481a9021c82a7ad4f5054953e622992faa9ef13a42c154f583aa0b52a79c5290ab54e269c4922aa9e30584179827105a15216a42813e813b1a7c34c809ca9df4d6c31182e31042194aa76c7c90fe153ae82984c320b153a679584c31e59539e294855c8af315f42bc54e584f20b42a20c6ad0b8e181283fd07f288241b2a71c01b01194d1e2ea9346a983530433c54e1a0a240c41e08ec2a9bf09d4151412d8896111c0968370a9bb0cdc19984468327064c04654db84ea0a92a6cc7af2455182e13a92688c0f182c3428606a9af01f477654d588c24f5a950c0832541534e0b181a8a9a30b7431194cf8b8e194aa56c3c31dc1113622694ad088d53368ea8492a99711dca64d2bf255d4a2604f811d2511496692c81848e471d8439154c78c460af2944c3530bd24a22a4bc6ad0b8e525aa62c4a329870cec1e454c18e1a0b5c3b8831aa97f03e40c454a3a94618129bfd37f0c0952f62a984a90312496432c54bb8032005405854b984e2458aa5bc11d08614cb62e3932ca8c351849e85289a5120f4aa5ac2e520cd52ce1fa8430a9631a14a2d4b65855e0aa45b254af88a24beaa23c6b3288d52b60948414a9570cec2528ee2a95309c49ec542f822a50ba372c0490da31b94368522f85be48baa53c4910916059c8ea54a58bc610caa51c8071021528625a8490853b1d6c14e4ef783860f4a723cef71c8d527e40a928f25fd52761bf8dfea937001c09854998bca0ab4304549789461962972d2e5027d44b68968ec91d760ecc75f54958c9a192482c54938a0e0d8aa48c3b310193f5e0a08fd70c0904be09782a6a91f114c30c50e39cea43241bd90e2a7a3141c9e8548da1f63c3c1da90c8a917445c78183c1217952263e4876ea90f4ca420a418b82ae4bac97f4189831206cc0c5548583760612a41c8210ca152063ad942ea8ff28ec5cc82af17ad51f65d18b4b05522902a3dcc35177e0aac5af5479a28e508aa3bc6b524f551d682d8e2d06fe40da93dc1eb24f5519602e9464a8e730242a68c0ca8e315345da48018a9a153c5ec47418e8220028cec16d05a901368ce804ca8df515c99f808ea29317948a4931aa8db00bca264e558a024ef4340c6810a2d391e7348e551c8d396e72d8e7706f2393aa35cf4b284a3dd2a34c6ad28cf179408a91a0a8cb0644043546387661ff2a30c7330ea245d2a2fc3bb07a1517622a836c8f231eec3c8545b86a610caa2cc625073d515e0d2808ea1430df41bf90a0a8ab473c024545380625132a28c6012235513e2f28608a89b0094024944ba33a1ff2a24c16105a1511e2c58609288b204c3fc54438f064ff2767cecf07663b32a20c3b51db150fe02f808a98ef31dc081543d804a0dfc01793bd2877501c024543987ae461aa1bc5a701aa09ba9ead3d5068950d606a940ea81b203c3025299840e4a629d5c4f12755502e015940aa63707a498d522385c2488a932c1ed24c91d3e189874ea7e300a49f853eb89e650326a5c02927d533961858ce498bb31746a552af813e4aba23bc15b08ed50ce0f6929ca8630b94920535188aa4d429a0c2e326814c6617c9318a49b079c92652d183ea4b42943c1fb250d20c631b883090470ca4411481f8652207a8afc6bf22bd4ff627993fca5f717ec97d542f8bca0a6aa16c01901960674044542b80720dbaa14c50906e1509e01b81e0a84b10942158f6ca84714041075421a142428c323909ca83f07ac09f487990f213b2a0ec1e703da07ac4a752678ad202643ba87730df61ebc3fd9267017d15e62bc84eca83715343578590a83302642b483d2a82f080436584cea82b017c11454138d321a7c33b54118d7218420f9c1f306494a860f392a0a3ff079c03d809923fe4a82a07c5a704d950361bc921ca74b0b5c0d344db88d2136c9d2537780464ddaa05c42127e1502601583470ef6053c06a826d266247c2380c6e50e01501e8a386e2a80b00bc28c8681041d500e02f8226a79b10641d893cca803095c04553ffa38a0d0296cc59f0ac1471696c91c4a7fb0dfc3fe539386fe4e4a9fdcad500f6275a9fcc5010a2d4fde29782288e4f1c9c05f52eda5da0f420bbc3bf005205dc05b808486b30ffc1ac86cc8dcf1b9c0425299865a4fdc06d929888db11b423591a0a7ef11a466653f58b3e156a9f9c8130fc91b9e373804886bf00d4283835ea5331edc36b45a98b4e1c1c27c83290f9e03542e885cf03c6055c2d4826f04da128423a82e3022a1f2c3e8875b0ed21c94998803325311b6636c8780a7e30ed41a45153a2a61e129f7c3870699027617f86788137026c04e86cca7db201c32853eb877e0d22908d2110ba14aae04f92aaa7d3068404746e78dda1b9a9f3c6b70ad207b49f2d231063d4f8e35b8318a46348c43b953e181c610429efc52d074d4b2e35e84b9267d4a06254807d03ca1abc174928125954f762f181170d6a0abc18f87710e1a1efc409814108660df430453db8c7205b416952918d62188494845a98b52188c13753d985ea47629ebc6c10c314f5696c8516a7a74ca48ea53d1806a083a9d2c05307724e9226dc4db08114f3e316848aa79b11a460353cb8a5e157a9e4c52f0ab94f1e2cf855ca78b))) (q (q (ReplayFast.packedGroup 6 0xdb4a9c95bb8a161aa2581c5690ad62c0aadcc6c308c2133a886c419084a4432adbd1c7049956d60f69580ab6700dc1b755b18ad604b2ad7c1ed06395116289856b288a4d3aad6c1ed0d6e499c18e47438ad6091c3a1812d8d6604b292fc56f255a497c12355ab89320fd488455a38ad21acc28985930ff21ffc3df95a2ab534d0c05e55a782c20bcc0d555a5a186107485a55a38f5e3bdaad0c5130c11567e2b49580a49f493c060535981324d62a22d4450b25062e0f282eb00f6062aacec535074d566e17c81f29de71dc43b6875b0ebe3bcc14d531785f646a23a2c2d9042a1adc2b58745048a06dc0de93168e8b1d148c887610eda0b040d9923eab334aac956925f8f5e1d2a082c6b724be0c6207fc105000a03faacbc1bd07a1011e0118046aa9b0684aa2537f8c5e4dfaa6fc1e92a99528631694a0a9b717d4a6d54498bea537aa17c2ad285d49de2b792768c1717d430554398c665122097c5fb025d4c3e2989438a5db0bdc987446d897a11b28e0c4c125d90d661958358a1db559c8e04f01a1763c041da90ecab2b24f44a183f51269564e0a08711062d56461a4958f89561f563ea877eab1b108c76f558b95ea2bfc16d8a76ab132eac1728abcab0f44342108f74ab0b079c914d2292a0948061389200ab0714842918fbaa90b03e4a425581a45248faabfcdcb06fe3aea6e8cdd106f2376a872c37f06f643929eec1eb27b948a6914956aa6df01649b7520da41a4f12abec4250832399aab8c035236947c606b842123e14136ab8842b08424132ab8d039084640baab4c035040601648da55638b4a1742a92c2db2a49542e35a950aa3130aac50950bd89de13dc85e43e187c24622026c7fd004a0132aa5d0bf2236107c8805181805610ac8c055118b7a552a918d57d15360b7c5b4409daae2027281ec6b72462490222cc459231d0276128825d07d20274ab4869f0d3240f40fb94f7096a558ca8880cd09864cacaaf814caafb0b9416c8a8eaac71a7c34c82f50cf2130c8d9814b050e4f62a92c1551a35547e89e814c813b031c04e4b3b855a2cea9bfc2f505a52dee0ab815516f52a2e156937e93cf279c545550f8a9e55aa3b2c7650e924aaaa7ec1eb055e54127e4c2311f9102761f6809ca9830b7c5b554538d4e495e9948410a0f70b9416c8a9493cf0abc4f3409d819a027281ec67d051619da4f6c34d1c8d04b62898592813b55a481e825904a2097404e81ff07d20d342c1869f0d3227b4a9284c3096a558cabe812d1c8e543a81ec69f0d3253f24f6d56904b2094412e809d03fe0fa41a6858301661a7c34c95250d46130c25a86732ac655f40968e4720f6495ca8f903d210a0abc16c89ed144541ee723908b211238e483d906720e613bca295257a98227b61729257155502760ff83e9069a160c34f8699013a19e433b82d705ea130c25a95632afa04b472389ed2a1f2e645d192578a9e4c9a4f6c34d0ac6391c4f68bd517e62f9455a950f148127b64f686b7247e1db43b9875f0ff6495cab5854f179e28eca3f950b17a504b63518509025a54e2abec6a7290d53065f98be5156a530452049ed83d6079c4f6487f90ce21faabdcf5f083e3d22a82c6b7063d284615582af1421219e43382af2a0955e63d087f6aaef07ac09e40e181c20432777c37b1ddd55d63df8718aae7078c96655718d321a8cab7c5d90c2555b6914923eaad71adc2c8525795662a3c92b8a72aad30974a73556786660cc41c752598c46055492c55658c42055c2508474a4b3496432a4a8b95160aa44fb48cf944a0aa4599487f919e21fa5b3ca6f05522d9aab1c699099e558625a932aaabf07540ed806d22794cae29883d7074d3bce0dd82be904b3bcc995882507860efc856555d806a08422cac4a70b29556e2a59354aab3073c2675557896e492aaaac4c31c8d554e2618deaaaa312a424f84a51865553e22a8148a3bb477488d554d83d6078c4b7554b81da1052a8ec4b50ced524e08591de933309c4a8e82d0932300d4a4949539332254c15782ad132126664d9896705522662aa4c6b50d6626c29cfc379273d279e4f582ab13cd551e50d82ab1415219ea8282ab10cd233e47d82a9119d3bd61d883bf1de95516071810caa873b4c83d83b520cd550616e8a8e96cb0ed47a640a3814600ea50bca17055628d24ffcb6513fd40f68219051206240f471384f728a70ecca29553f97462fcc1578a40aa7b152c5d9553ba112419c1bf8e38aa7314241b6553783fe133aa9ac013227e00eaa99c6b50d6e2fca8e0d1c10a120e3a5c8c15702aa2e42a98c4f7289953de27294f6aa5f431c88f837921c154b686e837b218554ae02e805b03c154a601b83709def178c1a98ef70865549e03381e0aa0344f4a80801eaa4b0a2c33e552384fa0b52a90c10b23c5547e13893d92a3b0754152551b86fe375aa8cc08d2a2f00640865509855a5422a87c6b5055e543aa8ac6b5055e542aa7fd4ff0e11544e0098370aa2314cc11254c1855e1ad407c950f29822d5a370c6e11015543e17280f9094a5212a86c7c30ee9542e17280f909365212848d08b09864242a84c6ad03c603e4a83c5c726fd49be0f1926ea8930bcc13c9448aa0b21ac15688baaa071ebc3ba5501820e051aa7fc1570dbd53f625c82ff0cf9160e27184e70b0553ee26084770c4e53b2a42c1e3290a) (ReplayFast.packedGroup 6 0x74c0ec82890cf234ec1378c951072068467c82b91a420a5453f426f806610ac65f8289046634ea019c4f706520c3c189803319f24dcc6bc8521076620e464a80291046014c3bd87850f02456c38387f3073e45941378cbf0f6614843aa8203187a0c0c1048d0918f636242d280d7080e558c23783590fc2173c08085e3294a191428193708413053c10185a701aa1f843668209281d09be3aa8203050634242d38d9c806700ccb1f83c107660ef464a8d791b32018440240338a4613dc61e8755060632fc1378823006658f4684426f997e148c27b8339065230f43aa8303192a1c1468485a701aa00cc8ac83b3077a32146bc8d8904de1bfc3e78171245909be101814f0f661f8497c826f199a4d8428385050576494cb0c926a806703542d3802b0652080c3bd87850f02053c3f0870700661fcca07826f0a061f3c08085cf0ba2055415d81e328d132162d3852309ee0ca43aa820307660ef46bc8d9900c211e41d483d51ad6141c3f086ff190a1f3ab1fd63d1a12169c27b963f06920094631563f8a4613dc194875504061dec6cec7e10a023672b1ec33904621c12b1dc5b704f54ec635793b0ac73020c68d536d8b4a035c9b6563794de12a44fb5635888a0dd2b19c9ff14d502ee05d81b70181570635987710ee6204c3fd95c10c1158c618481150e4958be0ea82d0a43307b404c92192831549ea93824f140a09644af962d13e601ec0f291a924fe4a7451086fb05e21ffc41b8a62a9cb18cca72555b8d5e556a3a0c0830aa608f211bc2370e821632b16c2f9235158ae1188fc4aa4f096c52f549b815e521e2da9486a743088c9cbc0632a4d4dd62ec8616a69b17c430c527f83ca49fa96bc47b081d21be437801ea3df0fd499c50db83d64b5a6b0c5fb08c9356e1988ae704d1354e06d92f89a9f3c3c3008f129a6714b41d64d15a9360782682c5c720b12e2617382d9171133c627b84f309f2448a659d031209210847954c898a9e154c61b4c598a9e154c61d4c47a1b6426a573c4e90ab127f613982a093f705740d348b788be052a134c4c31049083e8f7820e84cf1d544fe8d051ab6316468a8501005e0a5410887310ea6099c134826b01aa169c659828f1ac1099e45b883919e21d546ad850113fa341468a829518b200bc10887310ea6099c15c8d330516503c6b048b78eaa356c28089fd1a0a345414a8c59005e084439989fb040632249d09397116e099c36d832d1a9e08549ba8cf084cf1d546ad850113fa341468a829518b200bc10891470fd21cc43f989fb04ce0354659828f1ac2180427885cb2446145245bcc89272e4e843aa8d5b0a0227f46828d15052a316401782110e66080c187869b06221a9445b86db01aa32cc1478d610c26180459949fd988e34524fdc75506220c4c1868d1513fa311c682829515ce0b64699828918b234540ee81d306220c4c6598147027227ea623c755061e0c446238705050a0a0c6a993971ac232cc19780d70846009c62c8ae5840600bc09c934c93fb34543aa81dd061e074c1888313061a2b945778295055234144fe8283028d44067b490bf08424402944c56f251150462ec941084db140414a85190fd2451c0a78211001a09b2b14c20500a21b32ab8c2032ae15736358854d2b9a041286dd0db083e4342b13c34f2061102606b84230b4a1022b12c6510d1a1632b11c16303ea12dc0d55621893220cab0fc04502794b7e24d92deac3b025c983561b88ea58663e487bca9ff53fc09f416b896a3f3a0b3c16b02cd583eb078650ac2f0a1416852eba5d6194ab0ac8132881584e0b6863905a158460fc8324ac1f20b43bb831cac1b09644b952e1894e4b842ca5601866a58020b3c167003d45261569148889b0d94226527182da49c2b05c2fb06495826318863509d947f627c91fcac0f097404755f9898212f4afc5605884a366ab01c7d70959580629684ecabff00a4af587970689165e2cb86a88743130425e80590a4e0e82af1d5ed2bc657c2afec015021957ee030808aabf31e2c3c3879b0ef60e6c0018344abd7130425e95eaabef1094af8c4bd2be147f620f834723fa57d625e84bf0b4a100aaf9c01523a957be25e84bf083e1694af7880cabe3191c25555efa3fa100aaf6c4c1097a14841cc4cd3898212fc66955eb80a60e6aaf4c02b08420d0c8fe95e4abcf05ec25655e5897a12fc06b8404abc7456c3e955e180620d7297cc5ab04d917ce23e8415082217cc97c55df8a420e7aa40c02100914e4e280802f0ef64e4c8a39304a4bf027c92f40d181a6034406a9480a7870c442f886a8a60301ac9e14fcd8bde184a700cfcd1fa60df47004eed9dc23bb41bc8f02a5d30b14980471588ee1c549a9529782aa4ba494b45b58b7216d43545135877e4ff22d7d135058116b62d785ad0d5157760f282eb00f6061aaedc6210932193aaecc1ed2baf0b9c18e52ef83ca4bbaaeac10901550af698982bcaba707b416c831ca407027c9014d219a420782ae8c5ed0bd613b2ae7c31f03861dc43869302a63707b415492d7263557363468650ab971b14acd534383da4d0a829d04920a6107c81855c98bc618229a1d343017d571e2f89250ab8b045c2f186b5063e1dc438687bf1026507c99c84230c09529608b94a4a60707a498147118e225412ae1c6b90ced57063478592ab7f110c01c8372ab7b)) (q (ReplayFast.packedGroup 6 0x59d20e3c2e1038d0d5e1fd88892cba23dc477854711e6162c1f388f107260fac1ab458b8a8e23bc31e88f915ce152c26188f307f622241988335066e44040d093268a8f23bc1fd88890c7a162c47c8ae70a96151a2c5d66507ce23c22a3d67500de0fec444965d11ee127443588a5066a43dc1c988f107ce0fa41f288f9109a23a4357935d2cbe59522a0c1252ce50fee31e83fb07fb167c57343fb91de21ac4528335066e0fec17188d324e20ff447883e711f24c241f4884c87fb23dc47784a910d622941c994c922ed0fee47783fb11f223bc0b8801b06620cd41f783eb109a0224474807d04d223cc19d8ee087f721ac4529309109a0fec1f488f087f721ac4529309109a152c2b586af09520cc419a83370982027c92e88f724e2234caad882b104220a43d7935b0ff649dc45d858b11f60fb4474922b06f223d422990be879f0f3c972435791de0cc419a88e906760d5626190a6810312d4b334077907e0c9c1988333066a0cdcb3a84b511e623dc19d8393212e42b48528edd06ae0d542a0854707f60ff40408077236921ae128886aaceb0cc419a882511dd59ce199833708aa1122b38c335066e2354938890aacdf365c46152cd89d2157425a8331066a01ec96689431256247c1c982691de14b3603d84b503ca125400e8017003659b42a78919123a245c0ab8099017a1bd438b92cd22be21bab36c4c31e094d562a69354acd721246cb8858a1bb073419250d588ba505a84fc33106660cdc86e909f08324352435c24f10d559a64428d97112d599e19a8337279d4afe44a8de99bd2222a3efd249257e1f7ab32c331066a59741f588f711d20e4c24e92c32151598e0928448acc32134477801b06620cd425c84b507d6222404488f711e623a403e839306763b72237c07d08dd22ee19983370bca178c45d8d9711e9597e198833321be0dec862486b84a621aab2dd083211e1064835486baca621ac1f852c3867623ca435c8ef2ca623c447c8569109a596c435965f0ffe4b0ab2fc0990df61ebc05e924900fa0e4cb2f888890d70cc419981e910d6117c1c7565f91ee597625b9070acb71acc47d965988ba559aadcc1fb2b71595e2f7845329b959563ff86fb0175594e2c08333066a02bc1f1565183aa073c0d5564f86620cdc87e564da20a10847b6564ba0aa0dfc71456498d82184a87ed0fd2176107c88a4de990c60cc46f488449cc34e3400e833106660fbc775884507d6222c730889726a2218c0868de9808a37a4b238e49084237aab23c41d08323792730c3eb11160fbc00d833106660cd41f388910112224c19d83531db642741dc90969bd30cc419b8de91cc2109c7225645855e5712775c3ef0036022c775564386660cd419b89051216125c1c990e907ea242422a84531b2e21fc822507182c64bda775c3eb0d8e4cfc1f381f506620cd489992d123923bac83896418b3e09a2b1fc33b2c5558f62518497128d58ae198833321af430c724907586fa4272838c91d124623fc46b849905c20cc4199906920ea0dec71d4eeb86620ccc19a83370b3e209495c891d122e23fc227891b07ea0d4c8388eeb0466435a9c6d6112c56167c9c6562b86620cd44128918a71b13a41988335271a2462b08c0cd2b43006c045467f815e19fa498c8c71b2e24c2ab1c253044d534e2dc840ea8d307bca6942bd8c460af2a28c6a9090633329ccc6690cbe1aa29c6c55d10494dc66db83c119394d8616e93549b070f041da8d828a5314a429586a8a5f31a542df52c18d461a6430c526ba8a2445a927c6bf273149067b4842b2235486e77c841f1e0d471611382230a6e0b428d1c50b0bde0dd2800c28f0c2d112e2f7844a9b4f00ac1a240a1814a02841d54da189f213cc82e4d9d80523666279850127a93626147828b1e7128bea938a2e8b1b468c2c6426d8b4e09b26bcd21b01fd35ae1bf91c527f934ee82f962b1d951006018832f0f0e1b3420093689a130f041a78d09200134861ea942a9a130f041a783c30986400a67cc0cf085a105a3c6d3bb0f1a4ef223fc53508fe0eb266dc06b0a72089a666c5b5082932fe03283d90751325623f959c990b16c423c841498f7118c0a54c3d83ce30f4a824c6383f6048c0a64c3d8eea1bec0f68b33813201ec05e4b2f83da0b9403d924e95cb48e405d4a7f8bc65682402c115271a50ba2e7c1e500fa4a8a282c2db2481140e154922888df05541718186880f1b14b08435985524b02181c0610c350aee1bb834c806700cc1a7826680671d540ee81df03a6076419480331b424a5467c82bb005201441ac8cbf080e342406a83030516369c690842b15ca318a181c2bb0066368494a830319f1101e15d80331b424a5467c827d06050d6615d80331b424a5467c8289060708b469d42bb8066368494a8cf906721d540ee830f03be1a6c0e981d906221a943828d09057634ec15c8303051e348430a829519b62cca181c0331b424a5467c83390e0a342415d8d3b05721d540ee830f03be074c0ec8311197e34840a48295141604e463142bb86721c1468480331b424a5467c875503ba077c0e981d905160a246d38cbf1a4210ac597426f884a352a019c26f19f200cc6d3822f051634ea137c26f1a7620e41198c9484df00cc1458da6806700cc20f8d8918f634242158cbf084a36642e0853d0eaa077435081df0d36) (ReplayFast.packedGroup 6 0x1c7c16f93528e2b214c99388aa8c0f006c0b883ef01120fac1f3849f06620cdc03b82db0c0e21fc38a8853120a249c03e833b07ea3b7a38ac49f08ee1f4438f92a08c0f127c0ad89250e2a215a23ac92d08ea125424b938c88eb24b431384bd060e0d54303847510d601dc44b955b1106532c44983e707ca226c44586b30a2615ac8b0489789720bf473086fd803613a419883350aba59aa303c8950c0b12e49c6447586aa1ad418a892d02b6189c1998337112e12e496586fd0fa2206c3028477106611d40878fdb1fba365c2a088671bd21dc43868f5707ce181cb1f8423283e21b27abc3550d6a0c5419883332c8621d4b17833b03d6050483a944e9bd33f6c1aa86b51fc51bf61aa86b5062a0ccc19b87770dfa37a47ab84651b2e219c7f1c31f2c7e07ac4364f5786aa13ac27484e51ead181696584b906aa1ad418a892d0d7a0ccc19b87d1103611dc4198fdb1fba365c2a0844f10ce177434e86050b820bfc33d4fdd929a24227edc3e508a2249a7abc3e507d611447ab83f52b2a53f443c4fd583d654127abc335066e11d487487cb07261efc493933910e937a618a8331066a0cdc2a091ed129a590c484965307d20fd4453884f21d242cc1da9432929b0d541988337067639bc85983f5124e0f9caca85132185225e4968331066e25342a0889707ea23e4261845f21660cec445494d803a0434b3f894d0726224c1f483e51bd125361988335066e42a487484211ead252635a82af290921fe03b82db03ce0d5435a815b06660cdc6cb854110fe0c6c3ba871d0ed6061423b80f910e9243e1aa8333066e243a49dc6b306660cdc47a87e7126f178c2f2966f123524c62b494fa925b24b44a186bd056e006c274891d126e08a42a7893b042a22c4435893111f124ee1988335066e3f547ed8fdd1fc24f342618fe29263130c4998355126225248f3845107da21ec49d885b03d259124a4c94312660d54198833512160cec2898945a1560edc8614931928624cc1aa83311262242c19d8513219124de49688ba92630f948f383ed125221ec42d856903d20abc914492d9266006c198833507de0fac42d808b1216247403f833b2c823b82490c3f5296d243e2f185e5126122ce2b4856f1165227619983370bc61794a64485f9dc63bec20f8f0c8b77455c9864355924216ec1f785bb07ce24b449b8331066a0fac487833b10be59744a2839306aa39ba42fc9370b760fac487833b10be006c198889d011201f4a5584c31dc124fe20f92de8b7724dc275909f07ca24b449088f90986114449f85bb128a599c2ed89488b770cd419b85ba929324844a4893706620cdc4a68ae70946152c88390c5083e448284fc93709d6243cb4085db129a59f44a2965d113a129cb3f8331066e46bcb15837f06f6427ab40c0812cfa2512b3fc4c311f139be1988335092e0e4c19d90a89caf392472b83791cdd59f648789371242125cb3dc8f9098658faacbc8c1008a2122303c6050c0e1794acb567986fa10ca052c333066a0292b3bc3070616228ab3ac099012e224cb298882ace7594c43a566b8c362092b34c8d5008a212a422c1e303d22112aaec333066e178caae55979182144c46652478f5e1dac1c99597248d599625f84bd127545de43a8117124d43de182830b22ed11a619983371cae11a47294d5b86620cd46ad90f6acc309a4780565f89d20cc419a855f2cab538c13488f8a4170b8c905562f86660cdc4628d97124d568619983372cd5559e171815501e206121fdc333066e045c08a83faaabb17941fd555b86660cdc2f185e52cd1532649d8d97119552d636184ce814b02941f1546386a649daa25c6b70b2523ce04c809711e550461f38558a75b152c8804cd599aa56ba9aec01d002e006c43753418ad624aa993c1e5012e01f49835309812e4bc2961d3132681346e03d8d1aa437486c770480b89f2169c6a9875710164eb292ec5f1054541ce8398379211146d648d8353122d102e25f84bd081523de198833511ee430287bcae71e034c9c87b90a707763b82778cf011de2429c1dc8ee0a1ef0ecc87b4ef187620efc778517790d6229a87bc3c11de123e619883331c8e23e2852c27105460a8434e962e9fa33a641198f9491f323e42cf88ba91f3006cab38331066a23e44868fd10a9e186c9934fd1aace23fa7aed39327f923e6ab38f5d04ba213c47f801b066a01fc04588f91e093d7619890310662559c00d84e91eba21ac03b88a7044e3f4410a88d5212f0bb48d44f5daace0cc47ae886d0296042c14490969ebb0aa415788c11eba243a84bd4b511153d7627483310be250449eb89150ab624342a690be91fb17c49eb48fb89ee518a47cc3b31de123de78383b521e523d62b5856911e722a4b29891691e30cc419a8337214e107c87348efa896012a474c469199d234e283955c917713a42ae48a586620cdc444cf5d21823dac2109102909b042c0a5483f85160a3c0d747a98c26162e34e86788a8f01fc05d43fb91a2365c4a043c5a2d624ba1abc25b00ef0fec2c5883f06ae23f404088f707f623bc43588a507de0fa447c88f107264abc3d487a10a8e222424f80770a7a4b0c1e24547907e0d5c47e808111ee23bc43588a51b1e234c2a394ca907f03341fd458b87da23a22a3c49711e50fee435826107f60d5c47e83e72cc223c21fdd5a10b3e)))) (q (q (q (ReplayFast.packedGroup 6 0xcd4938893305e211d403b45e184ae24e435e83970636236c31784e90bc2157433e45e184ae24e435e83970636236c31784e90bc2157433c45e184ae24e419883350cde59521cbc355072e1ad412b8939066e0cd418d88db24e224cc00d84e908ea2254ab192ba88eb055c24f82e52c710e5e12b89390636236c12fc07705e246a212bc337066a0c6c46d92711266243c1aa801b066218f4356855308ea4e341cb83e7124a0e4c12b807704be0ff4878808b04d1095e19b83350636236c9388933121e0d54356855308ea4e341cb83e7124a095c42b847781324ada12bc30507ce249419b833524e224cc24e8621097a095c456856f0fc6208417392fe872f225424e863d15ce356c0d2839705ce42421cbc9350c4212f443588ad06160e5a23ac63d12590d6e1f7808886370c6c3b485530ed20c6c1ad8715121e0d5435688952cba24cc24e862308ea494c3e3882105c24bfa23ac8952cba24cc25e8623060e0e4c492965307ce22b449a83978ad64af21adc7690636128c1aa85c709d611d42ed965f06b611dcb27435b86aa11d418d8769072e597cb2e82b7003a13ac13d84a30b8e176c00d84e9064e0cc41998335066e0d6c3f3886b0456130c87c9109218e43848098fe51f5216ac06d833d067e141c293956886b7128c2e385e30bbe17842f2889d107a130c1ad47e78946171c356831529a2209c40994410556219c46585410fce23221cbc7690636128c1aa85c70e2a13ac23a85db003a0cc419b8397114a41c48fa90c725ee043419d81d5241e222a452c3970ed20c6c1aa85c709d611d42ed801b2cba130c04688f69083048ca49447791ee0684452439786660cdc6cb82930ed20c6c25183550b8e13ac23a85db066211dc2f185df0bc22274420835b072e218626190c0872f0cd41cb882d898643ca1cbc4e907260eccb17941123b90d6e193833106660cd487c90c721c20e4c1cb833d06764e541ad44778ed20c6c25183550b8e13ac23a85db09d20cc419a847721f2431c1d9855f224111de19983371b2e0c6c1aa85c70ed213ac23a85db066212ec23b8d5b034a06844528f3f098a0b740f9807688ef599425186ad0c460c1c1f38477125220b43f1856f116221ac12b82dd10b60264946482d8b8e1ab4311882129a2194c03b881185ae46a223bc4a30b8e1ab418387e7124e11dca7d856f0f8e22bc41094d110d51f9e251862306620cd419b83f52c4242e487587c707662084327476986aa0c6c27584750bb60ccc19b87e72cba246448e85c70ed2365c48d95ab07ea130c881476992320c6c3f383552cba247446185e50ed2246c2a08499097a1ab4311830726ba0ab4a20880f10221f8c40388f529a20d5c48f47e78e2a22422d7c1b30b5d1f2e459934111551da649096192c410c6e23a892308ea0ccc19b831b1b2e250438a889f06aa24e427585db07f61da44a3883307ea1f2c3df9339110220b449d8d5b0342130c452476988ea1c54b2e889e87f71254838963c86371c5423a889f12725974491963d08ea1c5444f965d128e0d541838939129a23441fd892f12460c6c16b955d0ed2252cb3f8e608ed30c1c359893087f712f4aae965307ce22d44a58ef70d6620bc3f387130f8624844a0854111020f941f483fb055a24549818860863711d438a889f2cba11d44688715113e24e41aa89470636125c491431b928e0c6c35986b5129621ac1f388b51246532c497431b863622d43b48ef78ade15ac49783e712951da60ad84bd129a5574183882f0ed24a2a18dd55d060e594c435892f05563bdc3b6831b03da218412b894b1262248a77bc7c708ee248a4a6c335066e187431393bf128d20b627585db1272593c4a3854108be253448a471588ea20b43118715124520b623a887f105924ee2a0894106620ccc1f383eb125e245419d83530986426a496c1712cbd21fe43f84a9094a24e243fc923094e2462416c47506aa1c5449189190d5a0b8c2e38653104220b43af8777249a21ac99d88a88e2b05c4b2f8475810211d2368c6d1009511d61838355125a12f431384750e2a225c49d887e9bd3178ca7688329277056c31384bd060e0d5419983371232214424d81e511e637a41f5891f12761dac0e58833021e246c22884489bd3246424d8333066e23fc44d854112360fd41a990d10986434a44dc8ff10a224640b8801d002e006c437810d11f203e40229552912f007400b801b06660cdc1f783ed123e23fc35988f51276144c3e187af1dee246c6cb8541118621bc2f293f3293121fe38a83cb08ea24b431383070f991f46359851322911f3635e83551232224425c92cb0e3e0bfc775471f897a007400b801b123e0fc449d91e708a21f0c43791ef12351c5623a892d0c4e12f4183835506660cdc48b965307ce0f94454891f11fe15ac3598513126e4582303c3e9122d11d64968475093e181c38a871f0f9a594c1f288f9003605c4044849f06aa0cc419a82690a7a21fcb3d8857115a1f4449a487f921a229c42787d18d66173a3e6c01b02e2022424f8337124a0fc4429807d11f2130c7ed83f51df51c7e1f683e9120a59ec4924715925a11d424f817106620cd41c984770f9a1e8c04183c70a7a5952303c01b056e007423a817102de24b424f815b097a0c1c00b83e707de181c1868255040202c40f0810f0e2a11dca6587d1108e) (ReplayFast.packedGroup 6 0xfec03b83fd014a0074275827b0036178445395cb008a220c04384728bc30bdc1fd807707fa029400e84eb04f6006c274822b0bc2011446a95cb1116021c10a807b1d420a5474845e1814a1b1400d84e9045610bcacd801b010e0854443847380f6371414a8dc8885f37ec14a8df287fb006c274822b1172565c42488a107fa2214043821500f6371a1fec4e92632234412d855b119a08542a68e0687f70bdcb3b82a91172565c42488a1079a1de41e8c1eb014a1bccb2b88c9097e045c36f815b02aa232cb2e888485ef0fec17b82a907fa0cdc19a9271119610bc1e8831508e60fac130447385ee0aa41fd80a52cae232421785e1066e0cd493888cb06620ccc46088c707ea394c72283791cc50f46b2988c507a2094c46643d1909215a435b84bd03d60c1405296571192045c2f09219017e0d4c37988c10f4e1b7c2a083d10bba11cc3f145e1814a5964acb442f85ee0aa41fd8337066a49c446583fd085e113e12e88cc885f0fa446280a52cae0fb446488c1022e0d4c91587ab0f7e113c21745418d86117430c446b83aa0d521fec2f7055202941fe965308d602641e788c488d70bdc15483fd07f60944424444f87ea231a1fec3cd07f702941e7c27124b90f364508097013e21241f488c486ab17c4153431b85de07ca17bd09700ed095e25e83fc830b009447740a584ae007400b801b07f615044378333066e0fec6cb83cd0d7a095c1aa801b066a02941e7845125961124a6e83eb039e076c3518087099e0f8c46188511122247c9668917055a30f403b40a586660cdc1fd8d97079a095c18d835511ae246441688c30c5e0bdc25e83090bca0454156889103c603e424d8157027e4b94384870b0eb21c5c14d818504c60b5c16881d5089e1a8c0528917013e22a4a85886a879f0ccc19b83fb1b2e0f3412b8355079e12e448c882d118621444228891097a0c2408a82ad11e60ff607c94fe879f095c47f83fb0a820f3c1e682570636007419888d71232214417b8045021a0ff4b2380f91bd50ff600e810d257d0f3e1fd854106660cdc6cb83cd04ae0c6c1aa801d002e006c46b8919105a230c4378309022a0ab417b8891079e126c1fe860711350bde31786bd05ee12e497681f502c219ec14381aa879f20b425e801704ae007400d886f12320ccc19a8337112204340ab81e301f23d541e78f5087f7095c1aa8331066e0fec2358919122e246cb2983e707ca22a448f88ff0d66144ca2290b521fe1094261910487f70fec235c2571232449441643fb879a095c18d801b07f6235c47f83ed07fa22440458d8e87fb095c1f6885100360cdc0b8808907fa130c03d8ef887fb095c48c882d093605c41e6801d002e006c19b91ed10de043407c8f5e87f7095c1fd835312350fee1e583cd0102599412b835506660cd419b90cf21a2359c26190d3123220b424d846b112e1f321e6c257124620b432183fb06aa171c35685e1098213ac2ed825706660cdc24c86212bb60ff438f886710420f3449b87e28c87190c1fd84991059190e321887f09d6176c1fd83550b8e219c1fe85e10e3e0f3435684c106660cdc32988210fc6178c2f288931b2e095c461489384ae246a433cda5098636ca38fc33106660cdc62384c321c1190e32188f905ae1c7c8d480768e3f224c1fd83550b8e13ac2ed83150e3e150443394ea8e3f0c141fd83550b8e1c7a449c2d707f60d542e38333066e365c8d48077060a1c7e38f845f09860fec27585db06360cc41998337221254bc1ad471f8bc20f2c1fd825706aa119426184cb07d60fb438f882c90ff1884416483d8ad204b2416c25706360cd419b88d724e224723b4c3f5086206ec8e945e18bc20fec27585db04ae0c6c1aa833106660cd419b88d71246245c93885c707ce247448f84990a264464261952e8bc3095c48b83e511fd0fee12b891886b724241fa967084af0d6c2f083fb06620cd44168257214e130c854425790fe0fac12b831b06761da417a88d4905b0cd419b88948ed321fc1f383eb04ae0cec48283ef109e026418d9671097a43dc1aa8333066e0fd421089091b2e1504460886d11f207a408a82ad09864b940ab8e608bc30fec1ad887f04ae0c6c1aa84eb066a0cdc2ed83fd0b8e23c44719271128e0f9c49783eb098617821fec335105a43e21adc87f00360ff4040965d06b6224a1fec3fb10fe0f9c12b835509d60cc43b485db107a171c1fe91dd0766218643090c6912713a42af889c907b251c1c9892e8ed30c6c43f83e7107a0cc419987690972227c44983931132020c1f584c31dda59c244fc4b929c5224e43f83e70972224c198833301060fac2618eed1209227619883352cc120f646f839311b11da617a83fb003621fc1f78257113a02243b48331066a3bc41f38e61107a0e4c1fa8853124e01f422894ab120920f600d84e910b620f403e82271daa0b94435489d85ee3baa1fdc87f04ae0c6c24a8497094a0fec730966711be0bdc44c4895a1d2130c873487f86620cd4b0888bb2cc10fee43f84a307f6227a41ec2572576599c44c84a5239607348eb807706aa0cc419a920111960aac3f3d1311d891da61988335066e43a485983b51df51c56199833711ba365c45c46058d3a19ea2f0ce6f12290e5e8618ee5077242aa12bc257127218141aa8397126a1acc12b89390636236c44a85e1066e)) (q (ReplayFast.packedGroup 6 0xdec1bc8e3c803707ac388941e802f23e4052845d003613a4115886b044e01dc1208081014a0cdc00b825f109e229cae58087111601ecb2b8ec11d46241c10a835a802f08ac03b886b11f2090400b80a508c246a442188652b960bb4431927f10d1097e47c824104be0cc404080170b0a130c37e8851008a387c7148419123108ae12080170b0a020418a822b064e07aca8287710ede1c34403833504be0984b298017010207aca8287710e1a1adc0529657078a4c0c1998856878b04cc00b8115022e45dc93395a08667020419883332606507c42c885308420d4c8154335802e1adc04080a506620cdcb2b8909120e045ca0f904d01f217042ec888b122a59742a695db12150c9e11583d111f209040528461002e1adc18a85850102210c0f6950504c2499cb39424184560c9c05280c10bb223e400b858509d21574120432789d2005c2c2855b010202941988333066a0334896892311fe595c1f4854d236a410215fc4f9068d00761be902a802f08ac00e890d002e0fbc42740178456243405280b3078a595c00b4241898647ca00ec01d07f60afa00ec01d2ca602041998331014a40ac1158253121a24ac1a996571279007600d84e9044e02041988333205640d47dc846b064e03c42348081066200747c38333205613fc19b902f066a40b468b8d13045602942ff88c10a36229c3f482410f0e45d412d825d023a01dc4278215078a07b4b38886d08e24b92193c0a501020cc47dc8335205a0164199902b1f0e00d4101903509fe0cdc81785ff064e3c9c06b84e50a361fa436680231c3d13960408331206a0ccc249c469205511ae0408331066640ac81a822b121a11a61be8e1e857f02041988333089e387a00ec8f9057e11a412e801d014a0ccc19b8d9710b211ac42b8493109e097c1fa84c325ee216a00ec333066e365c24980178102007400b801b06620ccc19a83e70116167c896886f11fe46d40228e2089270294239c5f10a8111a6239885d06660cdc6cb893d057e020400e833107da0fa448689351256097c1a9959508d240aa239c2bf10fa23e419983371b2e0204052801d06621174486893504be0114aca8e1f08d359742108419021a53a2227ce2106f238aa1fdc08106660f361bd837f207d0d5e1428612857f571c052425f81020cc41998337207640bc1bd8e24817f17a449040818102097c05f801d002e006c15f835707ce0f14421888110ea026495b886e86af0afc1e6837707e2097c18a8356857f0294b2b808104be0f3405f84eb09d213941f483c510ea21e444082e704ba21f42b4854d283656043ff81b729b1020615f83cd017e029400e80170036020447c846110fa21ec43b83e710ea130c737886e857f0afc04083fb089e1dd438e88f904be07b405f80a508c221ec43b886305ca01ec0ab849b030d113e12f86b7017e0294ad788f908c20b9443143fb814a161405f801d002e006c96584b908c21bf44374357aca6098215fc0bf014a0d5c15f884286af02041e680bf003a005c00d83e9078a21ec43a886f10ee59fc737425f878a0d5c05f887d00ee0964421886b10ca097c434927f2446218c98c888084bf0d5c05f887d00ee029412c884310d6219404b856b0d8a097c18d888125e2218a1e8c3c510d90f3605f80a504560afc43643c5857e029217bc07f01790afe23088f8817f02fc12c807705520afc22780a511f2097423583e9125624d41f6890d0986247c97b8e6f12850afe05f80a504b201dc15483e907da1b0c17b8585057e2354460825129ee229c9e1861d0e890afe05f82510b0a02fc052825900ee0aa41f496570d8653dc15f868b0c3a4f0c46488c5079a045c9c4945a857f02fc12c807707d20bdc15f80bf05ee096403b81eb05520fa42c287cb0d6e0f1404f87450e2a48ac3d887a70e9a1ddc3fa92ab247e08bc2c843c587d216143e588a305b256042a788a8857f23643a288aa817f02fc115d6590149030635c956e817f0bdc052801b09d20cd419b822b10d60aa405f81372b2e094c1aa925d03aa076c1318229049a1a7c249966910d607ac060885d0d6e0b6442d931522f1030643581eb060a594c0228905121a0fec26080990d6e072c3ba95d2817f21ac0f583052ca60ccc19b84730182568415f87152c5e365c05f42bf90d6594c46e892704a624f435b92672ba50306239886b2ca6030442588d904a60d4c90c88e0818311cc43581eb060a594c06088c5109202fe04c83d1017d0306b2980a504a60d5492e81d5039e098c06088f906660cd442983531ca2130c97b846910b5030608b886b03d6594c2f087bb01821be43b982d9063a48fc342945b125503062f0875f10d607acb2980bf01820264037892b057e04f438687710a0a48fcb3a82d705ba06b425c892e857f01bc04c81bd10d607acb2980f1057e59d407c8924857f069c16b82ff057e188c1e245e190d607acb2987090de61db409e80bf018203c404c806f1256141491f93a52ce911ce43581eb060a594c199833711aa230442789051b2e130404c890907f6045c393442f8d3e19ea1fec37f1fb10fee0ad815512165974445422b814a08ac2f8925d050a184c36286c104c108ae00d82f709d208ac275801d06620ccc13d83fb00ee0ff4239884b109e211c10a842f0bc20a547bd837b1ef9178619883331f660dec7d8447385ee) (ReplayFast.packedGroup 6 0x2d7a752cea5084e10a481c4ea5a06610ac82c4ea1884a3cb2748c42b085242ea6f3c87906e137966f28f4b1bda0dec7a94de59bca0dfc1bc8de69bcb37941be8f408beb17e42fa84ec9cdf0c4c10e82c310a6078200bc01702ce1242731d3b5011604c4a954e618a6a1aa272cd241217d394e27385fc9ca300640984e0785860782335c6610cd61aa2702c37f1d49380e7738ddd06fe3c3a49dced712763b32700c2eb147124360e881db121a051a4ccc9991c7137ee6e58ebb06f63af2222c03908892dc655282df16e137ce81090890c0242326f5c60120dd36ce1338c5506fe350a6d2d2110205365e13381e09b1f2144a154d89a1c6428472683791cb10ff67008d8907fa380a6c4c37906f638122afc55f0c5213b26bcc6c10baa359e43a86129ab7020c03f89709a2701ec54d493d828605140f0407780ee24f48304c479e06546c7704b5daafe3b1a136c60109e209b25acc50d10b12d0e2fe939895cf0b4c31b88d094ff264c34e80c0859b017c1668222942f01a49e24a01827238fa4ffcb43055a28e2231cc7b08c640024fec425212927ee09c8f6893cf04e46c4499982723ce20c9c05d0325264e2ec86b90cf1253682f905708523cc24a5c21f11a1251e34e86950c2524de4a389371535251e17382e51571250e4a182e705ca2b5a4a1cbc305d62a824a0cab505ca2e8a49ed07706fe38ca49dc37f1b9924e633285ac926f0bac5d34935887e0dba499c4f327a924c60178501274524be57d8a01055e2c22064d52b0115030e06480c303c124b642c86769257264c4df82ab1351105e00a84169253005c245492793fe285cb19492597720aa45ae49238d421242490c2af14790ebe2448535075d121e2438842923f005c248416982d2007a48ecfef01aa3cb248dc16902cb059400f4445888a4b5248cc0690759245e15482af16b124560e8927c921f0c4409181e0921b041c055415984e20bb40ac490ba5fe49148e949098d7a12d42674907894e237a482c5c7094e0c9a47fc1fb024a553a47cc0ab049923d6018837d11e923de278914291eb04e4011804a91e7119c20b48f1a3f204bc20948ef89f24872474c42b0f9e46c415f48e3876223a230ac5ef08b61852470c8e111c63d8c2128f4491c7106420d8f4e91c355ec7b8480190022f542a98bf488af17bc22b861891bf1ab4a6748dd82aa188c97548db81f22a2a46cc8a506e1235e3618fcc91ab141c3f048d389f24852397c5a7052a50d439793aa91a3539427648cd89e6502a465d393103d136e8ad87b309b523168ac877b029e03542d3943509f245644628781055a4dea464c02b1af116762ce8ab8918f13cc0158348918b45640159152918702642b492728e471c8c94548c189ce15723b4c5810626526a2ced541153513ae415876b104e1efc3b442a58bd252da0acc15913320a9434a84ea8b2f16742cb48bb8516585a2eac5d509d922e601583b1068516ee2dd9368916b04e49b6427b84f60a049ed4687842a025c3a58775048a1a1cae948b3848a1a3494548b186360982457c54b245111be0f284a908dd22b61c8811523811d9610a8765267522ae2e380f91be122a61c89598914f1ffc41b48a58072509a0c5c4a10315228e03e9182914305b431c934908260b4244fc07b24c522760ae81a88c8753c413888570c85226e04c81ed00fe4a341c980bd0d0e4acc379489983de47a40d348978ad2153cac04895a046407c20c901a815b02b400f489383860502448c6b10aa60b9ca4f488b80be4c44a0093c8910f00ec00f48858e9a206a441c49d0ad2491a440c6af0a964bfa43fc6a30d32184a43ec54f298655e42c8487b83d201148cd812c90f31424add43d187a202fa00bc0172c11059e00b816690ef005c4fd415d802e057243ac0172ba121be00b95d490db005ca8f486b802e557a434c0172a69219e00b927890cb005ca804579802e15e2431c0172385217600b91fa90b7005c8c94859802e462a42bc017227d214e00b913c90a3005c8a0401f802e007a276c01709d9213e289934e90974a3c1934849896e505a423c1eb2b252116014834290870764354470b85d61c2a416c6af258920860f6831e87df1ac41f7433385c20cca3efc56b28951f363598a7e8f970ed4aff47598a1658d22dcc5b925ad1d4622f8c6284df13e413747458d8a582a093c12713f91c9e17a92008e3f017c97440ab802e02aa2d4c4bd0b511c5618494668e230b8c92c470b810652f237ec31513cd16560f185948d0b0abca3b46598b624f4a32bc5eb268d190e34e82a48aab13dc2aa460782b64b9a2f0c07f0a9e467a2d7c6bd254915b631186b126c216bc949451b85460a8434b84eb839e0c92274c1f923ad139635895d888e302649a1446b83da5412234c1db04990fee0f6959e87df0b74ad743d1ac3220ca1e2c3930fbd0e5606a8c7686b709742ae43378c5a19ea19ac6af0a9a1942199c6af26a90cc62bd824c864f1964341865682b31a7434b82ed21ba0b4209dc3530f4e1eec1e9868f28b504de2d3837b0a0e13e40128329005e080c14a88d30e661cc48a787510dd21e0c3a984df06be4de40248345281e09ac2b68395013204ec09b815923810b3616882cd0a6e500a12fc60d0c1e1aa2120c4270842412a115c5ed0a190296283957081031adc9f2407780ee38c41be906a80ef))) (q (q (ReplayFast.packedGroup 6 0x3c0e781823321114b562c092cc9fc317bc1b94fc9854611141504f7f9c4e413c818837f29c23e2c8278ec31b3a40c2753cea71efe3f84116908a9eff08cc7e44ea79d4e3c141178ed29d333dfc7d282311d314b36057824c8bf304bc0ed91990bf20a9a055c21f01554b1617382d9144d21e635488790bf94afe2fa82a2a56700940158de0a5633cc4952cf1f046239f2873c54d14dd429e85390e71d914a86086951701be03740618088a53f29042a68a44a52f51c45d842c7858e05ba046c05f01194a3e1198e86a5170334a1f45d3a32a06b22e6c5d309aa1732380c70101fd49f6999918d283149e63b992738ff60b3a85dd0bb0f0a00349c85267a832496604c929e85a31a349f642cf8a9a163a0b2c2cf05a208740b25253897605b454651f58e921c3a653c8130f99324665391f519222f0a7accf5906e5419620e9064994f329c8fa52478d6a4c2c95551ab90c60932055c0ab066141ee0b391609eb346ac43c4f57810608ea474c1d511d103a63518fb281cb03940744b71a0f62dc2352d1cb0ac11a6e352869b0c3123867ab88e108523d6290cc6c326993a0e352869b0c251f9e89887e724320ec475f4b659d062d941dd83c11e85491622583a6a483121ca43521d88960eb290ac6b90c2547bea35921523dd39862c185ac889714c4730440d881a112a308c65d0c2148668988ebaa42b51aca128427223d48463469292a4132a1c55089f315a6140c53b48c588562312308c69d0d2a18428fdc6a323f5440e20c9102a4030ba45b451fb8d3e16fa8faca9315ae0b7455051efa19610a4861471183c603e42538710a39719948e1c5290ab946fe2fa8866a36b2b0c60e82e9176123a60e781a691b7078c46d489f85ca227a45ac4231169224624e889089d7126427548b983a246fa402c6ad1009140e0f58502910307acae2484f805623a22d9c49d110109ee2d9827a8eb3109c45c47578d66213a3a0c2eb0e8100e601c87588b531d5c2d44cd583ca335212bc1e304ad083e101820ea33f078c9704805855a541a26ec3091009100626e84008a0715ac2814d1b85ce5732068c30901a115b616e856c8be70b9468d40eb81d617ca8cec2e3252d454e5d98bb50b8e2eaa058c0b103c142ee015915306853d1e85d90c108523d1a85cc6cd0ef60d1a7acc41d1eb242e28cdc5f5054d464e5fb8a45055e2e9a50cc2af055628628c5ca6305522d8a8bcc3b3208943fe87f81e081d303a40f04e5f9c3e0f04716485d8b6a24a216dc2db1701077642e81dc9ba7397c6e983b31bb9397e1e083b51cbd3d5e8fa8f57241223828bbcb3915fa2eb45cc928917513d4e7a986a8a2c301a41d451578d3e19f2384c117028204ec38443198d6a0c622bac107003d15ce2b985750baa21fa8a1d34908263ec20c8c1910185450643c8f70832b46540ca4b6d96da0b7c550513f9c62406c09c8f34a27b059c246492383b2248a895c1d500da215a68ac15d1a29449616c82e5055e27a2890c2d905ca2a42884c413111143fe0b38918a1f300649e250f7800e0432879c6b52a4943c62d685da8bef17dc28643658bee0d92875c039024a0dd2340c5010d024cba874c2e7246d058649b816120c1439e751822f1d71438e27185da916b008c45a50e19c9a39e420f8e64a1bb1e148ac509b825e11925bac53704492a365ba909b151a0b845544f93806200bc7c950d39bfe08c46e650d1a06e3aec1188fb8814b0cac0524ecf8a6e1aa2702ce051d9d433e1118e51274141c6838830f126a0b2cade825f1f9924d6452893503c142ce4a38fcd2b7938161dd912a9b8f08cc1178ea91c0a371a854d06d1c7e0dfc8494ea9846608bc75450a7a14e08cc1168fc2a14f409c1188fb6a14337441fe82311b11427e8138eb90782406a84ecdd11b1208cc03b42c3858a41c4187887920e20b0c46c509b85b20b9c54c509997122dac1708bb496eb0b9417582df16e941c6112822309c2544a830d061174e0b845b4506f8d7619e2830c2e705b22e02507cb4d1486283c1558a2899d717bc0984b4da7360aa41578b4c99d32dfc5848bf129962f7a508cceb122e28445154917922e33a2826d5230601410609c842b0852392281fc1391ce6109c727503b8512052a815d1950351110622086a883bb14ec27641d383a607740a34fe580ce08a231bc2d50c6618da7f1c54d24b52dbe0ab8b6e9fbb01847edc2a31f671a747d94e079c0e4e826bfcdab076235fa7ecc52d10d5198e3318676858b14dc1624fb38a7617d27d8c6392339398e0cd8e629f5309f448d82d49ca3004c72842c5858a08927bec5b523a93dee78186011e0d3dc645283729ddf030ca95816e83e307c40d446638cc618b4ace88248cdb198c3364edba94e103a6e8cedb1ba20dfc7774f6989c647520cac19510493d8e73590bf06fe445a7afc5f101813b6e76d8ee506fa373a7acc42711c13d5e470842b23e93d56295863309d93d4e95885f709d927fe4ff8bca86cb0d942864f5186fe0df484c90a3083642724cbc99713593d16a03804a932f275c15589968b7718042dd46378c6e13b27a0c4e11ca527ee4fd8e6a9d0f3a1c6eb4f3f9ee63d341bf8dee9df310842158efe9def16d49e94ef19d023a3c20f8e848cdb19b43544917922e3bc25b2cb651eb13a0e7408e8d07663a0a778c2ad16713bae5df8a5f0552) (ReplayFast.packedGroup 6 0x3b9c25188ca892728ec2498b99055243645a2925d06aa09f48994555803a017400b82530c2e0a2c6eb405d802e0074363825d04b601741bb83e70aaa130c266864304d2208496b89b79b1237441e183c121ad20863cf8377104242846e3828b051224cc21e8437136e198c1808195832a06a24dbc30f26924912499c36d06de13846c9464386ee426c508455586ee190c6238555104301fc4a9464386ee28442aad2d71c8d077603d8ac480bb094c12d8017003a09741f383eb2472113ca3f807f1e021e7c6eb828b04fa3a6200bc6c704ba50fc047808b03ea017403081dd002d0b0e1b791a3291d005e12e808b011e07d4363801d0586096c12985990026017402d80610aaa005c188952b0c8609f414195552ca1005ea1f83fd1b12022c030805b0026023c50893790aa601dca2b819f05e60bfc14580171cc6099c62e8d7e802f07d42fb80170d0e0cec4708267290d1a1e5918215171d155612e808f03ea0f9c1bb92d706e228442aa84c3126a099c6bf837f18ce31ba2aaca1104ba023c36392ed25964cfca9d90e3096e06841489511111215548c589fe8aab154c173926b17810b0e037801d0d8e09741f383eb04b6094ca1f8599011e022c0fa805d00c2124c2aa81dd8586130c0ee8613051e0a2c0d5455580c201740fa8a0f06224b5c78c86431f660a0c13e82710d521434b1181ab10b2125426190611be633a2249c9b714762c045cc947f03d24a7415486fb168a1a1c92e827116ed113e232812f141d00762cf801c848f25dc4e984a113b1007600e86c704ba16141238377079a47441f3859908a6130c266836f06da004c01b84e10116359c9858253051e0a2c8389340848f16141238933003a0974a1f808b00c2411c26182c383ba4f5a123c01d04ba1614123825b1d62094c1f383eb179a43644db8a3b17322c04260809903ea07a418282c308a6130c5e88117089e4aac9018213046243446ce905a889f1d1c3a5870d039604fc0a89224858716147bf4247803a09742c2806f07d626dc51d81e907ce2f3404c80bd0df21dcc12d8b99287e139418b8bd905ae4cec1478eb4803b1b1c2c28253048e0ddca3a91d107ce130c266801d16ba4c2c1198f21079a0b0c9aa43cd89260f34227401da8ea09742c2808f287e022c02e805b00c2560c823801d26c2067c1458554803b47441bb8267206a387c49a801c8aab592c95985551c5e0dfc82e424784a6096c2c2882107d60f9c1238933a6160f4e2618f7e848f09742c28eb117322c044db8bd7179a1ad40f6831f012e01e42b787750eda1ebc8c883d3048a091c283821304624344499905a9043094c12d825d0b0a01bc045806107d6208482384c321a5208612e8b99160226dc5eb86b51041155621286470aa92d865b082a917814e6e21c94509fc317b47f04eb5928e41ba1abd25d0be20d5a454c215115109b67878f131d3e09b475a4e63811e022c0098e629a27344c4d45395976a2d6c1548a52a0bf525482f864b20ad4e465d38a4505522d3a9c6c6b12c1d4e268d39276a6f70b9c4fc5117859218ea7d2c6c127ae46f472385ef2b7907762f681dc9baf375c7b18dd71d4e42fc7d28e6b222e336c7808fd0a6f30ff41178d88a6db51d41198b5ca6834d84790933ba68208bc99d4f21a04a406c70e837f1e414d867d09474a6bb112c8bf4fdd87aa2092767c3c11c91190e3218fdc8aab15544064ea19d4a3c9c7508f32907320e476794149cbf397c6e5523993523f6e4df82af12b12a0603d86fd8dfa2a044f582ad154d380e03f8a109b8f24ec6e38e029e330a147ed464380be3c64321936a9d633ac47634493892640d27d0cfa1247208bc70e837f20494d565ae90d1247208c482d837f1c5948e67e0837f1bf920864109239286544ae15182a10bea076c296912aa6a7076c895534d85d60b944ff4eb19b963aec0128eb11d254d1e03281e09d63140475853118b6e16b41484eb19d8e24cc75d4e99a9163a64783826d1d614c2e9859311077e0f0482b53119d920ef47624fa99f520c028bccecd1f8f3f1c118906ca08f411c98883bd22f14cee7e08fb926763de29a0d05b206e3e3c99dd2b31b31411e81b90570762411a869d04f1c4e3e2c81890512086009428083b312653c868128e1d20363e140128d9884af045412b4a01901e180a3f7cf2114023c8409c90d28aab1fbc2aa53279d9a3b5c74a88cb1b994b169628a3905c2286a98aca4724ee280a8e8d04f1c4e0dfc8184517a3a2145a988d033076e40b2044d52b01114c2e81b903307863aea879c07d21e542062da840ea0e74234833841f2101202e14a880a910f41cc833406d80da21ac44352ff8cde1582975d2eb23514bde97b808300fe25da97bcabd00f6270a976c6c704ba51ba975d16f282d18ee29b863aa5d3347ca0b4f219e4239fc1188f3ca1d743ac1c746c983f21b2419252e7888a0f8a972c54f2a95077634e85eb03b9459e02f883910a6459a110c22104994b862c0867f015e56da96fc5692381490692081e0a5af04bc1b6942b0a160a9a85ed3c929ce09327e8c4f325ad3c0e9de943d0e6601fca214dd7a17a3a9c9708fd11e06375c96f823f06fe4b5c66d8f00a5c34b847818dd706fe4b7a970d0bd1e063f446eb8e55277a1ccc3c192df0a9e1ff296fcee10466419a6ebcdd7046638e296bd3930ff9)) (q (ReplayFast.packedGroup 6 0x138c491885c9833126c60c4ef1887610e49204eb580a6083a758c4f327fd3a7e2f281151fad3a660fa81a69ab722946ad4e5d87d25172707c3791c1d396e2f19446831f21440c747018e02012a722c6b30b21380634b91ba888316d42204dd7a70a4e2cb0094f307c516760eb81d1034d0ba603293c485b7167416d9201056e0b8c2ce40ad97462fd41748ab4815302a40564dc78af20da2217c699085d181634b86048bef54dc1f8447da41a4f7a1b4c3690bed077620791d521f2529a0ccc5b903ba450423e9256831f06640c781e08883478423d84411a4126564ca90869b3b216433d4d938c5a534a6bfc1791e1135e6ae08fd49ab71174229836e9a4316d48ed4ce99c7641a41bf908e98cf5434a524bd1a21a2f4235dc6bb21f92f4685a841b21952d6625184a5092e2b724fec9fd20d50b6e16d8ba6968f447c861841f22092caeabe8e450836393a35dcb2b084a1aea595d1032181274e6068bab05ba2e0a4cad08d084a419a4b5d0c31e120ed487a494582c61232496c30b2c39246603e80ba8dd315a49d846c99cfe0ed479b46c78a5a246235dc41b21611a8629683d921fd198e29a91868c6f023c0cb80c88b4346b472683c31b9d1546374804a87a70bb420340379cb64394851837d2195005e01b801708c20f4a23bd49d1f950f4e800814a806f005c01b810b07a60bfc25c91e287a7005c01b810b0b42005c23b8377006e074c0f791e9122a45548ef8121023e1b3c2cf83d323c606a4ad386c707ce50ac6c485991efa58ec2a888650516018447086630d41154600b81d3006e07bc8f4891522aa477c08f86c70b323df41f381a900de478c16b85510d9e097431b8253051645dc47086b1132e499458646a1928a1a841db90af1e863e743978ffe8d43431c7cf90030e5e3d22331c3b3077a39741bf90f48c6f2ed460f82ab16b5168600b803708ee0ddc0f791df03a647a448a9155079a0f9ca15455185f21b2223bc037002e042c2a883eb04ba005c01b91df03de47a48f1811f03a624548aa82f9051616842cc83e708ee3df44704477973a2f3c4dd8be908ee2f6a2a8c037002e042c1e9c92d002d0cfe7788ef92b1a3ba201bc59f006d07760eb81df228100de01b80170d4207ec0ee83d30d9d07761f38017250e00dc12d86a10c6e154419f83770d76581c4b581dd0516198a0eec25d04a626540ee496b83f64a1c1bb8dd128560a240a346a189862f4431bc33f06ee00dc35d80170b3218dc95c867d07a61a840a591e9122a216428681fb07ce24d231bc037002e18dc928869d20de0a3c496c4c3029518de2a8825b067e00dc35d9607002e0974261814b188e54ec14786790c5e24b403f8c5c8aa300dc19f8377002e0f348e884c307a6274a19fc59f002e15448fc827d067d154601b833f07d6096c31b86bb2c0e005c44c828b0512052c26188250cc647cca09917307aa2d6219fc59f067d145e5ef82ab168d0cfe01b8017067e47e4928869d050a41ba19fd60704ba0fac2e9825b0c6e00dc00b81330b0a226459592311db24c9c76b8dcd1d2a3b342a8802f0a020cfc28b492da10a24b415582e512d5317689094c1153908961128cdb0446139c00c94cc97a340ec00b4b2b8c5e41bc14791e9117518deb038017026609742c2863707d6174a31bcec71d76372c74984f3004a00bc280851687a70a3c4cd40378b3e00da113ca8305562ada01bc037002e4a1c1f3837707a6581c12e825b044e18dc03f8083130225bc4bf85530556362496b896a8c6f0ddc6238dd1126609a2113c017006e4a1c1f3825b03f60f4c12e822704a607741bb8637132b45dc155899500f62a12113c0172c0e00dc94383e703f60ddc6e8836d28560dbc27081470026094c14482271b8d18de8fc82830d9d00de00b960707a60fac12e85d30d8e07ec943825b126e00dc1298c5d04d2336c633828916562f448f481470d3a1a7c25d86371a421432633cecd0986449a62ec14b0512375a01bc899006e09f48fc41dd83ba272a5e8c3010c722cae14491e920990f4eb03801704ba161412983d326162cac94383eb03f6174c1f383cd28ea0db4a15836f09c2051c0098289044e3e821e9d6070b0a0f4a595cb5d1d61274e94381fb07ce50ac0a3499b85120022496c99b05be25ba486c28b11c123660fd86ce919700ac0128de28c6f0a2c13e8637125a0c0245ac8a503c22364054801e91332d145cc82ab17ad20862fa92508fdf0c0413f8fb08fbb042c44c469b921a0932321c1430111005e2cf80168ba7356c86c45558bde523a249c49326f627aa249c2e51c010b0e30084f1116901761568b2a806f3b3474a8ed71fa2373200ec3731ee2004c0b74017802e1b1c02e849306ee155422983e706ae0074134879f1266428200ec6c70926017400e80170aaa114c2cc84cd09860f9c129825b06ee097401b8d891ba208ac85082330f3e01dc162825d05160a246bc8e8309ce433ca5382f32102238497b403788a645dc1a882c306da00dc270850b20e2359c060828b051e20fc9ca941d0d620b9caeb87ef0eea1ebc98a455586ee1a6c1f38fa48927017400b801d0d8e097412d825307ce0fac2cc855508a6130c266849304d224cc11585d30fba4f0a2e9c7dd0ba60a2c14495c32722154c321902b1ab5174e33e93910aa6190c2e98d5a8c873c2c74f8ddd1e1e) (q (ReplayFast.packedGroup 6 0xabc658505588ba185a826c0970ad621ea823d2d729f122be2b488ae9af30abc6bc504183d2011435a82af2b9e4d0a3e4c09922d604ec37941bf8bc618841fa93390f7a1efc3e487e5037e474a81fd2290eea1bec3d7945f017940ee961924c8fbf55b43ef4f519ea2444a801d18d25593f6634c91569ea33d44a5690be8e470c1c04b87229ea30efc1de8f04990b4ca46424f41896e4cfa77ac51321091c0601187009cbb023c965856096770c241828b3686e357f41b84b2b96563d4459d4bc9a52e154c5e44e439f363c0c8364ad18092473c98645098d2e4be21bac49d2aa22b42163c2c717960bac553437186e211441ba43e18a120f82644cc8928e52f262a78bc89ba70fb41a648e991d24e84474932098b3316460f854d183536ce47084c31111365e21d93d28b6f16dc88b86a88dcb0cac01886e499ff50ec9974417882e0dd25a1c5010421028622580a08a33515428c41f1845a08cc67f404d819a0134085814b009a47a426181f0932b23049c18b4283ef4b240c1404d83ee013401948b98c5e1af433c41f7819a01340fb814d231e0fb41a788b907d250aa45cc3ed009a09640fb825104ba0fa40a5814d023e463c8d988b905060a241478fd9132a391c30b90031be62f9c5eb92e517e526566cb84c71c8e185c8018df3132a2f9a075d35101d6598a6d7c6bd2a6d25ae6e98e42891300bc70e439792d63bd41cb406980d21224421404d819a013232dc65b0cca21e25e1cbc316c60aac61c499b96a6302c1558baa8f732e745a482ab17cd0b2e5fb8ba705562d3a0e9c7b922a105a621390648147407c814841f20350136026825d279201341f4879f0986132c230845f250e031c0e9834b04d20a3c12e903b04ba0964128899b0512028c1878267213236bc6d988008147050c0fb893d274205a416595bd0145074e0e991e90986132c23083e9009a031c0fb825d04a240fc72e8e610bb60a149ec8f409cbb09740fb83e90f3e118422f9287069a09a472e903aa07f1e7c230845f250e0d34134903b0516397281dcbcf17f2302460295a3181540d681982411e5939760a381d311c2047c6cb41698286001c49e816927411966300880a80db153c785404d809a130c2658461250e031c0fb825d04a21964147806c8cb3097423083e9250e07dc147814723d2074c73086590bb605ac145886b2572491223bc0690755013626184cb08c24a1c0fb825d009a15849c1806d05123672036d38311821b3c0e985fd2385013612e845f04a2096426184cb07d2031c0fb806d02860d3423b80a313360a240fb813304ba02cc850903b126e013223bc45f069a130c23083e9250e097472e92d71266138c412828923b645dc00490a7113211dcac482c7206a46d2036d287028e074c08f942b1b2e0d34470806d20774284400894317b62abc5f28b9d074f15a4930406d828e047c8f4816b0cee18ac1d3806c891312241d65039979e153c5f24d97a7a6160c7be4b79960a2de45f2922317d133c631694a6809b45e46cb8cf1009a38ec2128e40a06b144c59d4fc7a06a01da23bd0a9127608c423b8fc6a06b0ff41168dd09b2f1b64893907b1b2d40ae678902b219613d4864502b89de13c48665003a462476449b5001a0aa192c812449187ae1242240c48122c1381612692d52a711b66702907e8c6b13e436c448b89163b9478783bd1e11122e24590c9077e4472245c3c30782430a072d0551e5e05ec76340678622243c0728066858f0b9c1728ae280cf019c1634229a692471c114863509153ffe28995c09fb315749e48fd89eaf154c7ab4fd782f612ca7a0cb750cf9057e0af912f1e8248727e8c1e91259390e7268e430776373a7e5c08f033a032223ec1dd08f93f16173929281df007c07780869f670fac2b04fa580f62b8a7d0c67501613e7e2da88789f3b50744f54bd1a31228b25a3c41d205d25ee0ed94da8cab12644bd43c9879219543d1882896772f445a346c98d923cd20aed3870ab2183c306852881df0574077492596762492461c6af11852206157888086d315f41b445558d8615527bfc6b12bad08860538220881b0bc49274129825210321d7c069075d16a601585a89ddf032c7774f4983ca495278cce8321652b9e820903e9297252c5734279845a3efa0b2c27902c93c362b285670fc117363f985cc9df74d3437e427584ea17d4153846990c611a259dc2af16753be616c8a929bd70d9c0bf817d1cf934ce7448f0d08463bea5c6cecb205208b47e2492396422e3461c922318691cb623482a686cf3c94811817b1d7109de8949038816302c49c1834f1e3102c68d480b081bf37ac83540dd8cfe0982058c277270623042b0853d0d7a0cdc1f2834f050615749e488590e5a19ec8f084b909861324afe9517021a3dfc06f80dd20a60d9c1888d3301610d9e04789531e92284213bd3830ac24f24a7382910a7a3be49658337069e5444444834f23520e3c1f2892306ce3dfc573827702d13dfe0478f7f1be62db497b91251d853dfe5e08c3513ae309484283fa9df34e0c2b088590d7a3be2491c92304c134ce15081db21790cde35e84b5066d1b1e36393471a653d2603f921a91ef180447b44dd812e1372543ca8715aa0aac5504b2b965646ba7a1c6972ab13c869a982a09e33117c0fd83e521d6053277cc4c30cf5248e8cc824c90bb) (ReplayFast.packedGroup 6 0x360a31acdb71a86005c9b280cd046632722d8c75518de3d7469545718eaa335c687451f81aa03ea27ec5b126c5042621b939c802b0054084889c865f0cbc06b8c7684870ca4018837b2171026e1de8ff4805b13d42d380230c6a23bc8c086450c7e1dec016877c80ab34fc2618d3c805b213c46981e3029e50dc0aa94350b4e0354103842b00560ca404d82c10a461f84016881b09fa1c52016c02d00aa1b3204dc5e50612045406a820700560ca43b187670ec21d6c40981cb0fe25024a4c809b09fa161c28f82430ae1392e1a68e4a89bb4ff43c286eb0ef6451c1bf8501005e4ef49978eb1269613740244d9986fe366269cc42b1a7135fe6bf817d02f63b5a6bfcd7f211d074e06b81d29f43009c011802b1b9d206eb18881b29313dde0f38b349d233d1c7488427222934e627c80d50b4e34e231ac635057d2b4629693c683270df40188ad08187064c0618fca926313cc2d3864b084a24c246ac32b11a93dd612389810936277a7b5c7830a9e4ff2498c5d1242e207a474c02f004a0dfc498854f289916762ce88e8853b0a743a34f5b9fce08b47874f57a836153435791cc9e67055cab9483589da2164294867c89b30d8c26c88349dff3bfc1d983b71e660d3c8614f33869e3cca7a7c0cd00b53cce77f83b307763b9468f906b1e6650fc1178fd29e670ecc1dd80cd1dc93bfe8778eff21560ef426190f49e3b0684026808e9dff0d2c877488b884e222a0ecc1d703b1051680681449c37403470d4e8f89e64e7a742c49b20e1077e05790ae8143077c05040eb88aa03aa31bd00d0c6d39761758f569c0b01348b34d978d7a365a166c34f059937c6351907e844315ec1104deb84ba4f222d4c42b0b512dd69cd8f7c844b2dd41124dc7a5ae4bea6cbc62d2a3934ce18486ad0bca1a4a66fc6b30d5e2fda668c1e303ca079c4ab4cab9a6632ac0f9841d1dfd32ae20d84291d09105e21b841686cf37ac1b38ec502f23cb2545d2ff1f41071e35781c691170ec4463486f961a3024606922317051ff63fe86b70d6230723fecbb10d5e2ed229dcbb118360aac5ab4415a37a4b0429d436599a211e42738cbf082a50b499441f383e63d3c1b28f770ffa0f041d98e8f06063d6a3fecf1d03e63d3c1b28f771be23dd434cc02f004a13dc9fe837f0a021dec6cc944d030a35ac8a3858903d22a2c997451b86f64f4465587fc86cb07cc1b282cd1d1d0d967ba851b03e63d3c6f893fd06ca3c7228dc1f31e9e146c1da855d0a5a3d6a34ac56107e242642e945bf9a3212e42b0451b83e6005a284c2950aa10d969c98f32859b4b6468c888b002e539c98c907a83e70d2c7b541978062337c9b4418d8b62365a030d2d52b66381202dc08f05060a24147900d031a065c08585bf1cba21bc166834f002e09840f9851b0d2a1a64045805b00c254ac728853b2032110c28484ed06ca371c1f85019871e0f8c1f8486f8b7e065c0d0886f0d32133a437c86f287e093272ec34f0b7e005c72e412b82560a822dfc289235216fc68ad00904c116fe2df808a84ef345413b90589a2b3454825841f20653456894841b205d16fe437805f0b7e1a7c12645bf80be21bc126805f0026065c806818d10de07840858283051e1a8c34c85772b360a8c68a843b0b7e423280bc0bd250604fa809c1a11a31403680493a69ff7417c81490230c8e409a369c6d3265d3fd60be8fe5884e3ed6015810323620d22703c4672a21069ea0a8fe5034d1afe0858461029507660ea81d91c0d07f635f81fc891312247c241fd83fa0c920e3c56b0a9a071a672c1e319c93e0e684821d04e21a8c34f94f49e4713b443182209bd339449cb4627860e126c31384bd1bd13ade35b8305055617949ab846a9c3706842afc145254114ae12f852b0abd342600c821d11f117368ac85cd0f0123be21588ee8c8710dc8ea4145828a190a3acc5f124291cd60cf8d188c8701343214551a02e3fd470d87352032154475b8d091f063d743ac4551819a40240478fb505220be41308f231fea50fc70d802302723e0c017823f25aa405c9de83f10e660ddc2a84fb58e6a40641448ffb045e50fc7da5009869e005a39ac7591c36433c75b873505224024afd900d20263e0c7fa8f5d202d404e1d893e92025402686780cd1d6d1cd670d87350eb30d3c80447358e6a3fd409c90cf1d6e434c80990bb0ac20974afd8758a1771cd47fa8139219e3adc869901305fe48b43acd00d0eb20dfc80b47598762109c01190bb0eb1434ea2b8675259d433e85f8fb5045a3fec39a859f069e4024867916d2025433e70d8ff5027205ec1df842701fe1c0c3c093fd202d432e17d8560a17f167c9e450bd9cda43041bf911895cb2b94235458b8d2e162a85ac2ff2a4142ce5248bcf1816270c8208baaa16326ac57e8bb31762413451550af9c0a19fa851c4bf097a303a25cc2ff097142368d58260897312e484681af019a12e484681af259613340d581d92ca2032284cd08d2596133425c82ff035607640d7965107d203223eac7d506911a9e2898d78885f1a8c353842f23963f62846c2ff051e1af425c80090cf618ac9e35087a632098283fc1db25cd2c662b4856b163141ee0668261276a23e243ac8750a8141c60ab922099d74f0c675506f9ffe11aa833d5b908c219cc30b4da58b4e03546d25065822e4c0a82ec1eb0bc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x151a1e2c6a7130e049450281e9003a127c18b87710eea1dbc38686fb100e1b0c1e28b05008a419458d845322d602ec58b8b0d00fa29dc25c8f4107ce0f6459143c587ca0fac58b83c5163d0f6658e85b3163d0f1635389870e0a2c32092c01d08c2049458286a7130e0f1453b808f00f60d3462343c58d7e007217bd2ef0d060f12092c463003b00741f581250d4e0982092cb1f0112281400e812507ca2c5a092c6a7130e07a459086b3013215a42f08b0c81132c7c59086b3003a1a9c4c386cb161a0f948f38b17013215a48d488b7034629dc0f285e0803b2c843538987160a007458b8099011228140928755163d049612d8089140a2c1435389871642410457f4089803a2c840928b2301122bfc3538987162e026435a84b9113e29da044c08908aa2c6c00e8b17160a0bdc59041258112115458d8b05003a2c5c590812505ef568c12d8b1e824b1a9c4c38aff003a2c5c04c92b716190226353801d0112096c1f84089803a2c8457f81fb162e2c143538987161a049458d83530e2a0aac57592d302164b5c0918a770112535a092cb0d0d6a1a9c4c381ed162e0264092831f0eea1bec17b41258556371c57540eb824a07ec1ea83d901d6078200ec01d07ce2c7a24fc2e705ca2c8c25c8a76803b007457f8b210d66059e36586a7130e566c8d48a7705f60bb40f28b2315ea01ec2a6925b09522c3200ec6a7130e2c1459086b3208241bc50282ab03f62bac091928729261b3c53b81070152243c0b3812b10d20dac1318271050e09fc00e8af520760cdc591416782a203c453b83150d4e261c48d81672b162c7466a849f16191a9e12886a69a5f084c11a4b4985ca3be253fc2a916911a9e3538b0d1a5e013450281eb04ba2c7c44b83e9162d1a9e69782e716460b9453b86a71a5e0b5c16c8af514fe18bc6f5931e8d4f0fb40268a051a5e2c8412e8b1f0d4e2c126a3c6a90c5a32726a1c2e72b0134fe35793369a5f09641288afe906b133449a450da572143441a4a819502254a695d1f30181349e130857f8afe0932061c72d04c100ce01980c2906b00cc41a436580660d920c6c0330319348601990f69a2300cc6f4455f8066157a687c0331ab514ae019852a8b3b00cc2ce4c85806632124cac0331329196e019865a8b6f00cc2db415f8066057a686c0331f3d33fe0198e6282bb00cc0ae46c780661b1a67ec0331de102260198088831f00cc0c7419980660662677c0331a41110601984408d4300cc3504b7580662dd266bc03321013346019935c803b00cc00e40c98066032245ac033116933360199310998b00cc7ac4879806621e2657c0331ef9112e019844a993b00cc9224c8180663982352c0330d4919ae019866a98e700cc7a94c6f806643c2635c033228124d60198934832300cc0c8466d806619b262ac0331ee1314e0198eee927b00cc49e4c4d8066379a49cc0331271229601988a48b2f00cc2cb425f8066097a294c0330a51312e0199450988700cc6664c3f80664e625e8c03324ad16d601985b48b5b00cc2d64b61806656f252cc03322a92856019920690b700cc42d40078066001a354c0330d51078601981e0941700cc77b4933937601ec557492585562a0a44ec05f01170134045484f85120c92421cab716fe2fcc4df927f161118fe213863e8b07475401985830b69206e03d8a8e8fe301ec55a47ab83ca4eba3b3c2010e891d8e2b4922b02761eac3fa87bf296216423b0c1e925091d562b4887a8e5f0fa482347159c4e0d3c818837f209d0d660f583588e0b07b42b48099207e11aa369cf41175d1b2610994c68cc72ecc4d59149167119160f281e7145601344d5463581aa3f922d8c03307164c3c1ea85710cc624d421e84cb108515c61ea89328a3315c428c85b11e6915c628c834d1e6914666f186351e7615c479e86451cfe0f0428c46458ae23cf43228f3b1e2e4e4c792464591f60c0c79b463f884a07ca31ac37f1e7516c61c68f388ae3378c2b882cd1cfd15c679d834f1e6a01bc56886c90a333c947ae8f16878b127c1e245098a021b4a189c313276628541558a2e86272d8453040478c0207ca019c033069a011a188c0530a424b8a186d0db283d0ae64928bd114b100ce023838d006507c666894df1f39011e02381f118d5099e27992da83e3011c0f8826718a60a246218755051609f46398c4d08561cba023c1f104ce1d54012802f002e4d940598311008e0dfc18780490dc61bac8a38785265e09f41864047a6ca02cc3aa8d2705720a24662804706261bac6868785050a45646dd4313918a0a2c6dd431183e2005c9b282670e0a0c440668c9c862302cc3aa802f004a0dfc18780490dc61bac8a38785265e0c363aa828b05120c342848d2e861b23bc3008cae857301bc9b883bf22da36aa0f8c1f1252a0ae462a8c4b045a4e0215cc1f1252a0ae46778d11045a403464042b984ce07c494a801726ca02cc02682b906220c34189837f07da283a189cd4319fa08b48068c9c85731d542ff8e83051e0a1418782b91a4d0c3e017802509e614041bf851885731d5418783111a8633f46628d0d02720a5415c8a0a83e318d400b93650166099c3aa81f10e0a0c4c6378571004a00bc1bf8cfe862713cc3aa830f062623a461f8c5526d608bc62541f189e61d540f8823311d231520f8c30f0626351c2d881f126e6) (ReplayFast.packedGroup 6 0x16ec68b40558b6a33bc8f0843908f61aa2001c34d000611042cb8ad111160b346458055196a130c6ac83b92bd61e743cc87b70f1212ac6aa841b2be912ae0058d4d0956334c6ae44ab80163534076cc5b06fa3572005c0e326c610dc271836d08220f6c265885c80071104445859709f2000c42687cb083e109400587151b1a167c4608dad26c60de46b7400b89861102001c2cd0b2e222c220805518f2000c212800a8007000c005c4c31935000e26084bd097e0ec4001877b0f021e1c8ad87b30fae0e6c1cc95f50956002c26b8c930c7a0d8c0768c8c80070ec427c84c1097a0d2400182890736321c3ce864b0fae1c7a220c88b069a0b342cb84411aae13e4b02884d192d11062cb82cd069a222c2208d571ada325c27c87cb06f63192220c34d1aae165c16680551116325c27c884d083e362c660859f0ac2539c334844091172b442cb82cd191e0d346a880551972222c6be84c311632b446bd488b84de1dec3c3888b1aca15fc62f488b90d21094137877b0f6657d46bb863d1af603b69be936280ab0d3456882cd0b2e12f4076888b1aa210ac02a8d7d04de0efc4874055892a45bc02a822d217e33d2445c597059a2b441a6891b09e203b4458888b08521d146ac488b923613c407688b111161e741d090bf19e5222e076891b217e13c445887d70c8635648b78cf3045a34d2321c4bd0772579a076c91b1916323c07687811116326c204c4c3192d03b62cf84bd0f6e102464987d70ea61c0c3f9842b00561dfc6468561118218f438f8c9b22da321c69c8c7d192e03b4321491b993e24d448d8d80921f243c3c049358856357248dcd5d09f22132487c17b2c0522c6215884c90d312f413783bf084a563a426c3b52bd61e5c9f8484187161e8621b85708eff0de415f8755a2e2334a3a2c4c31aad1c7e25e83b109551c56212842b19851b061bc8cd28b2f165c6e086c1059a3292384c6392aad1b063608d870b2e2b446e046c18e121b0463a83b52bd6456c3bd93fd1b791c3e06e808e8e130f942cb8dc1059a329426084bd1f6612e43848bfd01062b32384c5971b822b441668ca51f66361c63a84c1066e12d41448db523da07cc69883b90272291a2cbc5970e120e2c6d447098b2e1c3c6c393ef1ac60c0c65283c107aa1c242608bcc8e1f1c243878d6309ee1f2c1d981c5194a1e6c3bf8da7019a016c0f9470fa7de165a384cdbd06ee31d41bf86c08b2f35d42cb83771b7a0de4360c34d1ac51afe01485948b2f31d426084bf00620d743c5879b0d7e32942cb81c50606361a35fc4c1097e00c41ae87870ef600842ca8597869e358a2cac4f71b7d15fe26084bf00620dec1ae41c5876657b20e0c4bf097a13043488bad175e2ea40e28a2b08aa07ec1f38909176207045da41c589822ea41f28b990d2206e40e281c90afe2ec40e08bb509722a745d580f90b2a0fa44d54595808a1d84941813c8aff13041f38ba8838313045d484bf175a0f945cc84bd175e07040e486bf1356165c2c0857f14561d8443d86f517661c5c36184530bde3d040d88a9d175631742ca46bf89820fa45d445978b0a13045d484bf175a0f945cc84bd175e06e40e281c9135615fc51590b1008a1d8436184530dee3d043868a9d175603e409e457f897e0f7e9438bac853b0a7440e41df8ac21a9490a41678bea165a06ed62d01b9057e8bf84e10d7d03761ef83e7009a07bc42684550996077c2618167021611842bf81a91082057c06e457f83de042c36783df07ce0134426846108aa059c26581df0afe098235fd17f1ca633422bfc0af0cfe4c048bf8cd10afe394a2bbc1ef23d206a21efc84d08be0d34426804d08be005c1f841ab97a2335c1ef83f10aee06aa0efc10b109a130ca3481df02c6132c22a804d276a32bcafd848c83bf1a7c98795568357514ca5d841082cf2134261884d08be11540f781ab03ae0f740b341ab909a117c22a85710996042c25c81ef009a1afc0f081a9126a22940d58c6b023e0f9c1ed871f195e077c24688b119891afe08581d523bd0b4622f8461009a0b422b9cc23255e30c22a3c46b2a0650621ecd0c7078643321e2c1ed2b510b465e78bab1816302483789c282cf22941b74125a4f2139200ec16715fe0f6458f86b7078a049450282a915d61a9c4c381e9003a3d7c59182e709ca15342a3876f2b0217041684547803a0f140928a0502ce2bfc1548aeb093f17c4361861287b3059c57f801d024a28141e282a915d63d7c59186b10d8215cc9e1861d0be259242e086a7130e0b9c272876f100e19442a98b0c82cf127c12d8b23163e1abc0b343c5878a2bfc00e820107b21d1459143d9878a2bfc1ec86a7130e02640928a050a8e2c143b086f50e2e1e8400e8125140a1a9c4c381e901322c1402287091636114ca0b8495161a44dc1c98b1d109229dc237909715e9151e35389870132049450281e907d62c3458f85690d5e17821eccb17161a049450286a7130e00741f28b05008a0f64229854687b31a9c4c383c515fe0f945828125140a01141f38b1f093e2c8c1ec85479636419438786f90a8d127e100874500390f661e28aff282e12543538987024a2814022801d0d5e152c1ec8a7712321bec3ff923b093d0f662a583c515fe505c24a801d10922c7431083d9093f1abc415864f0b82235a1ecc6a7130e049450280450df6)) (q (ReplayFast.packedGroup 6 0x1e742cf87d702ba000c25e863d0ce212c40bf8d3485d30f541748a171069110620e95e487870d3c6ab41958762107c1a783c3032a110426084bd07ca0fac25c8fb31abe058c6158bfd0a9630b2220ccb509820f941f6844115762fe407c88ff148d1106260808300fe25d20cac3c30762065426084bf07da0f945658bfb00fa273a0cac3c3098212f425f819507ca12dc614419587860d3c20f81af098212fc1f583e5097207d42b0819517f5058e25b816303ea06a21e1c41f069e32d41d88003098212f425f84af09b235640bd8aad15662aac1f483e707720f0c6a88d5f07462cfc332862d088113661a78744895f0d3c3a284af069e356420f83b1098212f40fa81a902c62f741ea8bd307723542257c34f1ab2107c1d884c1097a12e40fa81a903ae058c5ee83e717a6375c1e18d5e88830fc425c83d718e62ac2214ccd3018a31b2205c5ab01b6102a20fc28f000510262cf815c8763000c1d8828f18f10ec61d88c9e877712f4213802b09ee0ef4ac843b1992e102464d83b1191a0d2c645842706b90ec664b840919360e2c1d8842707750ec66208c970716102464d83b107770d3464543b186fe13045e78bdb07620f54647435d86f21d549f540cb992a131c3544003869e000a062c4c1097e5782001c35d0b2e0eec06280030196322c6ac842900b632d2065c003018a0eec1ae8597084a1c5402d8c9a8007032c06283bb095e00943db805b077612bc06580250b2e13643ea885d22b61ecc2d895f50f6e000c2cb84c1097a107c2208da31b2a210421b8d8507620e841cc90a31a0214749219414883f000c6d88d9b1b1a107c4208d7c8fab0eec25780cb0ef6207c6d680cb095e00940018597088236e22d8c0030b2e35bc2208d7289b3000c2cb8cc30882332a257c0c507760d740018597097a322c6af8d590c8e13643e984ae89b30d7464585970006357c1dd8d590c8e031425e84d9095f4edc25744d986ba322c06287d91012016c2cb87870006357c1dd8d590b62354432380cb098212f465a84d91a9a0f546108d97184d136626084bf00621362065c0cb18b516c61db95e281970eec2cb80cb084a31a2065c3bb18d2000c2cb80cb005616c2065c0cb018a016c62245b1888231c215fc05b198d031606280cd01970d7462040c587760d74434835d0b2e222c0628425019a326a062c7d5004a165c3db841f019603142208d7d0b6235bc1bd857f22e20afa220c4f908811f5601285972c0a1f52445c35d000603346504869819a322a42ec37b0afe45c447747d5819a1ede2cb84f906ba000c6508c9b08830ef43ea95f08777000c2208d5f07761edc0d28d35019a08bc3e5d43f19e51ede68c83ba8883130c220471f8afe3182220c3bb0b2e3194012871f198211043db91fd11de362c3bd84790f0e465c2bf83d51ad91c7e63280250e3e1ede1bf8d9e8e3f165c8fe8d8b1e3a553226bc02500563112220c0030b2e368c6608d7b005610ac20fc1c50f2e52421ddc40906bb165c20f84f509ae0eec01483c12bde0d243c087d708820d746c685bb8986362a1aec4d70776165c20f84f5078221341ae871f0f6e16ea38fc02909ea0f041a487810fae11043bd8787109a35f438f8d9a8f6f12f423c8c068e3f1e842618d6f0afe31a22ddc4c31af50eee38f83bb1aa2135c20f80030b2e1d146ac8647078608c467993011b2e30321ddc4d70b2e107c1dd84c122ca1e743eb95f106ba0d346ac84bd08f6301c25b83e925ed135e26b841f06ba165c2dd842b198208cc1448d3c89af130c26b4799846634d2255c78909551dfe26084bf1321135e38f84d70b2e107c27a835d1ab200a41e095ef1b1a31a41e0877f00521f2c1a28d7d0ef61e843c3857f1add1dfe1bf8dac8e3f0d741a644d78b2e0d74212841b08521c7c26b834b1aa91c7e21285bb869a355a26bc41f0786165c323835d09ae0d3400184bf1a9a32d421b93e11b2e305226bc3c30c8e12f41a68cb509ae12c43e98787095712ac62d44d782fe0a2469a44ab89824eec6ae441f86ba000c20f834d1abd107e0018da30b2e13e41ae800309ae35cc20f8d950f423614255884c883f000c2cb841f2bea1edc261878104de36c226bc0031b7200a42cb80030efe12ae21284c31b6111061e195f086bb000c2cb84bf06ba12ac1c6838b1a9a40ac6ae844118b512ae0018da31b3e0d742cb84f5097e355c1c38d6d18ca16ec691435d86ee000c014835d0956135c6d18d6d0b6b1d542ca44d786ba0ddc2cb84f9000612fc26b8d7318e216ec69644d780520f042ca877b0f021e1c3eb8cd3098657dc6b744ab86ba00a41bb80031ae236e4636859522e215fa23dc4c117f10d761ae83770b2e13e43e5838b08f6000c2cb84c1097a58146d18d7b08f20f041ea8bfc88f7165c27c87cb0052000c26084bd057e1e046d18d7b0fae0f04af883d51b3611e45fe435d86ee165c01491fd000636542ca877b0f0e0d746b4838b1b150d761bb8cd31b21000e2cb82cd00060d7423d84ab09f212fc6418c970716327c64685bb188112ae00184ab0a5a0fac2ae44ab8b3e165c1ae847b09f2000c1bb87cb0ac218f44348d7d0cea34dc9e4822d19e90d76001838d000622c41c383771ada130425f84ab19a60d740188c6c89571e2c3cd83a1217e33ea23dcd570006165c25f838b1aba353462d84f10883) (ReplayFast.packedGroup 6 0x29d43bc86f90ee6497491f827118b9112654e925d04c609c45488c5d07de56b43b68abb0ebe1b2496a444187a227bc100847b158e09641278973235229d416b82f1012e2a44303821515824694484874b08ba1bec3b08aaa87a31184361844107a20fac1f394d515561a745b089ec8073118402683f10a82483c1a78039071d0f46561804d12e60f4454e81ed2b7212542068ac70a9a12ac173868d2b011036230937487a301344b9846103f6101c12d824f05ae2b0c53a847b158e0bc44848a910c0e2b020fcc25b158a11243a88a8504b62b1422481f908b22afc561845f08f622dc8d4941725d62b1c1468495096a103455e8ac107a22a42256c2ab0ea22a12255c54d1f89121e35787f9104e589223dd1a9049e29d491182ed152111265618aab089227bc026824f12e629d4ad887f52322469484b82151521112612c824f12e6413453a4447849e29d2220c45b03f6463a214c07d0789107e06b90b688172dd46578c43123e10e42434405825e2084232440387b654e21e1c43d10f10eee124822282d305a428c43b9a87e4aea001c0031a650ede00184dc805b000c01641bf800606fa1d8c0031d6d0e860018fd086f3000c3914365800624b21b1c00323410d7600192bc868f000cb1840d1800603421a1c00329dd0ba6001935a857f000c98342bb80061f920e5c0030e41072600181ca838b000c36f41c180061c920dcc0030d250656001882e82fb000c3f140ed8bae15e2062cf471d2218fc7b2409b8d62001644f81bd0be5000e04d80ed07860d2c62d83c30696345c00183c30696130c6ac819506060b3414280051aa2357c6838295076e57b48ae932e813707040ca8003051e026c1458303059a03146a28cc71b72130c0dc8dac818b0dfc0be8d1d018a34b20bec37f00060a2c0e280c51a920aec261817d1b61071665c8d37098605f46be41c1832a026c6cf8d2319c20c0c166837f272635ec47d8da282fb0dfc2798139084e05f446441b98c9a0eea04dcc6d0006065414584f318ca315c1478285059a311462784c318e2035404d8c68800b001466e93ef19b103b66cf834b1ab9031647d87970389001620f8005069e0d4472384290f1e1bac6328d9f198223d46914005800a0d3c076800506f212c2002c005069e03146aa81b91aee070427b83b32bf21c7a0e0c195059a36520dcc303032903161a781950372316c062878b0f3603340e0819507421f2a0e0c3031aa106e60dc842918da1e3c3758d29006200940ca804926ee02cc15f41b98d821e1c3f4878f0dd60704001869103720724344828f09ae0ba4018834685d331141ae8427098631a20e0c003038213cc36087870ef60d1414784d68383000c214878b0f0e1e6c3bd81c1051e331a15dc003051e332a0e0c4c1097a00ac6d3834309a6109c1cc81951b020d946d64005869e00140e08d07050a000a0e0c005081612ac3da4005832a00142108419038233048098d9a8383001420c842103820aec20541c18d2206e40e48689038200941bd857f00621e3c3c386eb0ef61fa417493fd068f3a3c2f0804885d306546638e1b00060a1c68541c1832a311470d8c68800b00143bd87870381001600184bd097e0aecaf2840b080a100c00284d5068e0dec6228287189d0aee3da878903831dfc2bf8c48832b065420f81c109860d8c17482bb198210841ae8d9e8577000c22481c109920aec2dd4363800611240e084c90576130c6c5800308920f540e08c95098e132424088a5189a0fac97f83770986107c0ca83b11982368c1e095e885d307042618d6c857711e465f8c848383107c1748cc1076206541b183c105760f9c1f481c08577156423d41c1876206541dc836307820ba4a0b8559089212f41f883d707aa070422393512166301c36185ef0252312a0e0c3b1032a0d8c1e082e9282e070420f84bf214630440b182bb157d0ee62ac844909820f941f5917d07722fe21b1c2e906c6366c1748003089214b4257933f0ab206541d883bf02f62af21b1cda305d3156422483b1032a00a425e8597077e0d8c268817b095a1f4c3eb87b30f02110441188c706860ddc26c82e91ae113662248d730f423652268c449083e065400185c1196e0e2c1748ca91996311434c8cc686c70ec40ca83bf083e136466383b1032a0efc01484c1097a12fc0bd84ad0fa61f6c3eb87870e0e1e046a584d106c60034081459798d215640ca8d251b5a207c9c98ce28ab311240ca8597084e366c2108d8d0ab235bc6d684d915a20ee22cbc41f032a0ec46618cc1077e106465e8559196e136466345599082112226cc19509e60ec401483790eaa0d12224c4d90892107c1d88195097a15646be8cb902f6109c25687d70f02231c6c0455989b211241d895eb0f3a1f5c2ac819507622134279841f1b5a190c66345598762136422495eb22b61dec20f81950ab2331c9fe8c448ab313640ca84271b5a1364224819527fa31a226cc4c31af60ec40ca83b52bd6456c3bd84c31b3e130c0ca93fd18c90aee1d8869102f605e46b782bb207912c61bd8c6c889306541d883b5077e35f2223c4471e861122257c6650b3615621dcc19507620f041df8db085770ec40ca802906f216d20cac3b9057606521dccd5d07620ee46af87990516000a1dccd570e8a35640ca83770762000c62d837d1a9a0ba46a883b92bd6))) (q (q (ReplayFast.packedGroup 6 0xdfc9fe95311ad606146cc877b016607a42c4914716864ef408a80972552100476183a100b6015c02480d10d9910068ad805322ca1004a0c44d389a20cb4277850104061ca43c193fd2c4d13461d996268803168c018832b0f0e456c366840126d2577c0679049085a23ca260c5df0c3e170c356817d2819090681a8241168d032e1f280ca897f30c40ab85f2897b0264258cbe5095f0f9461144ad8d6a1ac461d4483a1622e6223fca6b17e601144f04229875a11fc24182290e9d11ee3598626832306440cd80c888e301ac114930088b72d245b6444787da167c9e48fb311821af42238675282e133c0e8908c888f3ecc35e83ed0b3e23048d48447099e07441d8444787da111c97f861688b3009c0118dcc888f2a2c2b04247848e3dd4253865480bb017422340e981d20a8a080c023052a04e406a81010dfe0d068a3814f19464c1214dca6f140e488c51240b788b64752024c049069e3c9a024c0b71cfa0124798834105364f248b68f1f045a3c9214dc0490b3e3cc205bc049059a3cc2024d2b31bc23cbc1bf84710f0a1bac3bd91470092378479783c1005213dc1948cad06fe4ff43bd8785228e1bac25680b7016a3c5410185011b3200bc99793bd1ad6012c08a85e5047e11641098cdb234a3ca43a3874b00a61d6c0e486cd01b20a6a22cc06f25490d066f0847b1e620d0473e84591e4e00a479784af0b2a1e14375877b228e13dc79683bf095a3c5405b8d99005e4cbc9de804b022a08c48d291f5027d11ee7978ad11e52378429e83411cfa11647938f2d195a12bc78a846d80a644d43c286f102ee1dec8ad914709e600a41df8501005e3664a36932f284635ac0c286b3016a04542f2856b06ba11b4292839e86830b3422c8f271e5a3cc41de83411e5e170478a86991bc10d0622c8f271e5e12bc7988f2d077a13dc75083410ef61e148a386eb08f63782257c37f1bc111ee959847a895b51b478a447b80de01267978f15005e4ef49978049009607a404b8115202d11c627b8345069e3c9c1e083b31cfa0c0c7944459869a0e34795444986ce019a02ed547055e0172223c8cf16e5110608b94b287634f2484642558cba199c35441f982aa085445940a58a9a019c3228a2b05d60294949868d24c102962538a488103045c0f480450f91019e804806704aa2a7404086b5076227bc026897303da0c7c3b8881303f22afc56187cd15561d4454281f9157e019c04086b5076227bc026897303da0c7c3b8875b25e64cf44098ac30f9a2aac3b987fb0eea1ebc3df85e31962182493682a50b4e13c406d83e51576110404c923326660f142908053004202921d8c08103f22afc4408abc84ab5834223808103f22afc2f186b32352093c1768a75152215ac04b8215048a1d3417d830b032a188c563406780ce2a741d88a8504aa2b0c127815914ea2a449119317158d0ec60338a9d010217fc156845884ab1124033c08105560abc54289ef095a2aac0338ac3069a005a033c1fb009a25cc305812303f22afc04095a30a262aec12a8a75054e4b54057869d0542019c1388125238e2b1c25a94a684ab144c0f6831504aa1f7a0fcc47104ba25cc1d88aab010207e454e9287208227ba238c1f9153a020494389ef055e1ad40f5831f07622aac7ff8ac283f307e4b06444784b62b0a0fcc3b1155602040fc89ef04b62b0c826844683f302042ff81f88893096c54e43b187da25cc040845107ca2aec1d883eb15861acc2248a85295e0d448bd941913de07a412792a914e9112604083b10bfe112422cc1f913dd112604085e507ca2aec1d883eb158615a41569317158e506c22487f887630fac54e83ed250e507404086b513de0abc18f87730ff61dd43d7897307ca2aec04c842d111a223c56184410ad24ccc92493e728320f14290850f0a220d449b48053295e1e2c3c48a850f36137ca2c83b08893204ca208abc84ab0b5c8528c5c81032b14040825d12e60fac55583e715760f444f7804503d245ac37987a7013211c42248ac708b22a7412a8a7528c611ea22cc3d113de1ac422c934288e309744b983d113de07a41f58aab008a11c2224c3d113de09744b983eb155601140f4844908e3114c55f811704ba25cc1f387c9157511261e889ef04ba25cc1f58aab008a07a4224941707ce2aec8b586f70e1a2a744f7825d12e62aac022835911fa2a12224c3d113de09744b983eb155601140f486c3096a2b0455e83e7157645ac37b87bf0c2216649e186a9150a17bc05f8abe888325cc56186b708e22aea040cac5089211ec257826307da2aac5618441153a0f444f78081028249745424141822e07ac15485e91faa1dc438687bf2cf20502040c4af04c60f444f78ac308822a740f5925d150a0aa4040856b096112be1f68aab07a227bc5618441153a12bc1548a850e5e2afc08b825114ea3d7c56383e91576027c2a68762895f2b0c1f68aab07a227bc2208a9d1faa1dd43d784af150a1cbc55f825107d229d4a318aba8963094453a44af87a227bc2208a9d1faa1dc43ad92f308f7155455f4449958a2b0c4b98449155611741e889ef08822a74361888d111e185c22b9219157e2a141548fd50ee21efc3ad92f30bb22b1c2b0904f054a49b482884ff0b56151429f92dc88b30aa490c8a8488930f444f7804508822a740f586b726362a147af8ac70892) (ReplayFast.packedGroup 6 0x153417381b712b60fec1f28a46836f02941f68a3a814b08645299009149e029412c824f12b646a4501856b012e488c9788a1f05de019a052c21914a64024527854d14921abc51580a505ce06dc52885c70a26121c40986030d161a3c2c6865084f34a440d9890a836f09e44ad83e9148e086452982e72012293c2a68569283656043ff81b70f5e48ac2aa8a4a84f31b0c0fa821914a60b9c8048a4f0a9a158452483770d5e07b427283fb2b6a1dbc523868d0ac615ac40384ab0ca2280c2e08425083602bc46b8a0b069a42da10cca49053209e45159009149e12e403382e50432126c5268d970a7a0e9c52383e92012293c13c8a2b00ce0b9432286b712b601ec91b421984f228ac8048a4f0972019ca18877505ca08644ad836180f6460a10cc36104f228ac8048a4f0972019ca1887730ff6086451d829907d2291c2b4812d11ae29421b0c2791456402452784b900ce50c43ba87af043228ec52583e9148e0d4c1289314853312e40338299043309e45159009149e12e403394310ee61fec35b83e507da291c10c895a853309e45159009149e50c43b987fb0ee2204c2ec8a510b821adc51d85130c061a3c0964279a0124c64033825912b6293c8d482f1049e287c93f8a0284870164379422d88ba111a10cc5690132506c44f8a530972019a10bc2131f6108262288446840f006402f88f8840b0f542408c950992131c4528c4c83f3152c69f417783da07a451a4175863a48fc256417395be0abc4fa40fd898626da072c4a70942301a06cc4a72339034e723849f08c9021627092be80b346443af81f880a339440f0402d82fe019a013c0d30516034c1478049005a0d3c269805915a244c429e8175042e0d9c26a842701b23edc10280510912009c06a82851fd1009e19480270daa1b5c36686ed0e061dec04280fd008a211206cc175045a3eec072822d19da03647e040d3869e016406984d500b200b406981750042134c10b8b8d0b3e0d3c56891310a7a05cc2128049050605dc07282070b4e082210bc2792045082627c832906921dec3c087f30ba218f42ad851d0fc21404800417381a62e3402c802d02ea0d3c2698ad1226214f4078915906ce1e1438387cf02ee05cc07241759bfa08b470e417381a62e34269802d069e0164568913122b21e043eb8ea502e63edc7df864b1fad05ce01780d3171a134c016834f00b22b4489891590ef6456c0148329045a58a480e80d7199e381c80f40e59ef208b47c240d3805a0d3c269805915a244c414480491d42009c069817b02e601d40ba90331f7e38a482290590a4e45643bd820904c603941db8f8c841313e419480491fde08247c641779a0638247f68fef1fe23e0406cc37f08d9034e02c802d05120124013834f09a63a84568913104fa03640698e1f205a3ee47c38feb065a014c102802f0729034e02480271b423ed400780d301aa24747048f811fe205dc1db40d98092009c75086ef0de21c0c3c2810301aa24742a8826f1fd501662698057005a0d3c06c8ad11d8a3b2c75d805900920a246e582831d8e3ae44988eac80b3372c75d8ec51d7e3a8c76587e722b21dec8ad88e31d820164293839d07960e7c23387870056109427c82050b3e085c9c2938b082e37ec75e8ec709fe090c67c8360842f3aec7628ebf1d463b2c3f391590ef6456c47180590a4e0e7c3c087f30f0a31fc31e8b5d042e09f475685a911a5085e8ac87810fae03c4762842506ce12ca06cc34f0b3e4bfc56887e7051e0a2c1b381af00cd00b610c802d09ba3aea016c2191b9614b410c8ec909ee0ca47518523040a00941bf802d25620a3c69d921f0a0200bc47485430aae0a0c9de8ead042e169c14c87e125c61b8c06c83a1009500b6296837f043200b22abc37f004a13dc39991470f061fa41a2854f27f1150e1bf84f7265e1a047b58732805b3b2485382d7051609f469d8ead085600b2296cec70433429c10c828b1a75086610c90d109bb0d2c02b4219a14e09f427c8029065208641e082311bfa3ebc10385a71f824ff43bd921f0a0236642a187e084333fcc2d38fc3040a38b427c802906720ca482d9475243e3c0c017850104321cac3f086eb0ef6520403f834486230cb4188435b8d5a528c329414f829e451c14a940f001a2d0a188c02109de0c420e5c7bf0395059e1ad859f09a612e4139808f02ce19a433793831182098426e8fcd141e2a041a693c90762374496a952889bb059c33784dd0a4b130c30b44dda9ce26520b3c65f09ba155c0b344dd84e60d6c9e494e704c2136609388f886b719d48d4429f82ae01ec15f4273898607f6337861709ae0d3402684d3097219d40fe82730dfa2844507831301060cec0668ee084e7135c1a6866907d219bc33a833706b614b429484d3097207f46f592d70e4e37ac02682730522546479042738bf60134141829f04e64424629845b110e550ca3f44d78986111a26ad01b045a3ee2269c4c300ad13462b085f10d4a1d6202bce27209e3e2cb1384d309a2015c82882cd1d86167c01784f3076a513405984470d29134e1bb837f069a40c2268d04309a22b4482844d1a08613441818ec280af148402b44d1a08601bc29e834f206253849fe877b228e4ef4118823f19b63ef2200c2312b31015e02b84d281a30a247fd405789a20cb42778501005e080c1a79031004a)) (q (ReplayFast.packedGroup 6 0x5124153925d03b6098c1388b8b05b2218c7af824d186e084c15e8f7e83df1a0c346859282b314041334141888e117405840ff8d721ea2060c5e70a0e10ca035c06b179e0fb40a081ef01824c5cac48bab181201ac5e789c325ee4d640ac40c181822eac0f791a905da03fa060c14100ce07bc6048c89018201ac5e782b52b0905060f78c0900d62f3c0a08bab036e12e40f58c0d19120b9cac082b58ad205661f28bf8828307bc25c86cb063603fe127886e818303045d580ff04b6302207fc0c1175603fc02689c3049e00740a0931909d2019c178927f1705050600e856b009a270c04b8c0d25e2037403340ff81822eac0358bcf014a09644e181e901fe302c3628457180a045cae5806725ee0b1404b856b24fe4a741b292f117061bcc0a88c0d23224a6c9bf40ff81822eac12c89c3014a16141568b53049e056400e8b8310de49fc98c8066818305044e1825d009a1a9c60480a50ad607ac15482af16a6302c2f880c101fd05060a08c0903df01ac1f58bce82830c540358bcf0282019c0f780a505520abc5a98473181507be0358bcf095a042c0f783d082831adc0f6806b179e2cbca18807b113e0b943ba81bd0e3a06040788139116e0292035c377201230240358bab0d6e05044e181ed0582302c859851303f6037403392f7056a50c444f8005024a1dd40de8495181a1c740c091eb01e20b441e8c6cf13350b068048c090282270c0358bab0d6e0b04adc83d107df125400242c1814a01ac5d58141138601148048c090d6e0b045978066858305044e18045201230240358bab0d6e12e4606931b16a617c42bc8b8313a60fbc31195ad0eea1db45fc86fb0ebe1d843bc81bd003a0b042c082130e590ad60358bab2b120b9c25c8c0c8283402460486a70ad60134052806b17560ad425c80672b1240f42898c0b0aaa30140a08f5f16a50ad60358bab009a02940f5900918121a9c2b580ff981a32246a1406b80d609644e1406ba0123024127801d012e15ac07f81b700ce46a493f92f100d503fe127801d012e402460487610de61bec8c887ff234a46a410a883700d72e0c1788c0c80c7018c03583e281f746cc62a402b80561c1c07d800d01fe10ac28f86eb06720ad42a890bd009639b22a8c551009616aa2a8c55106fe16ae1428e128aa30a1480842b58dd61c1c07f802b0a3e0ad407d800d0aa2033c21082850b5604241bd804b098638521bdc37b1c1e385a1bdc37b06fe402a2d5ce111992403a2a8c421085600ac07885510b56561c6648e668b5700ac19c8413086e00dc02584c31ce50ad621380fe84230a541089145056916a60f58c67166916861578bb68627275c4af82af135906260c4900928f506260c4831301ba2a1c4cd823da8621dbc39d82e5244d06260c4823d0626037454381fb009a265c22f83e51212266c5db8bbd0a9e0bda11ec23d0a9e266a11ecbc10f72144c189804d132e0374543807b167a163c3fc87f70f7e1cec9438bbb24da0d4411e823905ae084c047834d1f8d06265e18bc1062601344cb80dd150e06244a187b90a26266c16785770ffd06265e18a87062601344cb807b116e0faca3d81890952266a0c4c54d01e2250c0c4871b0e7a08f20dbc0dd036d166e25388dc8b333c1c1e090c082e705cc552459793e22a7c5678881159516564cc90208433554410c436f86da0dbc27195f28b1b2fcc1578ba28aff2c3c0528afd27ba2c4a2bcc2f3214915de25488a28ab70ab474f44f98d72176430a432186420982248d0e714d507ce0f986011cea04e47b941f383e604e473c42c5849e007208fc2e90fe902261ce84c30ab2117c1a68455009a46a412d82010d960fc48f48915023e02241458db28113093c2ac82012352096c026839d08be0fc40a391e901ba023c22a86cb25ee02241ea8c6b058a21aa08fc491074d02261278559040246a412d804d073a117c1f88147023e47a406e808f09860d3423084550d963744044828b195613e4248c1ab0d3e12422acc2892351022602685d301122abc4dd8be520721eac5f3439d84021b2c427814b04021b2c427839c840b391c1029660873b0d3c1ce454392ca25a44aa81c712a10e7612c82010d96133c8d492e925d6096c17c82fb051612ec2a18e59111211e41ce8f0101490e767808e87073a019a2a1d52725ee3a1a0fcc1e500fa07e2296c10b0aed06d63e186fb0862070c0da80bc8a4f168429343d987b23ba2293cdd91d9e39c2291c21325a9147604881bd2272093227fd26b00ad13e6657833e8683035414a834089ab096c86543d181ba0f42256c10b18f512ae1f6872e894317b430c439f84062352034c44b00d1039e073839e8777018c1dd449983c619120ecc1cd03b1121e144828b03e511b664084ec865726542b041978656065a0dfc499037d110e67586a8882f24e432d43b7885617320b2c63302c90e9e67e8a0a831b076c0c643a187423db47a584191ec10e86ad284272c990e7e2218f692b7d0e7603d89c90a9a27321cac07f010625fa0e9c42303a50dd604b8f4885ef15a404c82f686cf152c2518299a422560210ccb5906ea2b5a072c06701ca306460640a5836e019c0528a3b0432294c8048a4f07ca0fb4523895b0ad2026497841b7836e28ac1278a030432294c8048a4f036e28ac9118a1f05de46a20dbc0a514764024527821914a6) (q (ReplayFast.packedGroup 6 0xd3412c80cd03fe0fa4026912d003211e41d48617051e32ca059c3ed069a0334193825d07da0094261834d04a2033412c83e9009a24bc78083910f3e02cc753828b06b102ce5d28bf317be2c64801950e804b0fb41a6825904a203341f4804d05e220942938391061e1704012892f141e122c81582930c0214241b04025819a096412883ed069a209418785c107a2149c17881ff07d2013412e80b30bfe1b0ca5a84530ae2127c59d844328fa4e442ee8b030a961abc245902b06ba190486f90c5004a064a187c25907da03341a683e90a4e07fc22586c3296a114c1a682f109160d5c2ff8825009a0974059844328fa18342a783d9061e3eb2225c34d1ea201341a6844f05e1110e0268c9d08960eac7288a14875307fc026825d17ca11bc3534019992a12041d4932b197e07840098019088511d677f948c88df28fc5ed8b9d03d63f54457877517d21ebc48492af17c5115e071858288670134052825d07a615fc6098bb3183630040f586b7063a540ca3143d3855e2ec45d695a317510f4635e8d9707d2567433b419f833e157a1c9c273259d0d962d3814f10050d8692f8bde86b3015ca4584ff0c021662193c05709860bc2192c8010a263162185d30b15a21f9a178d30b1bd6009a168c32d1d690b16495807d044e2a6a160d3b5277204c431b42198b2a1b6405240e584320392120c241009105be49e810702dd0ad698584488487004ca1441d3a34a00720c3c0b5030104a6094809d0ece061c0e989d9058a1b141218be908ba0f9486a806b1092309c24a8c3329960c6c5c74243812e08fc18a8a2f0d8a1d843799191234a0c6c34341d383a60274094824284c7220c3ff9332848701ac18a8a2f03d201fc41682c483a7061c36281d3063626820e9c1d30139061e3b3809d23520bb40c389d903a626820c3c09d062a04a4517818723520bb43b38243171e49fc162424383c61abc03d854d25460b120c3d1a905da1d9c04e8ad703a62a4a094c40720ce061c06e8407049e04a456b41d3a4460b120c3c187013a093c8af801d13b249fc1e98b8e830f101c1278129803a02742a695b9092a118416b88370fee201c19385c10c2d02760e981870486027422e92191dd6015a04ec2631716090c5df818714be074c361812915a602744ea8be5008a09ec61b86b1165d09ee2ec862f05ea0b044c9426382522b4c1218bbf05ca061c52f81d3013a275415a8c370bb2235c617811720aa2f940228263108d090e0c38a5f03a604a4569809d13aa08048d48767049e0bb461b801d1716025c1218765008a12c20c3c1d302522b4c04e89d500f656e424a82d1177e425c13d8b8b02aa061a168c1d32b721254230812915a602744ea80050d624dd461b42b5813a27545df84e50eea1c740948ad308de01aa0e9c12915a6074c175809d13aa01ec0f282b5177e093c00e8097253a1bcc02c909717150ad60e9812915a60ad415ec4a900d50ad60e9809d13aa13943ba812915a60bac1b041d3986a30dc15e915f177e1ad40948ad305ca0ad40e942bd986e30d452f82bd262e2efa15ec12915a602744ea807b03ca0b9435a95af0eea1bec05e904109790ad60948ad3013a275424a84b5097d098e15a8eea8253098c04e8129177e0af45f289d5008a12e461b86b105a20bc46178117061615e45c582dd056a49ea185c2bd17ca02740948bbf13aa12e461b86b126362d7a178c55505a302740948bbf057a2f944ea904118690af60948bbf097230dc04e89d500d64adc04c84ae848702744ea86c52b960c9456982d705da02e41218b8a84f70bac8af8c36830f02744ea81e5030e1c6c37c929d0589074e04e89d501ba2b4c03d95b9186a47ac22a8c2f0bc647b45f280dd15a609ec04e89d503da04cc44f8b2f2b5e06f40e180430ee21dd43df88130e3a06d4219818100d60df423a81d3269d09ee35a95b9186904a6094826381ba297a094c06b049e02744ea801d00fe07a494e806b049e04a404e89d500fe007440886cb19121bd439d823b042a0c6c5c54129a10e02761f6804d14be1a9c04e8c3704c609645df81eb0d620af418f87750eda1ebc8c886c305e20fa422984ab05a2308c2fb8b5f15a64aac25d8115042604a46728b8b1f6209ec30b42f184c6013452f8259177e027461b86b1185e045c18680f103d60c7c035876f0e762244618874115a603340b142d180d61a9c36183e908a63d042b942bd84b22efc5f2804d14be30d415e93dd185d0af60268a5f186a027461b8259177e1ac40f5826317ca1a9c18f87710eea1c3440987af025e2d7ca4c835906fa49dc1f48c2284c7098c12c8bbe84c7013418a8262813b2f9412c8bbf09722b4c0268a5f03d61a9c18586bd07d2308c04f82d10bee0274617811728c64a243d88b5f057a070204ec6a7013e15bc35e809d009a297c0f5830b08a630d435a82f1186218b435484390bf63f3c9e78b5f02a222b2178c47500d50b4635383e91846027c2b7806b0616013452f8495096a30c40ab8393299647045c58115022e2d7ca5c8c2e84c7098c77542c182ce19ea15ec15102aa52a45c5426394be1a9c12c8bbf055e30d41318ad307d2308c15e8f5f186d0af63b283cf1715098e52f82af186a07ac2bc84b9171630dc16c82151efe1db43af94c704c6497215ad5c703da02cc18a8eeb14be0abc61a82610be2) (ReplayFast.packedGroup 6 0x60c8df40258136049c11080250157007c141812a804b026c110857b024e219c00f81ff11f202ac09593f7050a162c01240f785064afa012c09b048a42940d3818104a204bc8049193004a03dc5218a2912b2290450e929f03da0494311860127190096804858d19be464c04d90a501ee153428c8139023e009496a93f71c7d047e08f83fb1fb5047e2b48ba5173e2da472285e3023d091604d8127034e07fa113ca2912b2290451e929f07f507fe00f827d0255069e04d944910c6060e04d82210306073c8cd4183813606047c1812711f2471c1038221201217d4151828304fa069c918947f069a4f2436c4181a3f20a0c46c40f785ae4294830409b81ee283c04d80dd044d026e04d81ff096a283c07b8171009a2264162818117e2060c49582e5000a226c13d41ff8306026c07b8a0f009a24ac85a8227048a0bd40ff800523fe09eea9983e70a2d09160c18a0f013642d40268899058a03dc113808f05ca3b520c1c09b01ee283c24a8183216a089a0c1c899094a062204dc0f7059609ec113809b094e062204dc2cb141e013449580f704f6026c11340f7848a2bec0c18a0f009a24ac07b82cb04f62a6c5d289370a9a226425488a3105624140c4427b81ba283a07bca0f01ba091457d82531746283c07b827b23d5060e1298ba281ef283c0268899058a2a6c4958273048a2bec59b88e511ce2d3459d81fb0d7a11540c48b9f094a04740c182bf0122026407b8b9b1232160437b86f514161efc38b922f017e2da45d0862f02da12d4247418382ae05545d08b69096a0bd445040f7837a024c04a80010da203dc1fc81832aea0a9213dc24515f6283c026892b0d7a12d40c48899058a2e840fd8a9b0b0a01342a7808f05ee2e6c2c08769250e0cac5cf83f51df9091650780dd141e01345d2892b05562e8c13d827307ce09145d0889917364964957424585562e8c2cf83e71736091450781fb009a16bc4848899069a023c17a8269115207fa122ca9b141e0134495827305562e8c04b8ba5166e179459d82cb0d5a0f9c5cd856f05522e840c488990b8e129c1628343017a2da4379863902da46443d38245255a084c1c882d305aa1fbc93888ff08250aae50780dd05550aa6310815705510aae507804d125609cc2b58ba50d66025c2f088988553025c0ca83630e9a0a5c40e41818556060416b804d05ca0b641738a83165a0b2c1dc87dc83030aac45e88bf0d6a013449581ed02660c749318775037a024c04a871d0df602ec00086d101ba2a0c0c480f703010a4e026870e84f7344c03d892484e707940f68a9a84bb44ac29792be84b3395ca96837f20e908662cb8ac88227044408986da840b05540e441ff96d22dfc1558b2c83fb1a5c21c8cae832704bc209925c81a704bc20992fd23a9033605280f900cd031eab6858e816754f45e540a1a30a1fda04fc213047500ae01590dc80d3178c65d402597be24845cd401987da0d340638555004a006406683ed04b20fa4026825d00d21584a7384b90d7a09cc17880a11ba202cc2fd809e8167034c2b040a184ba158413984b901664e0c02692d7087a10dc1b881890d4a2382034c0c7004a006412880cd03fe09740c984cb01fa09a421f843d07c2028403481e08327009400c80cd07da08147a840c7804a006406683ed1ba6031c0c98e470ae259820c9c0fd027715c413440c787da013405980c708c9034e3528d470d5219ac01b83970c5e4f0403b40c7819a00646e983ed07d209749c1836d1ba2158413984b901660944a7388c10a7a009412c804d09a214ac4a381dd1656020c904409f81061bf2012c01907da0fa406386c3069a155401284c300d6034c04f83cd1e320dbc147824081a7031c1f483ed003215541a68251019a0964026825d01a645da04fc3e904b2094400c80c70aaa04ec02680a50d6e07ac154819316aa4c945748b5128c6027c3d887630e9a1ddc955822f0639064e02683e90032031c2aa83ed069a033412e80d3a5ae17c426880d3213a0a04151413b809a029412e8bb116222ffc60881eb0552027c08b8b5702763d7c3b68f7f1839031e12c804d018e2844052801904a20fa412e8193055e07f421982e505ce019c25c8c1e83fb031c0268259025e28420c9cbb3025e0f4a063c04d014a006412880cd07da09641f4825d004e084c0c980c725ae0d341e6419397622c445ff8c1b03d6491a063c0c71faa2bf45d48bb316724aac3598513110a5262063c76d1ffe464458992ab1801009672391bd16c1006612c83ed019a094400c8b0107d22f342b7809f004a09745ea8b99009a200425c86bd00ce50c4172876d232201649558b770426009c13d947e804b09745ea8b99009a02940f58503245256045a2947f05ae42947af8b88803309641f6804d04ba00640128dd30166130c26580c70326283c0fe85290ab907f60268d6083270974a7393830ac207fc026845309a214ac50586130c0a0a244708a3f14fe2e72059d2cf03fa36ba012cdd3003203341c9830a803302cc01284c3098e006425084c3098e0fb41a68251019a07fc12c83e9009a09742aa861724320a3c236841505160a149ba8d110432167492991c48033064c05980250986131c1f6834d04a207fc12c83e9009a097464a84810032242423c861724320a3c45d947d27224eb45bc41938166009426184c707da))))) (q (q (q (ReplayFast.packedGroup 6 0xcae00c894e864f00644bf4317803225c2188c01913c10c3e00c89e285ef00644c542f18032272216ec01912ad0b6600c89ae85ab00644d942d3803225e2165c01913010aae00c899e84e700644d5426780322772128c0191369081600c89cc834f00644ef419d8032258a0acc019138d05062e3919e819b47bc035408f90964f8a043d4150a6620e202dc0cd00d500d661285a114a900a618382048017021c70e805b1b9a013c01a8dff046238fc5688e35001638dc014851905060a3c7058e410cb237da014c05b1b9a0ed42cf804f0032233421080d70ef6136c8ad8e3b26de4bfc1e5814107e1002e02d8dcd006a37fc1188e3f15a238d41da859f1c3a013c279800b0ef6456c66784670052146404792ff1c7647dc31a8158811f146472088c52a22382a014c04f051e0a0c7208e0b029e37da005c05b1b9a2b4471a83b50052013c2798339068a0d241bb80772a76130c0058e3b084e146201ace1d00b6373419c8df7002e023c71f83c11c7200d412283dd07b606748ad877b1046133426584c3074e069c71d42458716068e00c83f0833b016c6e683cb07aa068a01ac04f0a02016c6e6802909e60ce47198077068a099c3bd8601228e390401a8159850a382a047c339002e4f2202dc245011e0d3c02d408f860638d41d98087869e38c202dc0871c62013c2778e1d0032016c28c81592012023c0198171033a09447208601183615341db42518032016c28c82851c1603547da8e390842063471b40879c62006402d85191c760ef404341598032016c28c8159048b0b3471f415982b2390430b834b1c6217fc2928e3b0c8e0ef41db41599c3a40242ff804f0032016c28c85bf1c7e0a14afd85d91c1638d41a78df724ba38c414a88cb07660564a9d84c31c76109c5af854d16c5069e20c8e368347459471a4005a012001201ac295006a2d0a0c1c32923721afa0b1c2551a8e2092092c37b200a3ff41be8e0c81c3376c1198e7480d3171c03440ad86320c5c0f689be809b07a413980dd1451001604e80e1009a29040568bf5024a001455a95cb174651f40f582e70af22df43118bd51002128c9494005815a2fd40268a41013a05c407c81e3000a2e8c8d482ed16fa036410a824f160d04960568bf5009a2904070809d024a2ad407c81e3094e01240028ba323520bb45be920b0e321c348db828d11ae2faa002c0ad17ea027455a84a70d62006400289bc824b02b45fa804d14820384ae58ba303d6049425b82ca824b0494078804d14820384ae58ba303d602b45fa86b1063e1dd43b581f5013a4d14ad3845316fa00645f5962117de058c1a693b5048104960268a4101c2572c5d181eb015a2fd4358831f0ee21c341738049024a4d14229813f022e2faa092c1a30ac2200481340ada62e12e44a08ba3009a290455a81e301c202745ea84a5010652fc38b876f062e3d7ca3e404d815a0b5407080ad01ba2ad402689bd03ca091404e40ad81c2037455a804d137a2e8c0928bf5015a49340c18774824b037455a804d137a0384adc834f03f61184361809d096a2f545f7807d09f22fac0d583f51a32486c4a086731da103861288bf3034e2e8c35a82d3156a0274520812501f22204186804917d604545a580e122c509461698ab5034e2e8c1288bd4834f0b4c55a82ab148201344de87f103ca46a416b831517e602748af909717ea069c5be85c70b350aae8d482d305560bec5fa42d5a62e2fd2169c0dd05a658b409242d397e6027452084b917ea171c02b846505aa46a45d181eb19620b4c2f282dd169652e45be42d589722fd45f982d705a60be45d142d3813a171c520831903d632c43b7868b100e237c2518bd485972f544488bee85572fcc04e8ab50d5a171c07c870b17a902b616b84070159060e2bb8bd4826b03c409a8182826f080c188404f809e4092043c42700d5013e043804f0a3200648448137011e38f409c81b6826f130c09b40878556021c83583c11dfe0c0c76b42aba1120aac84942c583da031a155c59f098616fc09bd08f010e41ac02785191dae35fc0d783bf00cd013e027808786964222027c0872126013c77f907d1f32006402d8ed720d6005c844813707160fc41e583dd07b645948ad877b1046130c26584cd074e596a09bd06b09ee1484029832d1c7a00bc101802120ee01dc35f877b0f0e456c366839f22ea577c1ff85a3085a476c841404f9c7a021c8498f990032016c76b8391069e41ac27b83c12112013c35f877b0f0e04dc83b851b08020d7a09bc38b07aa4b5c26591a901360a3c78c404f869e42241bb8077009e0f5496b84cb099a46a40c48d0f0aaa0ebc5b04087869e41ac71e801900b63b5c0108d4115a23e64141828f20fa00bc7fc909500a604dc84490770716130c847800b13fa4a64841404f80ee54ec261908f2cb613f44fe400f801e013c8b48086855301ec77640c5818a0622120cea1273a090213dc24100d509461729533009a26f403e9265160e0c54012804d137a54cc12881bd013a12942f94251809a26f42148bd4848b101c127825b05ae129c0b882ed048a055412887f106ea2c1a128c6af00f63f8a122cb7d103649d457841a799be069c3568ba504b62fca0d3cba704b62fd20c1c06f016a06a40a881c88303188c483412b803226a2092d0092a7d047e00c8d15004b026ca24802510c6) (ReplayFast.packedGroup 6 0xf9c5d88bb500e3025c3b086fb114d000e0978b3900062bf403880dd097206dc0488b9907ca0fac5d48bb10ffa155450881150ade09cc5d985e5053a07a45da8097061201ac8a988052882156c07a84c11032203c40b86fb0f5e05f43fd80bd255a07bc09b9332812315541398071036e01140f484b9176a2ce45d986ad22a6156a038c07120122ec2038c58500ce000c59c80710d7a01ac04880eb17662ebc35984b502a6029424188db041217046cb40eb80ce055c0388585093209cc0018afd012e2ce4184809117661acc07581cb07ca2e6428995b10e861fe43ff881303920a5ca2740eb861202945088256812317bc171809080e301c403340918a822e62038c00315fa15ac13980970a55000e59c827304a62ec407586c31766000c5cc87d10a2602940db845500ce1af45da806b094e1492001cb3901d61b0c5d986bd176a1aac1298091176208fc216827306ee0f945d480990ad2000c5d7806b22a601c4978806680e32ce45d985e5061209cc06e81f5036e12dc50881e9100a156c8a680bd026a2062001c5690bca0c24139862100060aec0ca87ad0eb601c4a0c806728c24cc40db407184e6026418488eb11da12640ab916b017a07041a3802100e2046c08c415388aa4792075c253012209cc07580670932054c0ddcb331751054e1f28b9902a62ecc1298bb1167209cc3e892870149054e2c084530bde46f435440eb84a62ec459c81b701d609cc0db81e904a612e43fe8bb503ea03740488bb1175202642b480bd0ec22e642288f41099e2ebc24a86210aaa2ed459c8309176628448a985e506b608cc1ae40918df61ffc59c8bb1012212e40db8bb501d62ea42b4941a81d709cc1f28b990fa215545d9409180d61bd438b8b3904e6019c0758baf070202940fd84550a5224245da84a702a602440dd95dc82a711540fd8909176a126452c816d16d6559c47f409189322ec437d87ff0de61e9c37c830911d623b404880af038a2ea401c81530ad24ccc5d985930a7e1514001861f254d0e06033849917621bcc3d386f70e1a2ce41848273022a03e4b0f8b9907ca2ea404c92330ad207141c88151294214aa075c06700d61bd438b82730936055c07580a500f655ca075c06b00ce2ec437d87ff0de61f1c37b88130f262ce429483df09f22ecc2f281cb07ca03ac5cc867f0a260d4430181ef127e0e020e5cbb103962ea21efc45503f6119c0338bb50976559426783f31c010a961f28ba88233046436841cb83961ffc41e8b99021e0f7a0e5c27301321ebc9438bad24562e64087c45f03f624245d783f504e60f945d4809901ba019c0ab849918c6483c59c810f0612072c152452ba5e22ed2294cbb10ffa1acc5d982e308c62e6228ecd191d110e16a5287910709146e04c86e884f70c2c13d42e38bb2185c1bb82e30b3e140c0d18261015e0ec2206c04500f602ea171c5d9098634aa114c5d91a5503fe2ec86b901fe251c116867b081a059a0fec69f045106061718180839f0abc2d4419183223462026c1ed0099051635181fc8217042c0a2418d839e06321e1c59f270508a629a822885bf0f0c354427584ea4afa02cc2df00b106fe35681be895f282c2578cae82bb0f945148a2f0b0a029419d851b097228e42a584a30a3a114c51b85c709860d2c862815d10c1147651780a50a3612e451c84a307ca28a428e86c3146e144c292c4c72221147605282dd145e0f94514851b097228e42a5851d00fe531228ec51b1e8228cc05284b91472152c3578a2f0f4620a4aed85c10b8e235c51b451b87ca146c26185248a3728bc1f28a29014a147428d8525814a0b744f5807d145e28a428fcd19069a52aa28ec2dd13d601f4252833b14721abc2a5849310fa1a341e4451b87ca029416e89eb00fa059c68c854f1e09145e06280268a1b3a2c7ae8e7a8a13062402b45079bb23a6c7848ee31eba3b12281c59f118113f62cf81d1015e475c13041df861609dc03540b18b3e077c352866b0161007e2cf8d19263209842278c990b3e007ca73820689d33dec7614395872a019c03d837a88172f5c03f837082831ab40a04193825e23c40c98464808f011c024405581c6015420544db9a322092268cfd90a1902b6989851c80330064056400f8032003a25fc0191a4d089e00c8226858300641604129803204a2189c019062512f600c854289630064499432180320c821cac019072912be00c94ba8907006424144ad80324fea23fc01908fd0ec600c83b08957006454041ab803206aa061c0190185127e00c8662891f006442141f1803207c2240c019211903be00c80ee88f3006467f40b1803202c2237c0190ba511b600c8d12848f006412340c980320322227c0192771112e00c92f688870064a6f443d8032552221cc01912a510ce00c946484c3006413044298032257a20ac01912c9101e00c89828803006442a43ff8032268a1f8c01913490fb600c89a687d300644ce43e1803225521eec019131d0f6e00c895c87b300644b443d3803226ea1e8c01913810efe00c89b8877b00644c243b9803225da1dac01913b10ebe00c89ac875300644d0439f803227421cbc01913b50e4e00c89b086f700644e54375803227121b8c019137d0dbe00c898886c700644c64361803225821acc01912cd0d5e00c89e4869300644b74345803225f21a1c01912d9)) (q (ReplayFast.packedGroup 6 0x38ac6fa8dcb0086084c29e8e5f0a02080c27b8c5110461dec3be8787228e456c3f580171c420f348ba835f1d1e4d9c9e885e30ad2162495595990e92014c29095df037218940c140179c3e372c41180170ef6456c6e58057048a0f2c1ea91651c45024670f8081884e01c602b84c31c51010e6e582311bf900fe09180398022051a016c6b719a9004600884c300720044230802d051246a408f402d851200b401f80110216050c083834d250e07ec06e91a900860a3c00b83c3001201c42b881a306d644f2021c0771ba209640bf8067136e167c0d180a90afa0f8c01d86a0805b0a2401f80110216050c2308107069a4a1c0fd80dd235200b4021836d25b21af46ce828701da097420b40438b3e01dc12c84cb034602a4021808108122cac64840819b3a175c076960107c5010e9a48f5501ca1b1c33d80ed07c500b6008810b069a037402180771ba2096407e802c808746a401f80110216050c083834d250e07ec06e88b506e6075c009804302de4ad4038c0e519d204ec02ac06705ca000a021c571125100fe01c80110216050c2308107069a4a1c0fd80dd082205149ce91db082649a4271803f051246a419b961326fa010c45a8017090a209429d8c5d009e0c94854404380ee03f462e403f80224a1c8ed84e308c2139c2098107028a49a49ce80390216037404d91a904b60c8c17d9097278e068c02a880108de16046a7848e807300440858461020e0d3494380dd0616019c0358039082205149ce91db082649a42738631278e365c01f8bd917ae129c682403f879a132c2018d0c80730044085834d061601ac06e806704ee0a348d4800305ca2252008c34d250e07ec0a691b318c60044adc91eb282e015c0c4809b1c8e315407390e30d75004680481fb051e185c24a8c63236605341a6928701e2037426381a30022457c48493e10072391c04d905300d62f9c5ce8aaf07a62f8c7bb81e700fa055c0fb4039880631ac1ea84450cda30fc3178f4f007201ac0c4912c80733c0462e80388023068c26381fb10da03748d9814d069a4a1c25d83a51be200fc2018c5503624e3c0448f4f2cc2004201fc3a50cfe02241304039869a41ca008cc5d033201ac008834d01f6438c1809072802303ec2858618800709cc03884b900ce004400187c10df200e42068b9880730f9403884b900ce000c3e086f9093206ec139400380722ecc0018bad002201c42f1933907e600fc0b58baf088201aa01fc06b039a05440018bad002200e45d9933907e600fc5d88117026601c425c80670932178c1398441175e12d4484816d279e11945b5839107ca0c1c5d4809925bd00fe0088003175a09cc1f380811751004603884b900ce000c5d680391766178c13980a500d6043c5cc807b0022094c1f38afd1752025c1a99388802301c425c806704e6029403d8003175a01ac0878b99093200e45d988eb11da2ec4289803f0eae170400880bd0de61bec3e387ff0b1e07bc29e8e851b2e2eba008cbb1014a000c5d6807100d6043c5cc8039176609cc47688eb0972019c24c807b007e1d5c28985e3037a070c00886f70dea1bec3df87170ffe10c42c7842308364812008c273012602540de8039176601c4052806b1762000c5d6810f173223b447584b900ce126403d803f0eae17242e285c10f9a144c2f180bb008602443ff812d0b1e07bc2b285671e1a14f4395875d1b2e00441588baf07f2126cb0d80be812301ec38e81b50846106c41d403f8a26178c40c88170df606d43fd80bb017a0fe41fb812d0b1e00fc02180930db615942b385490e5101c60018bad00722ecc2f1827300e2094c1f38afd1752025c048806702322e641a9927700f6469a08cc3eb00e1024603883e71752000c5d68273036e020604083eb173101c601c8bb3176a1ab40018bad04e62ec4038806701ba06dc0488b990906568c28980451752127c1c283510af24b82048c09100e2019c0db803900062ec45d98bb50d5a2eb42f1806b02322ebc08d811d2c463d3c968411d976a0b5c1798b6b1792188c174948282372ec42b482a482331ab42f18441037e13acaed87bb0b0e2802075c4b71141024601c915280e32ec45da803900e22e648a980391766000c5d685130eae49cc40b407180724b64035915300e21d4405280f902e22ed41398d1917920bac03d8ed91e260a34746407180722ecc03592d902e22ed41398b392a12029422f8d19179201ec7824039807201c45cc83eb04c100e60018bad00e22e6422e9219167217a408e8309045a1b0c139825317620f945d48039013215a405281e901222ed43fe8bc925e20d7403386210da5024613984b90bb2365c033829f175d01c60388461000607ec1bb86c3094203ec06e8067069e09cc68c82a880e309cc1718bb500062eb4052808117520f9c5d8809100e22bf2048c091167209cc1718003175a02940408ba907ce1ff45d88045176a4b642a68e6b04e60b8c96c8003175a02045d48581008a07a45da86c300d603ac12f834f0b021aa42f583771b123f84af990e081d74b542c0861d01d60d4433f806303f903ae08b926d0f7a1f043e288070f2a1c4c1c1813d084e10ac327409186ee09cc0018bad014a02045d482e30d8617c40488afd054e160415192d503aa4f0c90c85b70592064c8e384c30919024613982e300062eb405280811752) (ReplayFast.packedGroup 6 0x415408e817d06ea0aac0ac923f291220ca08ec2e300f600145bd8cf6805b01ac052806701f2000c62e8949023a0dec5c8802c82db01ac033800302da04741ca8c17170e1adc24d952482db000c052806720ba545460740f5831a072c0db8881036901f607a816d210a05b45538bb31782129407a8b7303460b540fc8bcb096a01f40ed851d01f228dc8f6851f1749076e5538bb3178212945e582d500fa070ca8b93a905123b520e1d1ed002105b616a80dd146e07a425c80f516e62f045e58bb30946188c0d186af01660b5403f82e10a360f245dc833b07ca2e9207ac0f502da528456881a305aa2ecc25c8aa700fa34642a784b51e1612945e040f5976618e416a81a3179602cc96c807f038612dc925830301e9070e0d18bcb0d5e0b5455382c7032712a40c3c5770ffe20ac91e40f5896e3c2c2518bc081b727fc50c8b6681af04ec03d818c808f011c7b340c1a0e61b64035401380be004c12782070d3e3ea205fc4f5017d01c6021807b00e1027e13782af046101c64fc854d0331010e1ec854d0395008e2568313013a00d456a8bc105ca4d6200fc00507a2007c52280dd157200a45d386b700460fbcadc403d802621b2011c029023e008c0148ba707a20014235877110261adc00f8a45002223fc5f6814b08c257245fb402380522e9c1e8800508d61dd437d87710eb61efc35b801f148a037455c891300222f6447f80490e0a01f448c8bed004650cc1e281c30126025401f803d169d010604a80010da100f699e85e925e614043c6820f01b610d2014c01f148a037455c83d1000a093c585909724fe2e0200fc029212e00a400f813323260f3c9c84029803e0f440f48133000a2e040208ab9007a2e9c9c882db0a0a1dc43ba870d17d204bc07c8bed022e00a4abb4041ac5a2e0400f813307a200145d3919327221adc2f89061039a574c02182a728921dbc0ed88630e760104126404387a201fc5ec404183de027a00fc01f07a2001401e8ba70d6e0a8201ec24f00822c2a00fc01f007a2e9c020c3d1012e46a417682f9008500f600f8315006708fc0e6401f87a200140388ba708d61dc43ad87bf0d6e00f40208913003e2fdc0198057061a114c5f68be901ea035c06082a5041d035e5f48bed267a2d3c0c98f89098610747c6401f87a200140388ba70d6e35e42878187054a0f440028071174e11ac3b8875b0f7e1adc01e804112262444019830d01ae31dc10788812662007a06bc0d501ae50bc99c801e854b01cc04983c4830f00141e88071174e11ac3b7873b161630f45f08581015e05c41e8824d126e084c03d823480531c740aa818700510a860f5831f0ee21c344499342853f037460f8003014a081408a82af07ca300c2a38351071e114460a888100d505ce8048172848b4024122429da01212fa113d009044d0a5e804845682534024094409da0120272143d009097909de804832084e740242484175a01205d20bbd00902ed09be8048c5884c3402423f425da0120ec2061d0090185096e804842e84af40242404253a0123222128d009124508c68048bc883fb40245b841f7a012249a0f7d0091001079e804843c83af402459841cda01209820e5d0090829072680483fe838b402454a41c1a012288a0dfd009172506ee8048a568373402453541b7a0120e5a0dad009072506c68048344834740245e34199a01227d20cad00916490636804831083074024187417fa0120bda0bed00905e105ee8048af682df402453c416ba0122a220abd00914cd05368048a34828b402456c413da0122b8209dd00915bd04de80481a2825b4024588411da012306a08dd009170904668048a6c822b402460e4113a0122e52087d009164d042e8048c3a820f402456d41038ce646a48049561096a32fc980824d04c103f67d2835681f707d497a40f390ae0a82078c25100f62aa2048c0230dca03cc04840e79cde0c02072c15516dd02fe0bd86471b4902d68459079229642a2054d66d1e1500fe0fd803e81373464780409180421b9a040c2af03d654140408fff077d020615781eb2a0a1dc4386904101022f8425c8aad0122070c9378bda812341040408be109722ab435b889e81030244173854d2082240c48081eb0d6e0a6444f8495155a07d4040409185ce15340f586b703861a1405a923681030b9c2a682af03d654143b987fb0ede201c3ba86fb0d6e0c1406380bd2ad64d0c68d85110a1e01e40398565026a170c18681130e5101c61278b0a808707a455c8b8100f60c1c0aa82bf0067045c08a801f97da04bc5a740178a32408c0278133050a002c7cb8ff7069a008c017834120d21b8c664400f801e137470f400f89a6003c71692d9006638bc7148425067218f400f8dcb061609bc3c087d709663f5c0bf80170091007e007801f1c5900ce019828f01020122019c0710066003c1668e2c806738ac2798dcb1a961e043eb8339092a0c2c0078e2d051e01247eb863d2796009a00bc2890015003e19c8df51c5614041018e1f09ee0ca400b8f4f25660c0c71183b30a4200cc406877b0f0a1f8438380431c5e169c2d28e091c4a0ecc40687850e0e1dec8ad8049001e381caef40439e9e012414582850016382406a822f020637f40b8808c8067012402b842b0842109c7178e251c52063401940179b96005c0488049051208cc00540179c3e))) (q (q (ReplayFast.packedGroup 6 0x2a625180a8815b58b4a248377010e1acc2ff854f008601fc68f873501a600d425183c91ede441c19e91f0806b010c01a83fb145d02860e685ff25aa0f94109811f0476144c39d87f7059d0066b168087039a4b1404786230bfe153c02180a10b020f940638a29003202b495b40a1818204da020c0872c5a0734962808f0c460c1c2a7804300fe02c402080a101ca144c06382c514590396359854f008601fc514804d21d1031e0218513058a0b3c0ae8a31194e1fe2050c5ff004a144c05082ce8083153c043962d258a0c1c0478623016217fc02083e5057101061bb854f010e58b49628307011e188c05883e5008102c635980430ad20fec058835c8083188c359804300fe28b44388873142607b495b8f7f054a2b942f28ef304ca0102060c377010e58b496c92c5011e1acc2a7804300fe05c48138ec9001e0f9468f873520ae01242518701012a00c4946927d1459023e2a78043147207b444b80c714b6144c1f2801e810f023c021808701ca0b5c2a7807f000e28e40f686b7246d023e021808701ca0b5c060808701ca1abc16b854f008601fc2aa80eb011e28cc5178a31093a16cc1fa882b12161bec0de81b3017903ae36181f5039a12dc7a0845d026e160405783a7128a11c489d83a3053a17544a340e5849e0bf417780230535021e8d48086818328dc0f680c08197128c848408f8a9e010c0f6932306ce2972043c54f008601fc04780c301fe4b642aa8a6514c6021c962943901d6103c53483f5092e441c77e84c303420d3c880408781fe4b6404340c3800e29ba047c043011e28dc0f682e701830d9c530408f8c7a4b642a7804300fe023c043ced9039a1b0c2aa80c10af217c4a248355010e11a2060c1f5089e326409880c8811f18f496c81cd0a9e010c03f82e7258a15e4a1c86c30aaa218c5178a3101d6335c2518a3307ea441c77e84c3069e0b0488040438182001c1ec808f06560294254804305d6072c16e81f10531030600383d9011e0cac05284a91a32010c96c808305d63b64176824f050d023e06191a9014a10a400383d905ba0b9c060808f07c1030e17983e105f20b5c05284290183001c1ec8623039a0b740e5854f094615b47ab82130ac615a496683da811f023c25180a4811f023c2aa80c3039a023c36181f506c203040ce84b72486450c9a485392426092c50540c1839615341fa80c0811f072c2a680c305ba0d642e3808f0af210e2061c2e705b903060e586af04f20b72058c5e51419026e1278a0880db0f940038fb323ba446c228838d219a18fc20c8297221d01562f19440805b086c11c40238046130c1ce4023a1aa0d34365820123521554094824f0ab20a2c309894710fe23846b385eb1db612bc1d18cd6802300f42ba400980460044004400780460024003801189ae00440b34007800e0a2401140078012008c25a86bd000e47849af86290cf1005e9de802f1e89001e003802d000e00240119013098612e41a7828f073a030445c8c5c800f002401184b5099212e465f8017000e0044086402d8012008c80984c3069e3c02011c0090986052c00484c909864c5c011834f096a125425c802d00da36cc035805501fe0a44138845b0b2a10a451089f3145e43cc530406daa22458c5e8897b081d00b600484c3262e008c1a784b5092a01b46d980572a220a4416b867505ea3964016809b11ae195c207409b8a9e07da036c00909864c5c02a80ff0a110156004806b098612e468f844b1d0e00fe04e89f3047a28ba011c34f00aa22dc01184b90012130c3378103007d01560118009020619bc26184c9097204dc07682551be2052401fc09b00b5008e1a780090ce6146401184b9020619bc68c8b6480474c5c25c8054802f002408195610b16032a004c023007e002435e867d0c56039403680c3256a16bc8d480ff097234640ac81fb02a6070c0d582b5023e06241d080b102d2005a0acc4b91a32008c01f800901ca030c2e092b50b5e46a407f815908ca3d440b6415981ca04dc011803f0d7a19f41b4885881cb030c011803f00121af433e88590bae170495a92b91fb216bc8d480ff09720f948f38d1902c605b4228844c8187008c01f80090d7a175c1a6838709a102c677a81fc80db008c07f86bd23361014aac403f8786140c011825b235203fc01f8209016217f485f84d9039900fe12d8137039a42fc27e824c80470bec01f81cd004604dc28180af04b9008e01f84b91a3201b41a586610ce214f416b86bd07ca08b48f382090a0611f467881dd09aa0bd40ef815900460394035402380fe008c04e80c302e5056618980e585122382011c07f004615a410c80c30069008e0f8958100462a84551849710bd008e072802301322edc061c4a510bd008e0f885e11e921acc252802280db00fc223834d217e12e468c86bd099e0744a0b867104ee4dd419882750512145a01fc28b00da070c06186bd02a612e433b8d9702b2364c03584db038647b401f86bd02a656e40af827b05f60622061d1ed069901b61a781b703461af425c82fb05ea3464114806d025e0a2c8f9941302b201ac41291c7018506de0d184b905f60a3413f91f3054634ac03641a38972068c68c834f0615068e02d8289009101b668c81890dfa07dc50884ab094a01b20acc6771b26238208ec30b089100b625c81f100ce01ac001802d11ae) (ReplayFast.packedGroup 6 0x3a745ae8ee5005e09141ea8475012a3c44147860f04be14342d68537027213b427d828504223aca04ac4f70c920edc74582831d66169c14a85cb0dc2082a025c00901c100360e6824b047e02ec004909d0096003c006823309de373c6e28501048a0f544b580951bbe192405b83b71b920a0c6e140959b8a373c007828f0c1e097c6e185ad0a6e13b41b482851b92035414a8ff5041a141c39885b90ea6354c6ea400d801e00246ee8e4d09e609141ea896b001a39e4147860f04be3cfc2d6853702f213b41b482851c32035431a8fb5012a10842dc8e64801b002472684f31bf202dc70c82831e7e05e48ac842b1f6a1dec0069478816f053c1b282950eba0b9c159404b839a092c11f80bb0012427407f837f048a0f2c1ea80c11dce40dc7d190ad004200bc28093bd05a21cc40678753018640ac866804b0506401c1b285a7052a0b84135404b801240dc148804b1e7e16f409c80b70001030e0678009051e042420f8f3e81830dfc11984ef16ba3a5c76e8203005e14049de832d0a421ccc8a3914f09be1b743f485150a9e15341cc846701823ba4147860f0c1a3a0409c82110b6e3aba060c3650b4a3abca888ede8177002484e800b009e42a449d837f1f224ef4122873307960f5436e916520c502d6047809b01630d340048c472a7608cc7b1408f839a018c04780afa5820292047c1cd00c6023c945809388a60182047c303011e0732031c007069a018a01cc1fb0071018e057809b0012018c13790a880c7024c031828903f6051a049c0630126052c057809b069a0a24a9d40938986018c0a181230162024c004826f072a34647468ec91e160624213834d1dcd02c606e8062815f018c049800701ba0b1a031c093013602bc00380630162011416a82e706ad02c651b82e714dd018e031804f0012018c04d80af04c2001c05d837d016902be003826f001e018c0058093058e04dc04d80091bf239d405680af051e39e427882831c320d341b28295213a0b9c7e48b40815f00240d78001098627ea056c1cd25164b5203ec63b05bd018e09b8093039a4b5405892e1043e084c2c080af00c60b5c060807d0002001c0f580ac81834b54970821f0b0202bc1f18063075902b617980ac816302c400782610136002400380bb069a51d205dc54d04e601141ab40b1816209f47e440b186a20b5c049809b0872380c21c81f7039a02c405d8045146e1adc0f695ad063a0ae43b792d50e7634ba05ec12f00c2017c13e80f2816310e40fb81cd0de61bd43d3873b283208d429182b8815b0f8c1ca83ad04de01f411d923502e900661a892d703ee036c21c80190571024e127962d0126065406b813b031a079404b929d0de6016484b81be812758b404991a905ae425c2a6800704a202b441b836314f600fc58940ad8ffe1fdc40380ad24460ccc2538a7a815b2a5c1f8807b094e460a049c0070216425c049409b800a001c00f809b00461b2c056831b16fe093c9118b08815b026c0118371000e007c0f78005156e00fc5eb409b839a001c00f809b05ae24dc173906102c207d45d2943912961554361886309c208ac6b38061114a0a3c94588768137001c0f780090136002c0278f9b014213cc1a6906c81370014003801f0d5e07bc04d8371174a013420592368137026c00381ef00120a241458617069a118481580a9015a04e400040ad80123e3c050905a8137001c0f78009001e39d46fc82890516026a054c0091bde3dcc0508f1a814b081c30d40a1839a08fc2809404813700240f78def1cf223dc3f6878311de0d34726409580123e9c88e9057218a3d74738409396522b8c5cb927f06ad023e33f8136810f10e415c81f71186036a025d0b71c9a43247a682c3219901067548f5a8013002496c403588f210ec0c840198d5e153493e4001814a010c000807f000e4b6408c8553003206e43568035033234640f284a924b6062c1758ed90382055c04e89050b8e20a4789873d0502085c72e4035ac5a000400c81b9000e04642a9804302ee05347bf82e70ede201ca4b809c8033000400381190aa6010c03f8023039a05dc0a68f7f05ce1dd43b786fb0e764b1c11d85230375000602180190a9e00d400089eb007e001c51c403f8d5e12a41758186800300042a780191a32010c03f800700464b644fb96370186079435782eb266a0bb476c40358a9e0064021807f062a1adc003849303da48da000c0070a9e00d418a80191a32010c03f92d909263b640008300806b00d400386b30086006401f89f90b9e026a01fd527000e4b64021801900fe346405440358032010c4f580071472124c2bb882b120a00fa00cc04300fe153c04386b32c5a00640038001147200d4514851300820b3a01ac04300fe153c043962d0032001c0008a390d6600d4a0d8041945e1fdc40387ff0f4a128c2e395db078e28cc1c88708806b010c03f854f010e58b400c8007000215a41f28a2c80030adc0e6823f0d6617fc02180350ee61fec2c8858f0aca144c0004035ab5e139423582d7005b429406d400183da1dd43b786fb0e7602ec05e80010126025402586e30e6e00b200cc0072c5a021c02192c5011e006450d81ed06ce288200cc0872c5a4b64962808f0c4617fc2a7804300fe010400c80a1015a032c01a40ad808601fc2a7962d010e4b64962808f014204dc2ff80ad006a)) (q (ReplayFast.packedGroup 6 0x2c01c802100260ddc11f8019002e0e347ca4019804a013c0058039002203fc0998139003212aa01cc013047e002476c8e95277a155c766838d1da500d60048e428033010428c4011806a006401a8041002611cc0088063009e00e428c4041824e03dc11080aa8073002c012801306ee08fc00484590272005c01c8f9a806b0044012801306ee002401a828b04fa415425581f701b61534136403580220094009803520aa117443a828510622a3400589e7000100e60388e94806b002425581f701b6018c2a68ed8802300b40128013116e118c22f81fb051e0a240088d09151a3b4c6f98394805b004c3518541000e00b4125857b0b0209d401a920f08be4a1c0908037869e43b201ac1f10956021a016c24b004e009668c81f5004a004c22f84512516186c064822104ea3942012c057069e009414280af005a021407994491e4500b6009838f06a2093c7a7814b00de07dc21c802b011a07c496a9267057100ae004802a804b093c7a7814b0012185c0128d190057000401589fa804b004c1c785f9049e51249458256803309f40174013869a004c127800d004a0064016828b1e9e015c2ff8e47017a347c062402d8026015c00c827d049e0064009800d0bfe0024144828b029600bc27f84e9005612aa00cc0190026093c00685ff004a02c40168513069a391c7a7828502963f240fb8056805b00941278013003202c400685ff00123d3c142814b069a391c7b18fc906063bfc5088056805707dc25c854d01b500660098057002600346f9800909fe08cc2748f4f008e093c0128019069a42f200ccf4f029608bc2ff86490c023f7c734808d027212e401692c4802700ac00980dd0032004c0d2819b05fe093c13e802f08660a2c0cf834b001a17fc0128035006e229401c824910b6119201cc01925aa01846c7843701dd00de0048d8904b200dc1e6864701b500d6053805f040e095c01a91fa802700649d4800700250066261804b00560064020834d049e0a2c012800d0a2609240048137000e00e4000804d06fa01140c1817d1fba5082026ce4d1c9e392429386470229012e012800d0082144c1a68019049200ac127800906fe130c293800302fa00e48208000808300ac145834d05120024261848b019900e600380dd03f6039a017c12703fe088495f4019869a009c01280092142018496a824f001a17fc0039287003100ae1278025001a17fc004802b25aa0d3401790a7000e427400c928700c100be012824f00560d34006802f0a264b542ff80410072002c03b804b25ae018494381f680830094015834d001a00bc28992d5049e009400685ff001251d46c492d703ee1a6c121808a807308bc012800d005e144c1a6802b25aa093c2ff83fd0986132c96b806102a6001c02981f7001d00be1a6802b25aa093c012800d0bfe013c017822f07fa3f0426184cb00c2054c01c402f8056013c017834d25aa093c012800d0bfe002482d8f4f1b12018421f84cd028e00e60038018805f00240204025849e00342ff802500ae00e400685ff004a001411f8007098613340f7801f009a01741738319020a1dc43479615005d0136003801f03de003400286b3025623945cd804d013215a493e933311864bbc3fc87ff08da01cc03c870d0f7e204c37d80dd22d628a4018807d0102045c99c8055065e04fa040c07900e60024a30819719ce044409a813e80fb00247d58e5b28c1017600680052b8235e4a18846b0086037418b4039801a17fc0128009000e07bc01c905a805f00142b4800d0bfe00940178039000a00341138081173500e60048f8f047e4b54945834d001e3b247819036805f001c0f7800901ba12c41498ec8805700342ff802b005e093c012402f805e08fc44e8039069a02ea01cc24f005e22743ee8007151a087442980388097013c1bf834d203500ae015824f005e092411f8009000e03740fd931d011a0784429821d151a409c05d81ee8057093c0178249047e47a4702834d000e00ac0048161009500ae01580ba80a7000402281b505ce060a017c00d0bfe0024003824f00a6047c0f79027251600ba029c24f001a014c027800b0a260dfc0008045036a0abc26e901a80a7001c127800d0bfe014c03e909b01b60b8402e407d801a17fc003824f00a6018c0fa8249043a4c84428846480c72a348528efa80a7093c125834d000e00342ff83cd0056130c2658f4f011a02b4666962301f64b5c03e404b83de409a017c007049200342ff9061126e058410e8e9903ea47240c78464801b0d34017800d039a018c025828b10fe0292025c00d00c6012c1458616809700bc0e6800d00c6026c004804b00a60924125808f1bca36246e88fa11bca133426186c30aaa09f450582590516049447080bf006d023e01781cd00a6092c124804b001a018c004824507aa133426186c30aaa5984505890d00d5014e01781cd00c6026c00480932141012e144800c805f008c031402b80124db2006c0630046018c04d8009039a023c05a834d213a024c0e6823f0176002484e824b001a012c04a8f0f28ea43247d58245005e0f2c1ea847521f6014c05b912301820a0c79f8179027200aa060d1230522405440582952216082c071843708221ccc23386dd073502de0048fab005e0a3c307825f1e7e16b429b813909da13ec14282112029025602580090466) (q (ReplayFast.packedGroup 6 0x425c0088513109e09f4145800f1cea385c6f68e770a9e231472540118306044c09e8097003a02e2005c56b059627e404b887a800b000c00a800d003e46a417c82d70d96080484b800b0516213c13e80050026000c0068009212e153400b85132246171c0084017a44615ac98483e88023002482d8fab1ee6040480a40058022488c0028001008a06c2009c005000201140e4862302aa050404e4011868627a40228a8e8017000c00a800d003e46a43658201212e008c005884f04fa0a2c0078465025e004400088ab0139004600680090a9a488c70c8e751bf20a540eb400b80060054006801f23520be43658201212e008c427828b001e002c00082ad213605aa005c0090a9a488c0f989e8800700c400181330066001c0fd80dd007a21940a59287051200b47a7802727ea004c01b802f151a004400d40038066008402b80130066008422380070056000c012801125a2000400b834f001627ec147803907ca13fc0fb80db14220b9c00c402b805600c402b402b802608b4001803320aa11741478025000227ec94785948037137401540118022006a012c025003500e6020801a8043008400d402f9a12006a016c221003500ae007804f204e427c80d84890059000e00181cd04fa00bc14582890c2e052c0128001007200ac02b40399d0e12ac02b4035808a060a018c0030025007e127801a803b0164379401b839a425c003801f003600c41ce801d006900c606e8000803b005400686230002115400e85c7007200c40b74039801a171c0aa8181094e209c41588130e3a577401c817e806b0224504401f806a008c0038b2907ba043c01d8aed055a1f4400f801500ad00ee0118133025e00ec00a8464807700d400383dd0d96566c53e807b2352002408792e91e0a153c58a40358036008c01a817f032a07a4356812d00fe154c99b962d02dd00d600d88110c4600d4011800d002a505c24a83e516323d5a01ac54d006a007201cc36f0eae0ef201ac6af0036188c2e38711073a58b4018c811066a00544148a730ff6144c167401b803629c4b1680348037101c0bd800715f2006c0188aee8037001c57c817b080e204400d8af2806b001c57c801d080e2bbc0f6817b15e60b9c1b34031a5022bca016c4ef0309009e1bb91a90027004c0e640218006004a00dc6af0a96064a00ccbcb01662f145dc86af04c5005e04f800080170024027800b006a3b62001c45f002a073411f8009004a000c00d8017000e0044007804900420064119894309862532010c00906ee3b1c7498ec91d9613c472a854f00b5005e003801b002a0a2c00b8a8d039a00440128009214e087c124802d0006117487185db18de23440b284c503aa00ec1c4811c800700540e68025000600540e6802500120a240038011214e092422f84cd1a41005e00c81cd004a005c75c401b802a07340128002802b58b468c91a9212e001cb16828b05ae117c1008023002a093c228801b0426088c1dd81d9044a545c5e88021046a1cfc39c871d2322009c018834f067d00c60e9809c804f0b2c02183b5034e091c799402181fa00840c182cb04ce0f741f683b5034e15ac23d402180f6008456e401b871a006a010ca7d027a181c54c401b800e58b48d4845f00460054004827d0512000400d826901d22d6c02d8c1f055a012200dd1a904fa117c100845100361a8c29883d705460eac23b806500a1006eb16824f002a008c8d4828905161b2c1008451000e00241f28027095e36cc61c82530896353a00ac01b049e58b4011845f00422b544f983b9013a005400e402188be008c127962d004246a417689e9152e29c41a181c5002b1ab42b5809703d20052010c8110d96008c127962d23520a2c0108031244629ea018c54d0b8e01b2010c623056e117c01184512c5a066409d8145036205bc2e3811703d208541bc815102b6041c11280671a3201fc755401b849e0bac011845f0036008404e800101f246a4176803102aa0364311821502820652018c023037e1ab42e3870b02350086018845f0036008cb1680090d5e1534010807b007e496c03591a905da0a2c68c8b870b8e3c4a018c4a7057900868d48023049e00841b181c705da0fc2010d1a9049e008400e81c7212e0ea2010c0430b8e03e4243401b83ca078c02140158bc2019a001d62d039a004c1bb80070012130c2968001003607d4228834f0042000c14f806b107e00548158031122e0abc573804104de02a2018c00901a20902010c34f2c5a073400981f5001209a41f29195035a0a240d4401bac5a073422e8012803307340098019004201ec00d40218032073400980470037117c02140198072020c03a807b039a004c00c800f06ee0084025809d0802117422884ad073e045c0e7801b00620242025c13301f2012414782892a8a13740514021807201ec00c81cd002600841d740398072011e03f8066807300640e6801307720086003845d08a2110c010834905960c9c03482d2804304cc07a844301f2008416a80f105b2079c996402181f2205400d811704cd00660e680070021005e012801306ee08fc004804f001600e401080471f36006400b40478016009402780390042004c1bb823f09de011c0258f030142005c06f828f227d012e0238025009e002c01c80131f2200641e084ef00160ddc0c28f9307163e52023c04f004a) (ReplayFast.packedGroup 2 0xc1ce80030112000c00a801f000e00140148009001600d4000400b8006001c84b80290022085400691a905f20b5c2b586b30a26002c00782368023289c02283ec801f153c93f82048013000c0038015000a00a40068009003e46a417c86cb0402)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32214 : (runProg 6 (evenMask 217) (s32214,get4 s32214 0) p32214).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 27] [30] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6285 := (m.poolC false [18, 53] [30] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6401 := (m.poolC false [24, 27] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 40] [30] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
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
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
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
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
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
  intro h22 h44 h82 h84 h86 h88 h90 h102 h104 h106 h112
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s32214 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3832,(R Z7592 u44 44),(R u1 Z3 1)⟩,⟨(R u112 (R u79 Z794 79) 112),Z4956,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z2099,(R Z5794 u102 102),Z2099,Z2099⟩,⟨Z3086,(R Z6783 u68 68),Z3086,Z3086⟩⟩,⟨⟨Z265,Z4120,(R Z7718 u44 44),Z265⟩,⟨(R u90 Z1321 90),Z5116,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2330,(R Z6054 u92 92),Z2330,Z2330⟩,⟨Z3229,Z6891,Z3229,Z3229⟩⟩,⟨⟨(R Z483 u26 26),Z4557,(R Z7835 u44 44),(R Z483 u26 26)⟩,⟨(R Z1550 u86 86),(R Z5464 u102 102),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2598 49),Z6343,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3413,(R Z7027 u44 44),Z3413,Z3413⟩⟩,⟨⟨Z692,Z4767,Z692,Z692⟩,⟨(R (R Z1839 u40 40) u44 44),Z5671,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u127 Z2852 127),(R Z6619 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3637,(R (R Z7320 u83 83) u92 92),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R (R Z7638 u44 44) u92 92),(R u1 Z36 1)⟩,⟨Z1065,(R Z4995 u106 106),Z1065,Z1065⟩,⟨Z2145,(R Z5818 u106 106),Z2145,Z2145⟩,⟨(R u63 Z3127 63),(R (R Z6820 u68 68) u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4320,Z7739,(R u79 Z328 79)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5141 u106 106),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2358,Z6095,Z2358,Z2358⟩,⟨(R u127 Z3256 127),Z6933,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4616 u102 102),Z7851,(R u79 Z543 79)⟩,⟨(R u88 Z1646 88),(R Z5492 u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2706 49),(R (R Z6474 u44 44) u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3460,Z7071,Z3460,Z3460⟩⟩,⟨⟨Z715,(R Z4842 u106 106),Z715,Z715⟩,⟨Z1897,Z5712,Z1897,Z1897⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6682 u44 44),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3672,(R (R Z7359 u83 83) u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z152,Z3950,(R Z7658 u92 92),Z152⟩,⟨Z1141,Z5018,Z1141,Z1141⟩,⟨Z2229,(R Z5955 u68 68),Z2229,Z2229⟩,⟨Z3183,(R Z6838 u68 68),Z3183,Z3183⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4432,(R Z7762 u44 44),(R (R Z379 u24 24) u40 40)⟩,⟨Z1471,(R Z5160 u102 102),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6151 u44 44),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3295 127),(R Z6976 u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4692,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1733,Z5606,Z1733,Z1733⟩,⟨Z2756,(R Z6521 u116 116),Z2756,Z2756⟩,⟨Z3534,Z7128,Z3534,Z3534⟩⟩,⟨⟨(R u15 Z734 15),Z4867,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1943,(R Z5736 u106 106),Z1943,Z1943⟩,⟨Z2965,Z6711,Z2965,Z2965⟩,⟨Z3721,(R (R Z7431 u92 92) u116 116),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4048,Z7688,(R u65 Z227 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5040 u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u112 Z2287 112),(R Z6007 u68 68),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3212,(R Z6870 u68 68),Z3212,Z3212⟩⟩,⟨⟨(R u65 Z440 65),Z4504,Z7793,(R u65 Z440 65)⟩,⟨(R u22 Z1509 22),Z5191,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2530 113),(R (R Z6275 u44 44) u83 83),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3328,(R Z6996 u44 44),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z647 79),Z4745,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1789,(R Z5636 u106 106),Z1789,Z1789⟩,⟨(R (R (R Z2805 u86 86) u102 102) u114 114),Z6566,(R (R (R Z2805 u86 86) u102 102) u114 114),(R (R (R Z2805 u86 86) u102 102) u114 114)⟩,⟨Z3591,(R Z7160 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4901,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z2015,Z5767,Z2015,Z2015⟩,⟨(R u63 Z3023 63),(R (R Z6736 u68 68) u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3765,(R Z7481 u44 44),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3848,Z7596,(R u1 Z7 1)⟩,⟨Z937,Z4965,Z937,Z937⟩,⟨Z2108,(R (R Z5799 u102 102) u106 106),Z2108,Z2108⟩,⟨(R Z3096 u44 44),(R (R Z6806 u68 68) u92 92),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),Z4148,(R (R Z7724 u44 44) u116 116),(R (R Z295 u66 66) u102 102)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z5124,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2341,Z6062,Z2341,Z2341⟩,⟨(R u63 Z3235 63),Z6897,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4568,Z7839,(R u90 Z491 90)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5471,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2632 113),(R Z6430 u44 44),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3432,(R Z7031 u116 116),Z3432,Z3432⟩⟩,⟨⟨Z696,Z4807,Z696,Z696⟩,⟨Z1846,(R Z5679 u102 102),Z1846,Z1846⟩,⟨Z2870,(R Z6654 u44 44),Z2870,Z2870⟩,⟨Z3644,(R (R Z7337 u83 83) u92 92),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3877,(R Z7642 u92 92),(R u1 Z42 1)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5002,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2155,Z5823,Z2155,Z2155⟩,⟨(R u127 Z3151 127),(R (R Z6825 u68 68) u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4336 u102 102),Z7744,(R u79 Z341 79)⟩,⟨Z1400,Z5147,Z1400,Z1400⟩,⟨Z2368,(R Z6107 u83 83),Z2368,Z2368⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z6943 u116 116),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4632,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5508,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2727 113),(R (R Z6483 u92 92) u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3465,(R Z7110 u92 92),Z3465,Z3465⟩⟩,⟨⟨Z719,Z4849,Z719,Z719⟩,⟨(R Z1919 u102 102),(R Z5717 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2930 49),(R Z6687 u44 44),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3682,(R Z7394 u83 83),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4000,(R (R Z7673 u44 44) u92 92),(R Z164 u20 20)⟩,⟨(R u88 Z1158 88),(R (R Z5022 u102 102) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2237 u111 111),(R (R Z5967 u68 68) u83 83),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3195,(R Z6844 u68 68),Z3195,Z3195⟩⟩,⟨⟨(R u88 Z393 88),Z4448,(R Z7766 u116 116),(R u88 Z393 88)⟩,⟨Z1491,(R Z5165 u106 106),Z1491,Z1491⟩,⟨(R u112 (R u104 Z2495 104) 112),Z6162,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨(R u127 Z3299 127),(R Z6980 u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z614 u92 92),Z4724,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1737,(R Z5610 u106 106),Z1737,Z1737⟩,⟨(R u22 Z2766 22),Z6527,(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3540,Z7133,Z3540,Z3540⟩⟩,⟨⟨(R u15 Z739 15),(R Z4873 u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1950 u40 40),Z5751,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2979,(R Z6718 u68 68),Z2979,Z2979⟩,⟨Z3735,(R Z7439 u44 44),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4076,Z7693,(R u65 Z238 65)⟩,⟨(R Z1256 u26 26),Z5050,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2300,(R Z6015 u68 68),Z2300,Z2300⟩,⟨Z3217,(R (R (R Z6875 u44 44) u68 68) u116 116),Z3217,Z3217⟩⟩,⟨⟨(R u65 Z449 65),Z4516,Z7804,(R u65 Z449 65)⟩,⟨Z1516,(R Z5434 u102 102),Z1516,Z1516⟩,⟨(R u113 Z2535 113),(R Z6286 u83 83),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3357,Z7000,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z658 79),Z4750,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1808,Z5653,Z1808,Z1808⟩,⟨(R u63 Z2814 63),Z6579,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3596,(R Z7165 u44 44),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z763 15),Z4909,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u112 (R u104 Z2065 104) 112),(R Z5773 u106 106),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨(R u63 Z3037 63),(R Z6742 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3793,(R Z7567 u92 92),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R (R Z7624 u44 44) u116 116),(R u1 Z18 1)⟩,⟨(R Z941 u20 20),(R Z4982 u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2131 u106 106),(R Z5804 u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3118 u116 116),(R Z6812 u68 68),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z300,(R Z4156 u102 102),Z7728,Z300⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z5129 u102 102),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R Z2345 u111 111),Z6078,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3244 63),(R Z6917 u83 83),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4585,(R (R Z7843 u44 44) u116 116),(R u15 Z513 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5478 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2658,(R Z6450 u92 92),Z2658,Z2658⟩,⟨Z3437,(R Z7035 u116 116),Z3437,Z3437⟩⟩,⟨⟨Z705,Z4827,Z705,Z705⟩,⟨Z1871,Z5700,Z1871,Z1871⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6663 u116 116),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3652,(R Z7343 u83 83),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R (R Z7647 u44 44) u92 92),(R u1 Z92 1)⟩,⟨(R u22 Z1086 22),Z5006,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2212 u44 44),(R Z5844 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3162 127),(R Z6829 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z349,Z4352,(R Z7754 u44 44),Z349⟩,⟨(R (R Z1415 u20 20) u26 26),Z5151,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R Z2372 u48 48),Z6126,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u63 Z3268 63),(R Z6966 u44 44),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z562,(R Z4652 u106 106),Z562,Z562⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5595,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2738 113),(R Z6491 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3503,(R Z7116 u92 92),Z3503,Z3503⟩⟩,⟨⟨Z723,Z4856,Z723,Z723⟩,⟨Z1929,(R Z5722 u102 102),Z1929,Z1929⟩,⟨(R u113 Z2946 113),Z6695,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3688,Z7413,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4016 u102 102),(R (R Z7680 u44 44) u92 92),(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5027 u102 102),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u112 Z2273 112),(R (R Z5981 u68 68) u92 92),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3199,(R Z6848 u68 68),Z3199,Z3199⟩⟩,⟨⟨(R u1 Z408 1),Z4468,(R Z7782 u44 44),(R u1 Z408 1)⟩,⟨Z1496,(R Z5173 u106 106),Z1496,Z1496⟩,⟨(R u49 Z2509 49),(R Z6242 u83 83),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3319,Z6986,Z3319,Z3319⟩⟩,⟨⟨Z618,Z4736,Z618,Z618⟩,⟨Z1765,(R Z5617 u102 102),Z1765,Z1765⟩,⟨(R u22 Z2772 22),Z6539,(R u22 Z2772 22),(R u22 Z2772 22)⟩,⟨Z3555,Z7139,Z3555,Z3555⟩⟩,⟨⟨(R u79 Z744 79),(R Z4883 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2001 u40 40),(R Z5755 u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2990 u26 26),(R Z6722 u68 68),(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3741,(R Z7448 u44 44),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z249,Z4089,Z7699,Z249⟩,⟨(R u90 Z1262 90),Z5090,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2313,(R Z6023 u68 68),Z2313,Z2313⟩,⟨Z3221,(R Z6879 u68 68),Z3221,Z3221⟩⟩,⟨⟨Z459,Z4524,(R Z7810 u44 44),Z459⟩,⟨Z1530,Z5444,Z1530,Z1530⟩,⟨(R u49 Z2543 49),Z6310,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3380,(R Z7011 u44 44),Z3380,Z3380⟩⟩,⟨⟨Z671,Z4758,Z671,Z671⟩,⟨Z1814,Z5660,Z1814,Z1814⟩,⟨Z2829,(R Z6591 u116 116),Z2829,Z2829⟩,⟨Z3616,Z7169,Z3616,Z3616⟩⟩,⟨⟨(R u79 Z786 79),Z4913,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5781,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u127 Z3051 127),(R Z6747 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3820,(R (R Z7575 u92 92) u116 116),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3863,Z7632,(R u65 Z28 65)⟩,⟨(R u22 Z1027 22),Z4990,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2141,(R Z5810 u102 102),Z2141,Z2141⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z6816 u68 68),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z309 15),Z4172,Z7735,(R u15 Z309 15)⟩,⟨Z1355,Z5137,Z1355,Z1355⟩,⟨Z2354,Z6086,Z2354,Z2354⟩,⟨(R u127 Z3250 127),(R (R Z6927 u44 44) u83 83),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4596 u102 102) u106 106),(R (R Z7847 u44 44) u116 116),(R u15 Z524 15)⟩,⟨(R Z1628 u24 24),Z5486,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2671 u20 20),(R Z6458 u92 92),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3454,(R Z7058 u83 83),Z3454,Z3454⟩⟩,⟨⟨Z710,Z4836,Z710,Z710⟩,⟨Z1892,(R Z5708 u102 102),Z1892,Z1892⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6674 u44 44),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3663,(R (R Z7350 u83 83) u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3885,(R Z7651 u92 92),(R u65 Z129 65)⟩,⟨(R (R u22 (R Z1099 u18 18) 22) u24 24),Z5011,(R (R u22 (R Z1099 u18 18) 22) u24 24),(R (R u22 (R Z1099 u18 18) 22) u24 24)⟩,⟨Z2218,(R Z5852 u106 106),Z2218,Z2218⟩,⟨(R u127 Z3166 127),(R (R Z6834 u44 44) u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4424,Z7758,(R Z374 u24 24)⟩,⟨Z1452,Z5156,Z1452,Z1452⟩,⟨(R u112 Z2390 112),Z6139,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u127 Z3291 127),(R Z6971 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z579,(R Z4672 u106 106),Z579,Z579⟩,⟨Z1712,(R Z5599 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2745 113),Z6510,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3527,(R Z7123 u44 44),Z3527,Z3527⟩⟩,⟨⟨(R u15 Z730 15),Z4860,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1933,Z5730,Z1933,Z1933⟩,⟨(R u113 Z2955 113),(R Z6703 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3706,(R Z7424 u92 92),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4028,(R Z7684 u92 92),(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5034,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2277,(R Z5990 u68 68),Z2277,Z2277⟩,⟨Z3203,(R Z6854 u68 68),Z3203,Z3203⟩⟩,⟨⟨(R u1 Z423 1),Z4484,(R (R Z7788 u44 44) u116 116),(R u1 Z423 1)⟩,⟨(R u22 Z1502 22),Z5180,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2515 49),(R Z6255 u83 83),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,Z6990,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z630 15),Z4741,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1783,(R Z5623 u102 102),Z1783,Z1783⟩,⟨(R (R Z2800 u102 102) u114 114),Z6555,(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩,⟨Z3572,Z7150,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z749 79),(R Z4888 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z2007 104),(R Z5760 u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u90 Z3004 90),(R Z6727 u68 68),(R u90 Z3004 90),(R u90 Z3004 90)⟩,⟨Z3747,(R Z7458 u116 116),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u22 Z259 22),Z4100,Z7703,(R u22 Z259 22)⟩,⟨(R u90 Z1268 90),Z5099,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2326,Z6031,Z2326,Z2326⟩,⟨Z3225,(R Z6883 u68 68),Z3225,Z3225⟩⟩,⟨⟨Z472,Z4544,Z7814,Z472⟩,⟨(R u90 Z1538 90),Z5453,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2549 49),(R Z6330 u44 44),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3395,(R Z7022 u44 44),Z3395,Z3395⟩⟩,⟨⟨Z688,Z4762,Z688,Z688⟩,⟨Z1821,(R Z5665 u106 106),Z1821,Z1821⟩,⟨(R u127 Z2846 127),(R Z6610 u44 44),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3620,(R (R Z7295 u83 83) u92 92),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z790 79),Z4920,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2087,(R (R Z5789 u102 102) u106 106),Z2087,Z2087⟩,⟨(R u127 Z3062 127),(R (R Z6777 u68 68) u83 83),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3828,(R Z7585 u116 116),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3842,Z7593,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4957 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2104,(R Z5795 u102 102),Z2104,Z2104⟩,⟨(R Z3092 u44 44),(R Z6784 u68 68),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u22 Z267 22),Z4132,(R Z7720 u116 116),(R u22 Z267 22)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5117,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2338,(R Z6055 u92 92),Z2338,Z2338⟩,⟨(R u63 Z3232 63),Z6893,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4559,(R Z7836 u44 44),(R Z484 u26 26)⟩,⟨Z1553,Z5465,Z1553,Z1553⟩,⟨(R u49 Z2607 49),(R Z6401 u92 92),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3417,(R (R Z7028 u44 44) u116 116),Z3417,Z3417⟩⟩,⟨⟨Z693,Z4801,Z693,Z693⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z5673 u102 102) u106 106),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2855,Z6622,Z2855,Z2855⟩,⟨Z3639,(R Z7331 u83 83),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R Z7639 u92 92),(R u1 Z37 1)⟩,⟨(R (R Z1070 u81 81) u86 86),Z4999,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2146,(R Z5820 u106 106),Z2146,Z2146⟩,⟨(R u63 Z3128 63),(R (R Z6821 u68 68) u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4324,Z7740,(R u79 Z331 79)⟩,⟨(R (R Z1389 u83 83) u92 92),Z5143,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2365,Z6098,Z2365,Z2365⟩,⟨(R u127 Z3257 127),(R Z6934 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4620 u102 102),(R Z7852 u116 116),(R u79 Z544 79)⟩,⟨(R u88 Z1647 88),(R Z5493 u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2707 49),(R (R Z6475 u44 44) u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3462,Z7106,Z3462,Z3462⟩⟩,⟨⟨Z716,Z4846,Z716,Z716⟩,⟨Z1911,Z5714,Z1911,Z1911⟩,⟨Z2912,(R Z6683 u44 44),Z2912,Z2912⟩,⟨Z3675,(R Z7360 u83 83),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z154,Z3976,(R (R Z7662 u44 44) u92 92),Z154⟩,⟨Z1148,Z5019,Z1148,Z1148⟩,⟨Z2230,(R Z5958 u68 68),Z2230,Z2230⟩,⟨Z3186,(R Z6840 u68 68),Z3186,Z3186⟩⟩,⟨⟨(R u88 Z382 88),(R Z4436 u102 102),(R Z7763 u116 116),(R u88 Z382 88)⟩,⟨Z1481,(R Z5162 u102 102),Z1481,Z1481⟩,⟨(R u112 (R u104 Z2491 104) 112),Z6155,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R (R Z6977 u44 44) u92 92),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z595,Z4700,Z595,Z595⟩,⟨Z1734,Z5607,Z1734,Z1734⟩,⟨(R u22 Z2757 22),(R Z6522 u116 116),(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3536,Z7129,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4869 u102 102) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1944,(R Z5737 u106 106),Z1944,Z1944⟩,⟨Z2966,(R Z6713 u68 68),Z2966,Z2966⟩,⟨Z3722,(R Z7432 u92 92),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4052,Z7689,(R u65 Z232 65)⟩,⟨Z1235,(R Z5041 u106 106),Z1235,Z1235⟩,⟨Z2288,(R (R Z6010 u44 44) u68 68),Z2288,Z2288⟩,⟨Z3213,(R (R Z6871 u68 68) u116 116),Z3213,Z3213⟩⟩,⟨⟨(R u65 Z441 65),Z4512,(R Z7794 u116 116),(R u65 Z441 65)⟩,⟨Z1510,Z5192,Z1510,Z1510⟩,⟨(R u113 Z2531 113),(R Z6279 u83 83),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3351,Z6997,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z648 79),Z4746,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1791,(R Z5637 u106 106),Z1791,Z1791⟩,⟨Z2806,Z6567,Z2806,Z2806⟩,⟨Z3593,Z7162,Z3593,Z3593⟩⟩,⟨⟨(R u15 Z759 15),Z4902,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2029 u111 111),(R Z5769 u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u63 Z3024 63),(R Z6737 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3767,Z7484,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3849,(R Z7602 u116 116),(R u1 Z8 1)⟩,⟨(R Z938 u20 20),Z4979,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2109,(R (R Z5800 u102 102) u106 106),Z2109,Z2109⟩,⟨(R Z3097 u44 44),(R Z6807 u68 68),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R (R (R Z296 u66 66) u86 86) u102 102),Z4152,(R Z7725 u44 44),(R (R (R Z296 u66 66) u86 86) u102 102)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z5125,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R Z2342 u111 111),Z6063,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3237 63),(R Z6898 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u90 Z497 90),Z4572,(R Z7840 u116 116),(R u90 Z497 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5472,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2634 113),Z6435,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3433,Z7032,Z3433,Z3433⟩⟩,⟨⟨Z697,Z4810,Z697,Z697⟩,⟨(R u104 Z1849 104),(R Z5690 u106 106),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2880 u40 40),(R Z6655 u44 44),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3645,(R (R (R Z7338 u44 44) u83 83) u92 92),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,(R Z7643 u92 92),(R u1 Z44 1)⟩,⟨(R Z1075 u81 81),(R Z5003 u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2156,Z5829,Z2156,Z2156⟩,⟨(R u127 Z3152 127),(R (R (R Z6826 u68 68) u92 92) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4340,(R Z7745 u116 116),(R u79 Z343 79)⟩,⟨Z1401,(R Z5148 u102 102),Z1401,Z1401⟩,⟨(R Z2369 u48 48),Z6110,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3264,Z6945,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z555 79),Z4640,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5587,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2731 113),(R Z6486 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3467,(R (R Z7113 u44 44) u92 92),Z3467,Z3467⟩⟩,⟨⟨Z720,(R Z4850 u102 102),Z720,Z720⟩,⟨(R Z1920 u102 102),(R (R Z5718 u102 102) u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2932 49),(R Z6690 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3683,(R (R Z7395 u83 83) u116 116),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4004,(R Z7674 u92 92),(R Z165 u20 20)⟩,⟨(R u88 Z1159 88),(R Z5023 u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2238 u111 111),(R Z5970 u68 68),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3196,(R (R Z6845 u68 68) u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u104 Z394 104),Z4452,(R Z7767 u116 116),(R u104 Z394 104)⟩,⟨Z1493,Z5166,Z1493,Z1493⟩,⟨(R u112 (R u104 Z2497 104) 112),Z6163,(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z6981 u92 92),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R (R Z615 u68 68) u92 92),Z4728,(R (R Z615 u68 68) u92 92),(R (R Z615 u68 68) u92 92)⟩,⟨(R (R (R Z1760 u66 66) u102 102) u106 106),Z5614,(R (R (R Z1760 u66 66) u102 102) u106 106),(R (R (R Z1760 u66 66) u102 102) u106 106)⟩,⟨Z2767,Z6534,Z2767,Z2767⟩,⟨Z3542,(R Z7134 u116 116),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z741 15),(R Z4874 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1977,Z5752,Z1977,Z1977⟩,⟨(R Z2987 u26 26),(R (R Z6719 u68 68) u92 92),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3737,(R Z7441 u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4080,(R Z7694 u116 116),(R u65 Z239 65)⟩,⟨(R Z1257 u26 26),Z5054,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2303,(R (R Z6018 u68 68) u116 116),Z2303,Z2303⟩,⟨Z3218,(R (R Z6876 u44 44) u68 68),Z3218,Z3218⟩⟩,⟨⟨(R u65 Z450 65),(R Z4517 u102 102),Z7807,(R u65 Z450 65)⟩,⟨(R u22 Z1520 22),(R Z5436 u106 106),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2537 113),(R Z6290 u83 83),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3359,Z7003,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z659 79),Z4755,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1810,(R Z5654 u102 102),Z1810,Z1810⟩,⟨(R u63 Z2815 63),(R Z6582 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3613,(R Z7166 u44 44),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z764 15),Z4910,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u112 (R u104 Z2073 104) 112),Z5776,(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨(R u127 Z3045 127),(R Z6744 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3794,(R Z7568 u92 92),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3860,Z7629,(R u65 Z24 65)⟩,⟨Z1023,Z4983,Z1023,Z1023⟩,⟨(R Z2133 u106 106),(R Z5805 u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z6813 u44 44) u68 68),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z302 15),Z4160,(R Z7730 u116 116),(R u15 Z302 15)⟩,⟨Z1341,(R Z5131 u106 106),Z1341,Z1341⟩,⟨(R Z2347 u111 111),Z6079,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3247 63),(R (R Z6920 u83 83) u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4587,(R Z7844 u44 44),(R u15 Z517 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5479 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2664,(R Z6453 u92 92),Z2664,Z2664⟩,⟨Z3439,Z7036,Z3439,Z3439⟩⟩,⟨⟨Z706,Z4828,Z706,Z706⟩,⟨Z1873,Z5705,Z1873,Z1873⟩,⟨(R (R Z2884 u24 24) u40 40),Z6666,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3654,(R Z7344 u83 83),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3882,(R Z7648 u92 92),(R u1 Z100 1)⟩,⟨(R u22 Z1096 22),Z5007,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z2214 u44 44),(R Z5846 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3163 127),(R Z6830 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z353,Z4360,Z7755,Z353⟩,⟨(R (R Z1416 u20 20) u26 26),Z5152,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R Z2374 u48 48),Z6130,(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨(R u63 Z3269 63),(R Z6968 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z565,(R Z4656 u106 106),Z565,Z565⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5596,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2739 113),Z6494,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3505,(R Z7117 u92 92),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z726 15),Z4857,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1930,(R Z5723 u102 102),Z1930,Z1930⟩,⟨(R u113 Z2947 113),Z6697,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3697,Z7414,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4020,(R (R Z7681 u44 44) u92 92),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5028 u102 102),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u112 Z2274 112),(R (R Z5982 u68 68) u92 92),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3200,(R Z6850 u68 68),Z3200,Z3200⟩⟩,⟨⟨(R u1 Z411 1),Z4472,Z7783,(R u1 Z411 1)⟩,⟨Z1497,(R Z5175 u106 106),Z1497,Z1497⟩,⟨(R u49 Z2510 49),(R (R Z6246 u83 83) u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3320,(R Z6987 u44 44),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z620 15),Z4738,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1770,(R (R Z5618 u102 102) u106 106),Z1770,Z1770⟩,⟨(R u22 Z2773 22),Z6546,(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3559,(R Z7142 u116 116),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z745 79),(R Z4884 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2002 u40 40),(R Z5756 u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2991 u26 26),(R Z6723 u68 68),(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3742,(R Z7450 u116 116),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u22 Z250 22),Z4091,(R Z7700 u44 44),(R u22 Z250 22)⟩,⟨(R u90 Z1264 90),Z5092,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2315,(R Z6026 u68 68),Z2315,Z2315⟩,⟨Z3222,(R Z6880 u68 68),Z3222,Z3222⟩⟩,⟨⟨Z460,(R Z4528 u106 106),(R Z7811 u44 44),Z460⟩,⟨(R u90 Z1532 90),(R Z5445 u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2544 49),Z6311,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3392,Z7012,Z3392,Z3392⟩⟩,⟨⟨Z676,(R Z4759 u102 102),Z676,Z676⟩,⟨Z1815,Z5661,Z1815,Z1815⟩,⟨(R u127 Z2834 127),Z6595,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3617,(R Z7170 u116 116),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z787 79),(R Z4914 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2083,Z5786,Z2083,Z2083⟩,⟨(R u127 Z3056 127),(R (R Z6764 u68 68) u83 83),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3823,(R Z7576 u92 92),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3864,(R Z7633 u92 92),(R u65 Z30 65)⟩,⟨Z1049,Z4991,Z1049,Z1049⟩,⟨Z2142,(R Z5814 u102 102),Z2142,Z2142⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z6817 u68 68),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z315 15),Z4180,(R Z7736 u44 44),(R u15 Z315 15)⟩,⟨Z1364,Z5138,Z1364,Z1364⟩,⟨Z2355,Z6087,Z2355,Z2355⟩,⟨(R u127 Z3252 127),(R Z6928 u83 83),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4600 u102 102),(R Z7848 u44 44),(R u15 Z529 15)⟩,⟨Z1629,(R Z5488 u106 106),Z1629,Z1629⟩,⟨(R Z2672 u20 20),(R Z6462 u92 92),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3455,(R Z7066 u83 83),Z3455,Z3455⟩⟩,⟨⟨Z711,Z4838,Z711,Z711⟩,⟨Z1893,Z5709,Z1893,Z1893⟩,⟨(R u104 Z2899 104),(R Z6675 u44 44),(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3665,(R Z7351 u83 83),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3886,(R Z7654 u92 92),(R (R Z139 u68 68) u83 83)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z5012 u102 102),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2219,Z5872,Z2219,Z2219⟩,⟨Z3175,(R Z6835 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4428,(R Z7759 u44 44),(R (R Z376 u24 24) u40 40)⟩,⟨Z1465,(R Z5157 u102 102),Z1465,Z1465⟩,⟨(R (R Z2399 u102 102) u106 106),Z6146,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3292 127),(R Z6972 u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z582,Z4676,Z582,Z582⟩,⟨Z1723,Z5600,Z1723,Z1723⟩,⟨Z2750,(R Z6514 u44 44),Z2750,Z2750⟩,⟨Z3528,(R Z7125 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u15 Z731 15),(R Z4861 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1934,(R Z5732 u106 106),Z1934,Z1934⟩,⟨(R u113 Z2956 113),(R Z6706 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3716,(R Z7426 u92 92),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4032,(R (R Z7685 u92 92) u116 116),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5035,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2278,(R Z5991 u68 68),Z2278,Z2278⟩,⟨Z3208,(R Z6855 u68 68),Z3208,Z3208⟩⟩,⟨⟨(R u1 Z426 1),(R Z4488 u106 106),(R Z7790 u44 44),(R u1 Z426 1)⟩,⟨Z1503,Z5184,Z1503,Z1503⟩,⟨(R u49 Z2518 49),(R Z6258 u83 83),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3325,Z6992,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z634 15),(R Z4742 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1786,(R Z5624 u102 102),Z1786,Z1786⟩,⟨(R (R Z2801 u86 86) u114 114),(R Z6558 u116 116),(R (R Z2801 u86 86) u114 114),(R (R Z2801 u86 86) u114 114)⟩,⟨Z3575,Z7151,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z751 79),Z4891,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2009 104),(R Z5761 u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z3012 u106 106) u114 114),(R (R Z6728 u68 68) u116 116),(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩,⟨Z3749,Z7466,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u22 Z261 22),Z4104,(R Z7707 u44 44),(R u22 Z261 22)⟩,⟨(R Z1287 u81 81),Z5100,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2327,(R Z6038 u83 83),Z2327,Z2327⟩,⟨Z3226,(R Z6885 u83 83),Z3226,Z3226⟩⟩,⟨⟨(R Z480 u26 26),Z4548,(R Z7815 u116 116),(R Z480 u26 26)⟩,⟨(R u90 Z1539 90),Z5454,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2594,(R Z6331 u44 44),Z2594,Z2594⟩,⟨Z3397,Z7023,Z3397,Z3397⟩⟩,⟨⟨Z689,Z4763,Z689,Z689⟩,⟨Z1822,Z5667,Z1822,Z1822⟩,⟨(R u127 Z2847 127),(R Z6611 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3632,(R Z7297 u83 83),Z3632,Z3632⟩⟩,⟨⟨(R u112 (R u79 Z791 79) 112),Z4953,(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨Z2089,(R Z5790 u102 102),Z2089,Z2089⟩,⟨(R u127 Z3063 127),(R Z6780 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3829,Z7587,Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3843,(R Z7594 u116 116),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4959 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2105,(R (R Z5796 u102 102) u106 106),Z2105,Z2105⟩,⟨(R Z3094 u44 44),(R (R Z6790 u68 68) u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z269,Z4140,Z7722,Z269⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z5118 u102 102),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2339,Z6058,Z2339,Z2339⟩,⟨(R u63 Z3233 63),Z6895,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z485 u26 26),Z4560,(R Z7837 u116 116),(R Z485 u26 26)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5466 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2609 49),Z6410,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3418,(R Z7029 u44 44),Z3418,Z3418⟩⟩,⟨⟨Z694,Z4803,Z694,Z694⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5677 u102 102),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2859,Z6623,Z2859,Z2859⟩,⟨Z3641,(R (R Z7332 u83 83) u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R (R Z7640 u92 92) u116 116),(R u1 Z39 1)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5000,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2153,(R Z5821 u106 106),Z2153,Z2153⟩,⟨(R u63 Z3136 63),(R (R Z6823 u68 68) u92 92),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4328,Z7742,(R u79 Z335 79)⟩,⟨(R Z1390 u92 92),Z5145,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2366,Z6099,Z2366,Z2366⟩,⟨(R u127 Z3259 127),Z6936,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4624 u106 106),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1655 u92 92),Z5506,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2717 49),(R Z6479 u92 92),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3463,(R Z7107 u92 92),Z3463,Z3463⟩⟩,⟨⟨Z717,Z4847,Z717,Z717⟩,⟨Z1912,Z5715,Z1912,Z1912⟩,⟨(R u49 Z2920 49),(R Z6685 u44 44),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3677,(R (R Z7390 u44 44) u83 83),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z159,Z3980,(R Z7663 u92 92),Z159⟩,⟨(R Z1153 u24 24),Z5020,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2235,(R Z5959 u68 68),Z2235,Z2235⟩,⟨Z3188,(R Z6842 u68 68),Z3188,Z3188⟩⟩,⟨⟨(R u104 Z383 104),Z4440,Z7764,(R u104 Z383 104)⟩,⟨Z1482,(R Z5163 u102 102),Z1482,Z1482⟩,⟨(R u112 Z2492 112),(R Z6158 u116 116),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨(R u127 Z3297 127),(R Z6978 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z604,Z4704,Z604,Z604⟩,⟨Z1735,(R Z5608 u102 102),Z1735,Z1735⟩,⟨Z2764,(R Z6523 u116 116),Z2764,Z2764⟩,⟨Z3538,Z7131,Z3538,Z3538⟩⟩,⟨⟨(R u15 Z737 15),(R Z4870 u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1945 u40 40),Z5745,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2968,(R (R Z6715 u68 68) u83 83),Z2968,Z2968⟩,⟨Z3724,(R Z7433 u92 92),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4064,Z7691,(R u65 Z233 65)⟩,⟨Z1247,Z5046,Z1247,Z1247⟩,⟨(R Z2292 u106 106),(R (R Z6011 u44 44) u68 68),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3214,(R Z6872 u68 68),Z3214,Z3214⟩⟩,⟨⟨(R u65 Z446 65),Z4513,(R Z7795 u116 116),(R u65 Z446 65)⟩,⟨(R u22 Z1514 22),Z5431,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2532 113),(R (R Z6282 u83 83) u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3352,(R Z6998 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z656 79),Z4748,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1799,Z5650,Z1799,Z1799⟩,⟨(R u63 Z2808 63),Z6571,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3594,(R Z7163 u44 44),Z3594,Z3594⟩⟩,⟨⟨(R u15 Z760 15),Z4903,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u112 (R u104 Z2061 104) 112),(R Z5771 u106 106),(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨(R u63 Z3025 63),(R Z6738 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3773,Z7485,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3854,Z7611,(R u1 Z9 1)⟩,⟨(R Z939 u20 20),Z4980,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2122,(R (R Z5801 u102 102) u106 106),Z2122,Z2122⟩,⟨Z3100,(R Z6808 u68 68),Z3100,Z3100⟩⟩,⟨⟨(R (R (R Z298 u66 66) u86 86) u102 102),(R Z4153 u102 102),(R Z7726 u44 44),(R (R (R Z298 u66 66) u86 86) u102 102)⟩,⟨(R u90 Z1333 90),Z5127,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R Z2343 u111 111),Z6067,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3238 63),Z6899,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z507 u66 66) u106 106),Z4580,(R Z7841 u116 116),(R (R Z507 u66 66) u106 106)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5474 u102 102) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6438 u116 116),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3434,Z7033,Z3434,Z3434⟩⟩,⟨⟨Z702,Z4811,Z702,Z702⟩,⟨(R u104 Z1855 104),(R Z5691 u106 106),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2881 u24 24),Z6659,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3649,(R (R Z7339 u83 83) u92 92),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3879,(R Z7644 u92 92),(R u1 Z89 1)⟩,⟨(R u22 Z1084 22),Z5004,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2189,Z5831,Z2189,Z2189⟩,⟨(R u127 Z3153 127),(R (R Z6827 u68 68) u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4344 u106 106),Z7746,(R u79 Z344 79)⟩,⟨Z1404,Z5149,Z1404,Z1404⟩,⟨(R Z2370 u48 48),(R Z6121 u92 92),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u63 Z3265 63),(R Z6959 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4644,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5588,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2732 113),(R Z6487 u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3498,(R Z7114 u92 92),Z3498,Z3498⟩⟩,⟨⟨Z721,(R Z4852 u106 106),Z721,Z721⟩,⟨(R Z1922 u102 102),(R Z5719 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2940 113),(R Z6691 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3684,(R Z7397 u83 83),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4008,(R Z7677 u92 92),(R Z167 u20 20)⟩,⟨(R Z1181 u83 83),(R Z5024 u102 102),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R Z2240 u111 111),(R Z5978 u68 68),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3197,(R Z6846 u68 68),Z3197,Z3197⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4460,Z7768,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1494,Z5167,Z1494,Z1494⟩,⟨(R u112 (R u104 Z2498 104) 112),Z6166,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨Z3317,Z6982,Z3317,Z3317⟩⟩,⟨⟨(R (R Z616 u68 68) u92 92),Z4732,(R (R Z616 u68 68) u92 92),(R (R Z616 u68 68) u92 92)⟩,⟨(R (R (R Z1762 u66 66) u106 106) u114 114),Z5615,(R (R (R Z1762 u66 66) u106 106) u114 114),(R (R (R Z1762 u66 66) u106 106) u114 114)⟩,⟨(R u22 Z2768 22),Z6535,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3543,Z7135,Z3543,Z3543⟩⟩,⟨⟨(R u79 Z742 79),(R Z4875 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1989,(R Z5753 u102 102),Z1989,Z1989⟩,⟨(R Z2988 u26 26),(R Z6720 u68 68),(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨Z3738,Z7444,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z244,Z4084,Z7695,Z244⟩,⟨(R Z1259 u26 26),Z5055,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2304,(R (R Z6019 u68 68) u116 116),Z2304,Z2304⟩,⟨Z3219,(R (R Z6877 u44 44) u68 68),Z3219,Z3219⟩⟩,⟨⟨(R u65 Z452 65),(R Z4519 u102 102),(R Z7808 u44 44),(R u65 Z452 65)⟩,⟨(R u90 Z1527 90),Z5442,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R Z6301 u92 92),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3375,(R Z7004 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z660 79),Z4756,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1812,(R Z5656 u106 106),Z1812,Z1812⟩,⟨(R u63 Z2820 63),(R Z6583 u44 44),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3614,(R Z7167 u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z766 15),Z4911,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u112 (R u104 Z2074 104) 112),Z5778,(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,⟨(R u127 Z3049 127),(R (R Z6745 u68 68) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3799,(R Z7570 u92 92),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R Z7630 u116 116),(R u65 Z25 65)⟩,⟨(R u22 Z1025 22),(R Z4984 u106 106),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2134 u106 106),(R Z5806 u102 102),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3120 u92 92),(R Z6814 u68 68),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4164 u106 106),(R Z7731 u116 116),(R u15 Z305 15)⟩,⟨Z1343,Z5135,Z1343,Z1343⟩,⟨Z2348,(R Z6082 u44 44),Z2348,Z2348⟩,⟨(R u127 Z3248 127),(R Z6921 u83 83),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4588,(R Z7845 u44 44),(R u15 Z518 15)⟩,⟨Z1606,(R Z5480 u102 102),Z1606,Z1606⟩,⟨(R Z2669 u20 20),(R Z6454 u92 92),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3451,(R (R Z7056 u83 83) u92 92),Z3451,Z3451⟩⟩,⟨⟨Z707,(R Z4829 u102 102),Z707,Z707⟩,⟨Z1874,Z5706,Z1874,Z1874⟩,⟨(R (R Z2885 u24 24) u40 40),Z6667,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3656,(R (R Z7348 u44 44) u83 83),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3883,(R (R Z7649 u92 92) u116 116),(R u1 Z104 1)⟩,⟨(R (R u22 (R Z1097 u18 18) 22) u24 24),Z5009,(R (R u22 (R Z1097 u18 18) 22) u24 24),(R (R u22 (R Z1097 u18 18) 22) u24 24)⟩,⟨Z2215,(R Z5850 u106 106),Z2215,Z2215⟩,⟨(R u127 Z3164 127),(R Z6831 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z354,Z4368,(R Z7756 u116 116),Z354⟩,⟨(R (R Z1418 u20 20) u26 26),Z5154,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u112 Z2377 112),Z6131,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u63 Z3271 63),Z6969,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z567,(R Z4664 u106 106),Z567,Z567⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5597,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2743 113),Z6495,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3506,Z7118,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z727 15),Z4858,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1931,(R Z5724 u102 102),Z1931,Z1931⟩,⟨(R u113 Z2952 113),Z6699,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3699,Z7422,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4021 u106 106),(R (R Z7682 u92 92) u116 116),(R u1 Z206 1)⟩,⟨(R u88 Z1217 88),(R Z5029 u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u112 Z2275 112),(R Z5986 u68 68),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3201,(R (R Z6851 u44 44) u68 68),Z3201,Z3201⟩⟩,⟨⟨(R u1 Z414 1),Z4476,(R Z7784 u116 116),(R u1 Z414 1)⟩,⟨Z1499,(R Z5176 u106 106),Z1499,Z1499⟩,⟨(R u49 Z2511 49),(R Z6250 u83 83),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3321,Z6988,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z621 15),Z4739,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1771,(R Z5619 u102 102),Z1771,Z1771⟩,⟨Z2774,Z6547,Z2774,Z2774⟩,⟨Z3560,Z7146,Z3560,Z3560⟩⟩,⟨⟨(R u79 Z747 79),(R Z4886 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z2004 104),(R Z5758 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u90 Z2995 90),(R Z6725 u68 68),(R u90 Z2995 90),(R u90 Z2995 90)⟩,⟨Z3745,Z7451,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u22 Z255 22),Z4092,Z7701,(R u22 Z255 22)⟩,⟨(R u90 Z1265 90),(R Z5093 u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2318,(R Z6027 u68 68),Z2318,Z2318⟩,⟨Z3223,(R (R Z6881 u68 68) u116 116),Z3223,Z3223⟩⟩,⟨⟨Z463,Z4532,(R Z7812 u116 116),Z463⟩,⟨(R u90 Z1533 90),(R Z5447 u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2546 49),Z6319,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3393,(R Z7013 u116 116),Z3393,Z3393⟩⟩,⟨⟨Z682,Z4760,Z682,Z682⟩,⟨Z1817,Z5662,Z1817,Z1817⟩,⟨(R u127 Z2837 127),Z6599,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3618,(R Z7171 u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z4918,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z2084,Z5787,Z2084,Z2084⟩,⟨(R u127 Z3057 127),(R (R (R Z6767 u68 68) u83 83) u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3826,(R Z7577 u92 92),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,(R Z7635 u92 92),(R u65 Z32 65)⟩,⟨Z1063,Z4992,Z1063,Z1063⟩,⟨Z2143,(R Z5815 u102 102),Z2143,Z2143⟩,⟨Z3124,(R (R Z6818 u68 68) u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z318 15),Z4184,Z7737,(R u15 Z318 15)⟩,⟨Z1366,(R Z5139 u102 102),Z1366,Z1366⟩,⟨Z2356,(R Z6090 u116 116),Z2356,Z2356⟩,⟨(R u127 Z3253 127),(R (R Z6929 u83 83) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4604 u102 102),(R Z7849 u116 116),(R u15 Z531 15)⟩,⟨(R Z1630 u24 24),(R Z5489 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2700,(R Z6463 u92 92),Z2700,Z2700⟩,⟨Z3456,(R Z7067 u83 83),Z3456,Z3456⟩⟩,⟨⟨Z712,Z4839,Z712,Z712⟩,⟨Z1894,(R Z5710 u106 106),Z1894,Z1894⟩,⟨(R u88 Z2900 88),(R (R Z6678 u44 44) u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3666,(R Z7354 u83 83),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z146,Z3922,(R (R Z7655 u44 44) u92 92),Z146⟩,⟨(R (R u22 (R Z1102 u18 18) 22) u24 24),Z5013,(R (R u22 (R Z1102 u18 18) 22) u24 24),(R (R u22 (R Z1102 u18 18) 22) u24 24)⟩,⟨Z2223,(R Z5935 u44 44),Z2223,Z2223⟩,⟨Z3177,(R (R Z6836 u68 68) u116 116),Z3177,Z3177⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4429,(R (R Z7760 u44 44) u116 116),(R (R Z377 u24 24) u40 40)⟩,⟨Z1469,(R (R Z5158 u102 102) u106 106),Z1469,Z1469⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6147,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z6973 u92 92),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4684,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1729,(R Z5601 u106 106),Z1729,Z1729⟩,⟨Z2753,(R Z6515 u44 44),Z2753,Z2753⟩,⟨Z3531,Z7126,Z3531,Z3531⟩⟩,⟨⟨(R u15 Z732 15),Z4865,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1941,(R Z5733 u106 106),Z1941,Z1941⟩,⟨(R u113 Z2958 113),(R Z6707 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3718,(R (R Z7429 u44 44) u92 92),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4040,(R (R Z7686 u92 92) u116 116),(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5037 u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u112 Z2285 112),(R Z5994 u68 68),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3209,(R Z6859 u68 68),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z434 65),Z4492,(R Z7791 u116 116),(R u65 Z434 65)⟩,⟨Z1504,Z5186,Z1504,Z1504⟩,⟨(R u49 Z2522 49),(R Z6259 u83 83),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3326,Z6993,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z645 79),Z4743,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1787,Z5630,Z1787,Z1787⟩,⟨(R (R (R Z2802 u86 86) u102 102) u114 114),(R Z6559 u116 116),(R (R (R Z2802 u86 86) u102 102) u114 114),(R (R (R Z2802 u86 86) u102 102) u114 114)⟩,⟨Z3581,(R Z7158 u44 44),Z3581,Z3581⟩⟩,⟨⟨(R u79 Z752 79),Z4893,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z2010 104),Z5763,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3018,(R Z6729 u68 68),Z3018,Z3018⟩,⟨Z3756,Z7477,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z262,Z4112,(R Z7709 u116 116),Z262⟩,⟨(R u90 (R u82 Z1319 82) 90),Z5101,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2328,Z6051,Z2328,Z2328⟩,⟨Z3227,(R Z6889 u92 92),Z3227,Z3227⟩⟩,⟨⟨Z481,Z4552,(R Z7833 u44 44),Z481⟩,⟨Z1542,(R Z5455 u102 102),Z1542,Z1542⟩,⟨(R u49 Z2595 49),(R Z6338 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3399,Z7025,Z3399,Z3399⟩⟩,⟨⟨Z690,Z4765,Z690,Z690⟩,⟨Z1828,Z5669,Z1828,Z1828⟩,⟨(R u127 Z2849 127),Z6615,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3633,(R Z7298 u83 83),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z792 79),Z4954,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2090,(R Z5791 u102 102),Z2090,Z2090⟩,⟨Z3068,(R (R Z6781 u68 68) u92 92),Z3068,Z3068⟩,⟨Z3830,Z7588,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3847,Z7595,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4964,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2107,(R (R Z5797 u102 102) u106 106),Z2107,Z2107⟩,⟨(R Z3095 u44 44),(R Z6791 u68 68),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),Z4144,(R Z7723 u44 44),(R (R Z294 u66 66) u86 86)⟩,⟨(R u90 Z1324 90),(R Z5120 u106 106),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2340,Z6059,Z2340,Z2340⟩,⟨(R u63 Z3234 63),(R Z6896 u44 44),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4564 u106 106),Z7838,(R u90 Z488 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5470,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2610 49),Z6411,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3420,(R Z7030 u44 44),Z3420,Z3420⟩⟩,⟨⟨Z695,(R Z4806 u106 106),Z695,Z695⟩,⟨(R u104 Z1845 104),(R Z5678 u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2860,Z6627,Z2860,Z2860⟩,⟨Z3642,(R (R Z7333 u83 83) u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3876,(R Z7641 u92 92),(R u1 Z40 1)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5001,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2154,(R Z5822 u106 106),Z2154,Z2154⟩,⟨(R u63 Z3140 63),(R (R (R Z6824 u44 44) u68 68) u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4332,(R Z7743 u44 44),(R u79 Z340 79)⟩,⟨(R (R Z1392 u83 83) u92 92),Z5146,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2367,(R Z6106 u83 83),Z2367,Z2367⟩,⟨(R u127 Z3261 127),(R Z6941 u44 44),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4628,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1659,Z5507,Z1659,Z1659⟩,⟨(R u49 Z2719 49),(R (R Z6482 u92 92) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3464,(R Z7108 u92 92),Z3464,Z3464⟩⟩,⟨⟨Z718,Z4848,Z718,Z718⟩,⟨(R Z1918 u102 102),Z5716,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2921 49),(R Z6686 u44 44),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3680,(R Z7393 u83 83),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3992,(R Z7665 u92 92),(R Z162 u20 20)⟩,⟨(R Z1154 u24 24),(R Z5021 u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2236 u111 111),(R (R Z5966 u68 68) u83 83),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3194,(R (R Z6843 u44 44) u68 68),Z3194,Z3194⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4444 u106 106),Z7765,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1490,(R Z5164 u102 102),Z1490,Z1490⟩,⟨(R u112 (R u104 Z2494 104) 112),(R Z6159 u116 116),(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R (R Z6979 u92 92) u116 116),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),Z4708,(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨Z1736,Z5609,Z1736,Z1736⟩,⟨Z2765,Z6526,Z2765,Z2765⟩,⟨Z3539,(R Z7132 u44 44),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z738 15),(R Z4871 u102 102),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1948 u40 40),Z5750,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2977,(R Z6716 u68 68),Z2977,Z2977⟩,⟨Z3733,Z7434,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4072,(R Z7692 u44 44),(R u65 Z237 65)⟩,⟨Z1254,Z5048,Z1254,Z1254⟩,⟨Z2295,(R Z6014 u68 68),Z2295,Z2295⟩,⟨Z3215,(R Z6873 u68 68),Z3215,Z3215⟩⟩,⟨⟨(R u65 Z447 65),Z4515,(R Z7803 u44 44),(R u65 Z447 65)⟩,⟨(R u22 Z1515 22),Z5432,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2534 113),(R Z6285 u83 83),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3353,Z6999,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z657 79),Z4749,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1800,Z5652,Z1800,Z1800⟩,⟨(R u63 Z2811 63),Z6577,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3595,(R (R Z7164 u44 44) u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z761 15),Z4908,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u112 (R u104 Z2064 104) 112),(R Z5772 u106 106),(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u63 Z3035 63),(R Z6739 u68 68),(R u63 Z3035 63),(R u63 Z3035 63)⟩,⟨Z3774,(R Z7486 u116 116),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3858,(R Z7620 u116 116),(R u1 Z12 1)⟩,⟨(R Z940 u20 20),Z4981,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2130 u106 106),(R Z5802 u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3109,(R Z6809 u68 68),Z3109,Z3109⟩⟩,⟨⟨(R (R (R Z299 u66 66) u86 86) u102 102),(R Z4155 u102 102),(R Z7727 u116 116),(R (R (R Z299 u66 66) u86 86) u102 102)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z5128,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R Z2344 u111 111),Z6071,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3241 63),Z6900,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z512,Z4584,Z7842,Z512⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5475 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2652,Z6442,Z2652,Z2652⟩,⟨Z3436,(R Z7034 u116 116),Z3436,Z3436⟩⟩,⟨⟨Z704,Z4812,Z704,Z704⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5692 u106 106),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6662 u116 116),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3651,(R (R Z7341 u83 83) u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R Z7646 u92 92),(R u1 Z91 1)⟩,⟨(R u22 Z1085 22),(R Z5005 u106 106),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z2211 u44 44),(R Z5840 u106 106),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3154 127),(R (R Z6828 u68 68) u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4348,Z7747,(R u79 Z346 79)⟩,⟨Z1413,(R Z5150 u106 106),Z1413,Z1413⟩,⟨(R Z2371 u48 48),(R Z6122 u92 92),(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R u63 Z3266 63),Z6961,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4648,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5591 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2733 113),(R Z6490 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3500,(R (R Z7115 u92 92) u116 116),Z3500,Z3500⟩⟩,⟨⟨Z722,Z4853,Z722,Z722⟩,⟨Z1923,(R Z5720 u102 102),Z1923,Z1923⟩,⟨(R u113 Z2943 113),Z6694,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3686,(R Z7411 u92 92),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z194,Z4012,(R (R (R Z7679 u44 44) u92 92) u116 116),Z194⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5026 u102 102),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2241 u111 111),(R Z5979 u68 68),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3198,(R Z6847 u68 68),Z3198,Z3198⟩⟩,⟨⟨Z406,Z4464,Z7770,Z406⟩,⟨Z1495,Z5170,Z1495,Z1495⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z6234 u83 83),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3318,Z6984,Z3318,Z3318⟩⟩,⟨⟨(R (R Z617 u68 68) u92 92),Z4733,(R (R Z617 u68 68) u92 92),(R (R Z617 u68 68) u92 92)⟩,⟨(R (R (R (R Z1763 u66 66) u102 102) u106 106) u114 114),Z5616,(R (R (R (R Z1763 u66 66) u102 102) u106 106) u114 114),(R (R (R (R Z1763 u66 66) u102 102) u106 106) u114 114)⟩,⟨(R u22 Z2769 22),Z6538,(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3553,Z7136,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z743 79),Z4877,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1990,(R (R Z5754 u102 102) u106 106),Z1990,Z1990⟩,⟨(R Z2989 u26 26),(R Z6721 u68 68),(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3739,Z7445,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z247,(R Z4088 u102 102),Z7696,Z247⟩,⟨(R Z1260 u26 26),Z5056,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2312,(R Z6022 u68 68),Z2312,Z2312⟩,⟨Z3220,(R (R Z6878 u68 68) u116 116),Z3220,Z3220⟩⟩,⟨⟨Z455,(R Z4520 u102 102),(R (R Z7809 u44 44) u116 116),Z455⟩,⟨Z1529,Z5443,Z1529,Z1529⟩,⟨(R u49 Z2542 49),(R Z6302 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3376,(R Z7006 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z669,Z4757,Z669,Z669⟩,⟨Z1813,Z5658,Z1813,Z1813⟩,⟨(R u63 Z2826 63),Z6587,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3615,Z7168,Z3615,Z3615⟩⟩,⟨⟨(R u79 Z785 79),(R Z4912 u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u112 (R u104 Z2076 104) 112),Z5780,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R u127 Z3050 127),(R Z6746 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3813,(R Z7574 u92 92),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3862,(R Z7631 u116 116),(R u65 Z27 65)⟩,⟨(R u22 Z1026 22),Z4988,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z2135,(R Z5809 u102 102),Z2135,Z2135⟩,⟨(R (R Z3121 u92 92) u116 116),(R (R Z6815 u68 68) u116 116),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z308 15),Z4168,Z7733,(R u15 Z308 15)⟩,⟨Z1349,Z5136,Z1349,Z1349⟩,⟨Z2353,(R Z6083 u44 44),Z2353,Z2353⟩,⟨(R u127 Z3249 127),(R Z6922 u83 83),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4592 u102 102),(R (R Z7846 u44 44) u116 116),(R u15 Z519 15)⟩,⟨(R Z1627 u24 24),(R Z5481 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2670 u20 20),(R Z6455 u92 92),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3452,(R Z7057 u83 83),Z3452,Z3452⟩⟩,⟨⟨Z708,(R Z4831 u106 106),Z708,Z708⟩,⟨Z1879,Z5707,Z1879,Z1879⟩,⟨(R u88 Z2889 88),Z6670,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3661,(R Z7349 u83 83),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3884,(R Z7650 u92 92),(R u65 Z127 65)⟩,⟨(R (R u22 (R Z1098 u18 18) 22) u24 24),Z5010,(R (R u22 (R Z1098 u18 18) 22) u24 24),(R (R u22 (R Z1098 u18 18) 22) u24 24)⟩,⟨Z2217,(R Z5851 u106 106),Z2217,Z2217⟩,⟨(R u127 Z3165 127),(R Z6833 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z364,Z4423,Z7757,Z364⟩,⟨Z1447,Z5155,Z1447,Z1447⟩,⟨(R u112 Z2378 112),Z6135,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u63 Z3273 63),Z6970,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z573,(R Z4668 u106 106),Z573,Z573⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5598,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2744 113),Z6503,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3517,Z7120,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z728 15),(R Z4859 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1932,(R Z5725 u106 106),Z1932,Z1932⟩,⟨(R u113 Z2953 113),(R Z6702 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3703,(R Z7423 u92 92),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4024 u106 106),(R Z7683 u92 92),(R u1 Z212 1)⟩,⟨(R u88 Z1218 88),Z5033,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2276,(R Z5987 u68 68),Z2276,Z2276⟩,⟨Z3202,(R Z6852 u68 68),Z3202,Z3202⟩⟩,⟨⟨(R u1 Z415 1),(R Z4480 u102 102),Z7785,(R u1 Z415 1)⟩,⟨Z1500,(R Z5177 u106 106),Z1500,Z1500⟩,⟨(R u49 Z2514 49),(R Z6254 u83 83),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3323,(R Z6989 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z622 15),Z4740,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1772,(R Z5622 u102 102),Z1772,Z1772⟩,⟨Z2781,(R Z6551 u44 44),Z2781,Z2781⟩,⟨Z3561,Z7148,Z3561,Z3561⟩⟩,⟨⟨(R u79 Z748 79),(R Z4887 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z2006 104),(R Z5759 u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u90 Z2998 90),(R (R Z6726 u44 44) u68 68),(R u90 Z2998 90),(R u90 Z2998 90)⟩,⟨Z3746,Z7452,Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z256,(R Z4096 u106 106),(R Z7702 u116 116),Z256⟩,⟨(R u90 Z1267 90),(R Z5095 u106 106),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2319,Z6030,Z2319,Z2319⟩,⟨Z3224,(R (R Z6882 u68 68) u116 116),Z3224,Z3224⟩⟩,⟨⟨Z466,Z4536,Z7813,Z466⟩,⟨Z1536,Z5451,Z1536,Z1536⟩,⟨(R u49 Z2547 49),Z6326,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3394,Z7014,Z3394,Z3394⟩⟩,⟨⟨Z686,(R Z4761 u106 106),Z686,Z686⟩,⟨Z1818,(R Z5663 u102 102),Z1818,Z1818⟩,⟨(R u127 Z2841 127),Z6607,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3619,Z7172,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z789 79),Z4919,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2086,Z5788,Z2086,Z2086⟩,⟨(R u127 Z3061 127),(R (R Z6768 u68 68) u83 83),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3827,Z7584,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3868,(R Z7637 u92 92),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z1064,(R Z4993 u102 102),Z1064,Z1064⟩,⟨Z2144,(R Z5816 u102 102),Z2144,Z2144⟩,⟨(R u63 Z3125 63),(R (R Z6819 u68 68) u92 92),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4188,(R Z7738 u116 116),(R u15 Z320 15)⟩,⟨Z1383,Z5140,Z1383,Z1383⟩,⟨Z2357,(R Z6091 u116 116),Z2357,Z2357⟩,⟨(R u127 Z3254 127),(R Z6930 u83 83),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4612 u102 102),(R Z7850 u116 116),(R u79 Z539 79)⟩,⟨(R Z1631 u24 24),(R Z5491 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2701 49),(R Z6470 u92 92),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3458,(R Z7070 u92 92),Z3458,Z3458⟩⟩,⟨⟨Z714,(R Z4840 u102 102),Z714,Z714⟩,⟨Z1896,Z5711,Z1896,Z1896⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R Z6679 u44 44) u116 116),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3668,(R Z7358 u83 83),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z148,Z3930,(R (R Z7657 u92 92) u116 116),Z148⟩,⟨Z1129,(R Z5014 u106 106),Z1129,Z1129⟩,⟨Z2224,(R Z5954 u68 68),Z2224,Z2224⟩,⟨Z3182,(R Z6837 u68 68),Z3182,Z3182⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4431,(R Z7761 u44 44),(R (R Z378 u24 24) u40 40)⟩,⟨Z1470,(R Z5159 u102 102),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6150 u44 44),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3294 127),(R Z6974 u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4688,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1730,Z5605,Z1730,Z1730⟩,⟨Z2755,Z6519,Z2755,Z2755⟩,⟨Z3533,Z7127,Z3533,Z3533⟩⟩,⟨⟨(R u15 Z733 15),Z4866,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1942,(R Z5735 u106 106),Z1942,Z1942⟩,⟨Z2961,Z6710,Z2961,Z2961⟩,⟨Z3719,(R Z7430 u92 92),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4044,(R Z7687 u92 92),(R u65 Z226 65)⟩,⟨(R u88 Z1228 88),(R Z5039 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u112 Z2286 112),(R Z5999 u68 68),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3211,(R Z6861 u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z437 65),Z4496,Z7792,(R u65 Z437 65)⟩,⟨(R u22 Z1508 22),Z5190,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2524 49),(R (R Z6274 u44 44) u83 83),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,Z6995,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z646 79),(R Z4744 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1788,(R Z5635 u106 106),Z1788,Z1788⟩,⟨(R (R (R Z2804 u86 86) u102 102) u114 114),Z6563,(R (R (R Z2804 u86 86) u102 102) u114 114),(R (R (R Z2804 u86 86) u102 102) u114 114)⟩,⟨Z3589,Z7159,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z754 79),Z4897,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z2013 104),Z5766,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z3019 63),(R Z6730 u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3763,(R (R Z7480 u44 44) u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u22 Z263 22),Z4116,Z7710,(R u22 Z263 22)⟩,⟨(R u90 Z1320 90),Z5115,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2329,(R Z6053 u92 92),Z2329,Z2329⟩,⟨Z3228,Z6890,Z3228,Z3228⟩⟩,⟨⟨(R Z482 u26 26),(R Z4556 u102 102),(R (R Z7834 u44 44) u116 116),(R Z482 u26 26)⟩,⟨(R u90 Z1545 90),(R Z5457 u106 106),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2597 49),Z6342,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3412,Z7026,Z3412,Z3412⟩⟩,⟨⟨Z691,Z4766,Z691,Z691⟩,⟨Z1834,Z5670,Z1834,Z1834⟩,⟨(R u127 Z2850 127),(R Z6618 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3635,(R (R Z7302 u44 44) u83 83),Z3635,Z3635⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z4955,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z2096,(R Z5793 u102 102),Z2096,Z2096⟩,⟨Z3071,(R Z6782 u68 68),Z3071,Z3071⟩,⟨Z3831,Z7589,Z3831,Z3831⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32214 ok32214)
