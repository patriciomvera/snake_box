import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s22158 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810737553593761820) (lf 57349) (lf 57349)) (node (lf 127555698213000) (lf 1004410478170505224) (lf 127555698213000) (lf 127555698213000)) (node (lf 7583948873) (lf 846753699786424332) (lf 7583948873) (lf 7583948873)) (node (lf 16577880279) (lf 9003074066341757288518) (lf 16577880279) (lf 16577880279))) (node (node (lf 13490135177) (lf 100059182366736) (lf 13490135177) (lf 13490135177)) (node (lf 103915996995733) (lf 108858027065380) (lf 103915996995733) (lf 103915996995733)) (node (lf 51133398278171) (lf 6567806583544469602324) (lf 51133398278171) (lf 51133398278171)) (lf 1056863)) (node (node (lf 12147990677) (lf 1008892084880769052) (lf 12147990677) (lf 12147990677)) (node (lf 1126003273486450842) (lf 1098986069003329604) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1876163) (lf 846777889042399268) (lf 1876163) (lf 1876163)) (lf 3326245)) (node (node (lf 121506572181645) (lf 9298059832039456702516) (lf 121506572181645) (lf 121506572181645)) (node (lf 40136939708425) (lf 891787497707962376) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943819) (lf 7231970451485188653106) (lf 16040943819) (lf 16040943819)) (lf 3309923))) (node (node (node (lf 1597579) (lf 138549404860460) (lf 1597579) (lf 1597579)) (node (lf 59927477723179) (lf 76972189581324) (lf 59927477723179) (lf 59927477723179)) (node (lf 12470512453668770955282) (lf 7231889365801174908940) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 141303956283625)) (node (node (lf 13624500363) (lf 927840484519739408) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407757334) (lf 1004403883113906214) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057755) (lf 7748461254658811691028) (lf 68725987057755) (lf 68725987057755)) (lf 1958111)) (node (node (lf 31337759301641) (lf 100059182383148) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685107357) (lf 1044957722653294666) (lf 12685107357) (lf 12685107357)) (node (lf 7315693637) (lf 1062957271447273508) (lf 7315693637) (lf 7315693637)) (lf 3162419)) (node (node (lf 1319067) (lf 1008908578629353530) (lf 1319067) (lf 1319067)) (node (lf 15638012041) (lf 9002812823478508863496) (lf 15638012041) (lf 15638012041)) (node (lf 138554371817700) (lf 7231970454783723536440) (lf 138554371817700) (lf 138554371817700)) (lf 3342709))) (node (node (node (lf 13221568645) (lf 102265521045562) (lf 13221568645) (lf 13221568645)) (node (lf 92487031319405306755432466) (lf 1004423672578670604) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 2007237) (lf 8560117989505461846028) (lf 2007237) (lf 2007237)) (lf 16846315739)) (node (node (lf 13892706443) (lf 1008923970718318608) (lf 13892706443) (lf 13892706443)) (node (lf 1405154423445291032) (lf 1062972119015325738) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 16980386013) (lf 8707745989688981749780) (lf 16980386013) (lf 16980386013)) (lf 3219847)) (node (node (lf 6789122479188201341064) (lf 927851479636181036) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 140750106329248) (lf 1099000919389798492) (lf 140750106329248) (lf 140750106329248)) (node (lf 7047274535) (lf 8707628905994274553894) (lf 7047274535) (lf 7047274535)) (lf 3178821)) (node (node (lf 10805813401) (lf 8265123242996786741326) (lf 10805813401) (lf 10805813401)) (node (lf 7315480645) (lf 8560172030501967134728) (lf 7315480645) (lf 7315480645)) (node (lf 16577896691) (lf 8707908139066776682552) (lf 16577896691) (lf 16577896691)) (lf 3539325))) (node (node (node (lf 13355835527) (lf 927825091356721168) (lf 13355835527) (lf 13355835527)) (node (lf 64325524299827) (lf 1004411578487455764) (lf 64325524299827) (lf 64325524299827)) (node (lf 2040023) (lf 8117477196528920117260) (lf 2040023) (lf 2040023)) (lf 139105067180253)) (node (node (lf 14161436819) (lf 1008889885857513496) (lf 14161436819) (lf 14161436819)) (node (lf 16711622809) (lf 1004411581171810364) (lf 16711622809) (lf 16711622809)) (node (lf 17248821469) (lf 828755793682972708) (lf 17248821469) (lf 17248821469)) (lf 3375385)) (node (node (lf 18143888187405) (lf 1008908577555300398) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821735768226848834) (lf 6567707497755597504520) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13282196222757368004680) (lf 8117414162626811232298) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3342675)) (node (node (lf 10773348927598900822020) (lf 1117015860944175200) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5302214727) (lf 9003056017858387312648) (lf 5302214727) (lf 5302214727)) (node (lf 16980549875) (lf 9003056046445689634876) (lf 16980549875) (lf 16980549875)) (lf 109962102112272)))) (node (node (node (node (lf 155655) (lf 89620667564060) (lf 155655) (lf 155655)) (node (lf 90068884478223274941366282) (lf 945830694914506760) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 598033) (lf 945832893064970252) (lf 598033) (lf 598033)) (node (lf 16577650871) (lf 8707908158857985982556) (lf 16577650871) (lf 16577650871))) (node (node (lf 5033271307) (lf 117653515894800) (lf 5033271307) (lf 5033271307)) (node (lf 846777897163571348) (lf 115455096930340) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 121510733439179) (lf 9002776801278559600660) (lf 121510733439179) (lf 121510733439179)) (lf 974943)) (node (node (lf 5838675991) (lf 1116978477548290076) (lf 5838675991) (lf 5838675991)) (node (lf 33539064504365) (lf 990900776048754758) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892515) (lf 1062950674377408548) (lf 1892515) (lf 1892515)) (lf 3162411)) (node (node (lf 8117288054694580748428) (lf 8265105214304626065460) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7047028805) (lf 1062924286098178056) (lf 7047028805) (lf 7047028805)) (node (lf 15772246187) (lf 9002857882564526833714) (lf 15772246187) (lf 15772246187)) (lf 3309929))) (node (node (node (lf 872488965) (lf 819754099167117364) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 1004400582834143244) (lf 59926403915789) (lf 59926403915789)) (node (lf 8929206034056095482002) (lf 8560054939110678544396) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 17249018089)) (node (node (lf 1946296333) (lf 1135007169977434128) (lf 1946296333) (lf 1946296333)) (node (lf 135801968418983) (lf 1004411579695415334) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605853) (lf 9002839851673342902292) (lf 68725718605853) (lf 68725718605853)) (lf 8658067553)) (node (node (lf 10330428900450345598984) (lf 123151745138732) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12685058205) (lf 1099000918181838922) (lf 12685058205) (lf 12685058205)) (node (lf 6778560549) (lf 1098987168514752548) (lf 6778560549) (lf 6778560549)) (lf 3522871)) (node (node (lf 1269911) (lf 927851481917931592) (lf 1269911) (lf 1269911)) (node (lf 129207314800843) (lf 8117396129536604045320) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 7305793459875714990136) (lf 16040943823) (lf 16040943823)) (lf 3424633))) (node (node (node (lf 1105927) (lf 109962102440008) (lf 1105927) (lf 1105927)) (node (lf 6863008549520194945170) (lf 1062972117002059788) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16443285653) (lf 7453331359479384997900) (lf 16443285653) (lf 16443285653)) (lf 9298289549712696230074)) (node (node (lf 1204243) (lf 1117015860944044048) (lf 1204243) (lf 1204243)) (node (lf 12416639157) (lf 1004411580500721714) (lf 12416639157) (lf 12416639157)) (node (lf 1135030266232520860) (lf 9002902902068126203924) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3326211)) (node (node (lf 6107389979) (lf 1117002666804314156) (lf 6107389979) (lf 6107389979)) (node (lf 680003) (lf 1099008059235991647) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 8560172046994641551398) (lf 16577798375) (lf 16577798375)) (lf 3342661)) (node (node (lf 1843361) (lf 1117005965339525198) (lf 1843361) (lf 1843361)) (node (lf 7315480589) (lf 8117459179931387346952) (lf 7315480589) (lf 7315480589)) (node (lf 16577880243) (lf 8560172059089269456956) (lf 16577880243) (lf 16577880243)) (lf 3441023))) (node (node (node (lf 1122313) (lf 85764994203664) (lf 1122313) (lf 1122313)) (node (lf 33538930286629) (lf 1044916484390510612) (lf 33538930286629) (lf 33538930286629)) (node (lf 1843401) (lf 9003074034455920082956) (lf 1843401) (lf 1843401)) (lf 141304224653501)) (node (node (lf 83417800140907063963435012) (lf 83570400280600) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 94902964506261946789871642) (lf 891820484734795844) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 876645) (lf 945849385739436068) (lf 876645) (lf 876645)) (lf 3391773)) (node (node (lf 51131384569869) (lf 1135017065582231598) (lf 51131384569869) (lf 51131384569869)) (node (lf 118211393167559) (lf 7305577260705321746440) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712016101) (lf 8707746001783609655338) (lf 16712016101) (lf 16712016101)) (lf 3359067)) (node (node (lf 56628003266567) (lf 122606687084582) (lf 56628003266567) (lf 56628003266567)) (node (lf 113813078204559) (lf 6567707499954620760076) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980549861) (lf 8117477227315245695044) (lf 16980549861) (lf 16980549861)) (lf 10939662352)))) (node (node (node (node (lf 1204357) (lf 100066497314860) (lf 1204357) (lf 1204357)) (node (lf 128655344099490) (lf 1044909887320743944) (lf 128655344099490) (lf 128655344099490)) (node (lf 7584096329) (lf 1098955282677268492) (lf 7584096329) (lf 7584096329)) (lf 70926621122665)) (node (node (lf 9597722763) (lf 136347495268368) (lf 9597722763) (lf 9597722763)) (node (lf 1098981675520925844) (lf 127550328922148) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 120410684874907) (lf 7305712375291212873748) (lf 120410684874907) (lf 120410684874907)) (lf 2105591)) (node (node (lf 12282175639) (lf 8265123215508996046876) (lf 12282175639) (lf 12282175639)) (node (lf 68723570860077) (lf 1062972120894373958) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990819) (lf 990895278289027108) (lf 1990819) (lf 1990819)) (lf 3375405)) (node (node (lf 8117414157133615890572) (lf 1116991671688364084) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13490512069) (lf 8117333079141820743688) (lf 13490512069) (lf 13490512069)) (node (lf 68727060930605) (lf 9002893911361545863218) (lf 68727060930605) (lf 68727060930605)) (lf 3408241))) (node (node (node (lf 1409392645) (lf 98966986162228) (lf 1409392645) (lf 1409392645)) (node (lf 11068532865973856010252) (lf 1004410478438940684) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1728661) (lf 6936777489418304241676) (lf 1728661) (lf 1728661)) (lf 8389615707)) (node (node (lf 85771370446980) (lf 927851479636181008) (lf 85771370446980) (lf 85771370446980)) (node (lf 1107986675685277846) (lf 1062972118746890278) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 8389369885) (lf 7748479269057321205780) (lf 8389369885) (lf 8389369885)) (lf 17249050873)) (node (node (lf 10268893321) (lf 1008905279020367916) (lf 10268893321) (lf 10268893321)) (node (lf 516155) (lf 1062964968028889170) (lf 516155) (lf 516155)) (node (lf 16443613413) (lf 1062970465587003428) (lf 16443613413) (lf 16443613413)) (lf 3391803)) (node (node (lf 1826967) (lf 8265123239698251857992) (lf 1826967) (lf 1826967)) (node (lf 1053955576127045770) (lf 7231970428395444469768) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584194665) (lf 8707746009480191049784) (lf 7584194665) (lf 7584194665)) (lf 3187075))) (node (node (node (lf 4764803079) (lf 123156241973344) (lf 4764803079) (lf 4764803079)) (node (lf 8929061901273685835922) (lf 122605478903828) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 47834326425623) (lf 9002857861673805905932) (lf 47834326425623) (lf 47834326425623)) (lf 68727329366109)) (node (node (lf 5570453523) (lf 1135043453861691408) (lf 5570453523) (lf 5570453523)) (node (lf 12416639129) (lf 1004410481391730744) (lf 12416639129) (lf 12416639129)) (node (lf 778327) (lf 8707854076080038838292) (lf 778327) (lf 778327)) (lf 3211529)) (node (node (lf 14698127515) (lf 1008926169741606956) (lf 14698127515) (lf 14698127515)) (node (lf 1728707) (lf 6272523563778688778248) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 6936777505910978658346) (lf 16040911015) (lf 16040911015)) (lf 3293511)) (node (node (lf 352291) (lf 1008923971792142422) (lf 352291) (lf 352291)) (node (lf 893021) (lf 8117477194329896861704) (lf 893021) (lf 893021)) (node (lf 68727329415221) (lf 8117477222917199183932) (lf 68727329415221) (lf 68727329415221)) (lf 10939293712))) (node (node (node (lf 9740205138888510980100) (lf 900805692213133328) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 64325255864357) (lf 1099000914557960212) (lf 64325255864357) (lf 64325255864357)) (node (lf 1646745) (lf 846758097832935444) (lf 1646745) (lf 1646745)) (lf 139104127525053)) (node (node (lf 10182836931262867980292) (lf 927825093638864920) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103916399648923) (lf 945863680263340100) (lf 103916399648923) (lf 103916399648923)) (node (lf 942183) (lf 1098971775351734308) (lf 942183) (lf 942183)) (lf 3440927)) (node (node (lf 86322065875085) (lf 123152819290158) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486466157489772093634) (lf 8707529810309797806088) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315742795) (lf 9003074050948594499626) (lf 7315742795) (lf 7315742795)) (lf 3318163)) (node (node (lf 1035927981061849222) (lf 666607515869544456) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1071978770998050958) (lf 7453151215494289850380) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2023543) (lf 8707854102468317904964) (lf 2023543) (lf 2023543)) (lf 107212584615960)))) (node (node (node (node (lf 1204359) (lf 123156241842220) (lf 1204359) (lf 1204359)) (node (lf 33538124898341) (lf 1098953083654496264) (lf 33538124898341) (lf 33538124898341)) (node (lf 1728595) (lf 8707610877302113878028) (lf 1728595) (lf 1728595)) (lf 13872528070710259417144)) (node (node (lf 11476787339) (lf 7516569616) (lf 11476787339) (lf 11476787339)) (node (lf 31339772698647) (lf 134148203995172) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029609626) (lf 6936804515414115024916) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2056431)) (node (node (lf 14429905047) (lf 9298167905236374257692) (lf 14429905047) (lf 14429905047)) (node (lf 68723570810909) (lf 1004418179181199434) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852597349) (lf 891820483057057828) (lf 7852597349) (lf 7852597349)) (lf 3408175)) (node (node (lf 778267) (lf 8265123229802647207990) (lf 778267) (lf 778267)) (node (lf 13490512009) (lf 7231925392399170682888) (lf 13490512009) (lf 13490512009)) (node (lf 138554371817700) (lf 8707809056576439468082) (lf 138554371817700) (lf 138554371817700)) (lf 3178869))) (node (node (node (lf 4630683653) (lf 100066497790006) (lf 4630683653) (lf 4630683653)) (node (lf 1466419) (lf 1004413776973873164) (lf 1466419) (lf 1466419)) (node (lf 14161584277) (lf 7305739392490930634764) (lf 14161584277) (lf 14161584277)) (lf 16980599027)) (node (node (lf 10470137988) (lf 1135017065582231568) (lf 10470137988) (lf 10470137988)) (node (lf 31339772813337) (lf 1004411579963850794) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709890977949) (lf 9002857866071852417044) (lf 123709890977949) (lf 123709890977949)) (lf 2105593)) (node (node (lf 10268876937) (lf 1008906378532012076) (lf 10268876937) (lf 10268876937)) (node (lf 1548449) (lf 1044957723861254236) (lf 1548449) (lf 1548449)) (node (lf 1892455) (lf 1099008059235991588) (lf 1892455) (lf 1892455)) (lf 3522875)) (node (node (lf 6509830173) (lf 1117002666804641864) (lf 6509830173) (lf 6509830173)) (node (lf 761931) (lf 8560136001704948105224) (lf 761931) (lf 761931)) (node (lf 7852679251) (lf 8707773031077955321912) (lf 7852679251) (lf 7852679251)) (lf 3416479))) (node (node (node (lf 9597689991) (lf 1135043456478969976) (lf 9597689991) (lf 9597689991)) (node (lf 31339638579221) (lf 1004406080929234964) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430036119) (lf 8560172032700990390284) (lf 14430036119) (lf 14430036119)) (lf 114852675792889672658419772)) (node (node (lf 12013723795) (lf 83565971079192) (lf 12013723795) (lf 12013723795)) (node (lf 16711622837) (lf 1044936275599810616) (lf 16711622837) (lf 16711622837)) (node (lf 1827031) (lf 9003074038853966594068) (lf 1827031) (lf 1827031)) (lf 3195157)) (node (node (lf 14698373275) (lf 136347495825452) (lf 14698373275) (lf 14698373275)) (node (lf 15369543813) (lf 8707493781512778776584) (lf 15369543813) (lf 15369543813)) (node (lf 1908841) (lf 8117396148228301717546) (lf 1908841) (lf 1908841)) (lf 3162451)) (node (node (lf 1466531) (lf 9150593986731289870426) (lf 1466531) (lf 1466531)) (node (lf 6241689613) (lf 8707809033486695284744) (lf 6241689613) (lf 6241689613)) (node (lf 13724918087124272316468) (lf 8707809062073997606972) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 10939105296))) (node (node (node (lf 10268778631) (lf 1116978477548142608) (lf 10268778631) (lf 10268778631)) (node (lf 64325524299797) (lf 122607894986788) (lf 64325524299797) (lf 64325524299797)) (node (lf 16711950489) (lf 1098959680723779604) (lf 16711950489) (lf 16711950489)) (lf 9445872513899808129212)) (node (node (lf 12147925139) (lf 1008889886931681304) (lf 12147925139) (lf 12147925139)) (node (lf 102816351084699) (lf 1044942872669577284) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 990889780730806308) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178789)) (node (node (lf 103914654638229) (lf 7600959377255090946100) (lf 103914654638229) (lf 103914654638229)) (node (lf 8486466157489704943750) (lf 801715503818375176) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 8117396152626348228658) (lf 16040960235) (lf 16040960235)) (lf 3514795)) (node (node (lf 12416508041) (lf 122604673597448) (lf 12416508041) (lf 12416508041)) (node (lf 794703) (lf 747674506507878412) (lf 794703) (lf 794703)) (node (lf 7986896951) (lf 8560235114981610897478) (lf 7986896951) (lf 7986896951)) (lf 89620399128600))))) (node (node (node (node (node (lf 90117) (lf 819744752848519196) (lf 90117) (lf 90117)) (node (lf 32438747504683) (lf 891787499385962504) (lf 32438747504683) (lf 32438747504683)) (node (lf 7583948817) (lf 882782497342259212) (lf 7583948817) (lf 7583948817)) (node (lf 16577880247) (lf 8707854105766852788298) (lf 16577880247) (lf 16577880247))) (node (node (lf 900803497552822404) (lf 102258474057744) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 134702859460787) (lf 122608834625572) (lf 134702859460787) (lf 134702859460787)) (node (lf 50033349713947) (lf 6789167512429386874900) (lf 50033349713947) (lf 50033349713947)) (lf 1007735)) (node (node (lf 6641530511650192507012) (lf 85769423519772) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1126003273486385306) (lf 1099000917779185732) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1876131) (lf 882806686598234148) (lf 1876131) (lf 1876131)) (lf 3162407)) (node (node (lf 121508719730837) (lf 7896134304032744914996) (lf 121508719730837) (lf 121508719730837)) (node (lf 7047028807) (lf 909801896485879816) (lf 7047028807) (lf 7047028807)) (node (lf 16040943787) (lf 7453331380370105925682) (lf 16040943787) (lf 16040943787)) (lf 3342691))) (node (node (node (lf 1335443) (lf 109962102112302) (lf 1335443) (lf 1335443)) (node (lf 59926403964941) (lf 122604942032908) (lf 59926403964941) (lf 59926403964941)) (node (lf 14698602707) (lf 7305676342096147333132) (lf 14698602707) (lf 14698602707)) (lf 17249018101)) (node (node (lf 1155085) (lf 1008905279020367888) (lf 1155085) (lf 1155085)) (node (lf 101717107957927) (lf 1004406082137194534) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555816989) (lf 8117396136133673811988) (lf 53332555816989) (lf 53332555816989)) (lf 1153058960071049438)) (node (node (lf 18143619751945) (lf 102258474074156) (lf 18143619751945) (lf 18143619751945)) (node (lf 16980091067) (lf 1062960569982378058) (lf 16980091067) (lf 16980091067)) (node (lf 7315693605) (lf 1098986069003108388) (lf 7315693605) (lf 7315693605)) (lf 3227955)) (node (node (lf 1319063) (lf 1116994970223247418) (lf 1319063) (lf 1319063)) (node (lf 1044945627757707400) (lf 6936804508817045258248) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16913375460) (lf 8117414170323392626744) (lf 16913375460) (lf 16913375460)) (lf 3252619))) (node (node (node (lf 10000375941) (lf 1116994973108994106) (lf 10000375941) (lf 10000375941)) (node (lf 102816619602099) (lf 1044912086343999500) (lf 102816619602099) (lf 102816619602099)) (node (lf 1613973) (lf 8707691942095406694412) (lf 1613973) (lf 1613973)) (lf 16846315707)) (node (node (lf 13892706439) (lf 1008926169741606928) (lf 13892706439) (lf 13892706439)) (node (lf 1405189058262908980) (lf 846774592856358962) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 15101304989) (lf 9002893894868871446548) (lf 15101304989) (lf 15101304989)) (lf 3285391)) (node (node (lf 1269787) (lf 963880277192015916) (lf 1269787) (lf 1269787)) (node (lf 565315) (lf 1062977062656868447) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 6789203551122010554406) (lf 7449927719) (lf 7449927719)) (lf 3195205)) (node (node (lf 1319069) (lf 1008919573745631310) (lf 1319069) (lf 1319069)) (node (lf 5033730061) (lf 8707745983091911983112) (lf 5033730061) (lf 5033730061)) (node (lf 16846332147) (lf 9003074058645175894072) (lf 16846332147) (lf 16846332147)) (lf 3359103))) (node (node (node (lf 11208417415) (lf 1008889885857349648) (lf 11208417415) (lf 11208417415)) (node (lf 29140480991253) (lf 1004413777510744084) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761433) (lf 8707773006888699510796) (lf 1761433) (lf 1761433)) (lf 139105067180221)) (node (node (lf 1220629) (lf 83570400264216) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 1004423675799896124) (lf 1531963) (lf 1531963)) (node (lf 15101304993) (lf 846770192460890148) (lf 15101304993) (lf 15101304993)) (lf 3424537)) (node (node (lf 33537050976269) (lf 102262098051118) (lf 33537050976269) (lf 33537050976269)) (node (lf 98530627489893313900199942) (lf 6789068426640514777096) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282196226605860028488) (lf 8560136020396645777450) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3359063)) (node (node (lf 88255274414894044026257412) (lf 1135030259722092640) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 61028197556295) (lf 9003074032256896827400) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104933028069) (lf 9003074060844199149628) (lf 139104933028069) (lf 139104933028069)) (lf 113254932439056)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116982328255512604) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884532266470469812234) (lf 990866690986729480) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 925793) (lf 990868890009763852) (lf 925793) (lf 925793)) (node (lf 9150697582724241866934) (lf 9003074078436385194076) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 2885804043) (lf 119852807585808) (lf 2885804043) (lf 2885804043)) (node (lf 1098981675520925874) (lf 122609640030244) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 138003542139083) (lf 6789203541226405904404) (lf 138003542139083) (lf 138003542139083)) (lf 909407)) (node (node (lf 5838659591) (lf 819740901605031964) (lf 5838659591) (lf 5838659591)) (node (lf 33539064504349) (lf 1004423676470984774) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990891) (lf 1098979471933243428) (lf 1990891) (lf 1990891)) (lf 3244331)) (node (node (lf 8117414157133615939732) (lf 8265123228703135580212) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4899512329) (lf 1098953083654012936) (lf 4899512329) (lf 4899512329)) (node (lf 1941613) (lf 7305793456577180106802) (lf 1941613) (lf 1941613)) (lf 3342697))) (node (node (node (lf 1409359877) (lf 837768497676632116) (lf 1409359877) (lf 1409359877)) (node (lf 59927477723149) (lf 846753702135431180) (lf 59927477723149) (lf 59927477723149)) (node (lf 1810643) (lf 8707628891700623392780) (lf 1810643) (lf 1810643)) (lf 16712016057)) (node (node (lf 3020038157) (lf 900822184887795728) (lf 3020038157) (lf 3020038157)) (node (lf 135801968320663) (lf 1004413778718703654) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389402717) (lf 7231970434992514236436) (lf 8389402717) (lf 8389402717)) (lf 8658034801)) (node (node (lf 84122774184073) (lf 136347495284780) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980091061) (lf 990907373118521426) (lf 16980091061) (lf 16980091061)) (node (lf 15906709733) (lf 990902974870536228) (lf 15906709733) (lf 15906709733)) (lf 3211577)) (node (node (lf 1269903) (lf 8043744296414825070664) (lf 1269903) (lf 1269903)) (node (lf 120410416439435) (lf 8560117987306438590472) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911055) (lf 7453367412465659838520) (lf 16040911055) (lf 16040911055)) (lf 3449251))) (node (node (node (lf 1006706695) (lf 119857707090010) (lf 1006706695) (lf 1006706695)) (node (lf 8929061901273753084066) (lf 1098955282677751820) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1098999269451923604) (lf 8117414146134136815628) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 2072701)) (node (node (lf 3422724115) (lf 1135030259721961488) (lf 3422724115) (lf 3422724115)) (node (lf 1515703) (lf 1004423675128807474) (lf 1515703) (lf 1515703)) (node (lf 1826911) (lf 8707773011286746021908) (lf 1826911) (lf 1826911)) (lf 3350935)) (node (node (lf 10537361555) (lf 1135017065582231596) (lf 10537361555) (lf 10537361555)) (node (lf 1614019) (lf 1099008066416705644) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 8707745999584586399782) (lf 15638257863) (lf 15638257863)) (lf 3162439)) (node (node (lf 1335331) (lf 8265123247394833252438) (lf 1335331) (lf 1335331)) (node (lf 761925) (lf 8560181037701221892104) (lf 761925) (lf 761925)) (node (lf 16846315699) (lf 8707746011679214305340) (lf 16846315699) (lf 16846315699)) (lf 3473791))) (node (node (node (lf 40133852209157) (lf 810733698323546128) (lf 40133852209157) (lf 40133852209157)) (node (lf 33538930286613) (lf 1062930883168428052) (lf 33538930286613) (lf 33538930286613)) (node (lf 2040033) (lf 765693303332306964) (lf 2040033) (lf 2040033)) (lf 139104664527069)) (node (node (lf 10182728842672787832836) (lf 7600869289869380583448) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 94905178124558541550665754) (lf 1004411581708681284) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942181) (lf 990885382684229668) (lf 942181) (lf 942181)) (lf 3522845)) (node (node (lf 85837127537679366701088780) (lf 1008923970718318638) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 127007486189767) (lf 7453151213295266594824) (lf 127007486189767) (lf 127007486189767)) (node (lf 16712016073) (lf 8707755008982864412714) (lf 16712016073) (lf 16712016073)) (lf 3490139)) (node (node (lf 10847144907794593103878) (lf 122608834625599) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 131405532717199) (lf 6789068428839538032652) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980549813) (lf 8707773037675025088580) (lf 16980549813) (lf 16980549813)) (lf 136350381572112)))) (node (node (node (node (lf 1335429) (lf 102265520603180) (lf 1335429) (lf 1335429)) (node (lf 128654337392778) (lf 1062924286098661384) (lf 128654337392778) (lf 128654337392778)) (node (lf 6510157841) (lf 6272640659568023879692) (lf 6510157841) (lf 6510157841)) (lf 66528306077753)) (node (node (lf 10403029131) (lf 138546786959376) (lf 10403029131) (lf 10403029131)) (node (lf 1499191) (lf 129749620351012) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 8560090972305744085012) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105583)) (node (node (lf 14429659287) (lf 981870488190664732) (lf 14429659287) (lf 14429659287)) (node (lf 68723570860061) (lf 1098987168514957382) (lf 68723570860061) (lf 68723570860061)) (node (lf 8929278100447367282850) (lf 1044938474622779428) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391789)) (node (node (lf 778273) (lf 1135006070466281524) (lf 778273) (lf 778273)) (node (lf 128106595147973) (lf 8707628889501600137224) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584194605) (lf 8560181060790966075442) (lf 7584194605) (lf 7584194605)) (lf 3441009))) (node (node (node (lf 2483134469) (lf 1135006073083625524) (lf 2483134469) (lf 2483134469)) (node (lf 25841409253391) (lf 891789698409218060) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832787653) (lf 9002812825677532119052) (lf 14832787653) (lf 14832787653)) (lf 8389615675)) (node (node (lf 9463480452) (lf 1008916274136809488) (lf 9463480452) (lf 9463480452)) (node (lf 1107986675685179542) (lf 1099000915765919782) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12839492374438441861148) (lf 8117414150532183326740) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 17249050849)) (node (node (lf 88520954912905) (lf 98963563118636) (lf 88520954912905) (lf 88520954912905)) (node (lf 516151) (lf 1062972121699680338) (lf 516151) (lf 516151)) (node (lf 15906676933) (lf 1098999263142838308) (lf 15906676933) (lf 15906676933)) (lf 3440955)) (node (node (lf 999887088542466190) (lf 981894677446475848) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1053962173196812426) (lf 7453331357280361742344) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8657969257) (lf 9002893914660080746552) (lf 8657969257) (lf 8657969257)) (lf 3219847))) (node (node (node (lf 4764852231) (lf 1135030262339436640) (lf 4764852231) (lf 4764852231)) (node (lf 1482805) (lf 1004393986301149204) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248573974) (lf 7305793435686459179020) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 68727329366077)) (node (node (lf 10134659219) (lf 6862891440528599253016) (lf 10134659219) (lf 10134659219)) (node (lf 16711622839) (lf 1004411580903374904) (lf 16711622839) (lf 16711622839)) (node (lf 778319) (lf 9003001981259928535060) (lf 778319) (lf 778319)) (lf 3293449)) (node (node (lf 14698111123) (lf 123152819290156) (lf 14698111123) (lf 14698111123)) (node (lf 1613893) (lf 6936606350433440595976) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 9002812842170206535722) (lf 16577781959) (lf 16577781959)) (lf 3342663)) (node (node (lf 417827) (lf 9298167937122211463254) (lf 417827) (lf 417827)) (node (lf 761869) (lf 8707773004689676255240) (lf 761869) (lf 761869)) (node (lf 68727597867061) (lf 8560199080687033729084) (lf 68727597867061) (lf 68727597867061)) (lf 10939293740))) (node (node (node (lf 9740205143286557491204) (lf 981870486713761808) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 64325255864341) (lf 122606686879780) (lf 64325255864341) (lf 64325255864341)) (node (lf 2039961) (lf 882786895388770324) (lf 2039961) (lf 2039961)) (lf 9445872513900345131228)) (node (node (lf 10182836931263069331460) (lf 8265123213309972791320) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 138001394393267) (lf 1004418178778546244) (lf 138001394393267) (lf 138001394393267)) (node (lf 843843) (lf 828760191729549348) (lf 843843) (lf 843843)) (lf 3473695)) (node (node (lf 103914386186389) (lf 1117015860944044078) (lf 103914386186389) (lf 103914386186389)) (node (lf 7896134315035445444742) (lf 9002677715489687502856) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742763) (lf 6936804531906789441586) (lf 7315742763) (lf 7315742763)) (lf 3408225)) (node (node (lf 1515687) (lf 666607518017028104) (lf 1515687) (lf 1515687)) (node (lf 1071978770998018190) (lf 8117234002149041668108) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8121147495) (lf 8707908145663846449220) (lf 8121147495) (lf 8121147495)) (lf 810737553325326360)))) (node (node (node (node (lf 1335431) (lf 10939662380) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 1099000913752653832) (lf 24741897609229) (lf 24741897609229)) (node (lf 12470512453668972421186) (lf 6567806579146423091212) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 136905775554793)) (node (node (lf 13624270987) (lf 136347495284752) (lf 13624270987) (lf 13624270987)) (node (lf 30239992635415) (lf 134155384815652) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956382669815962) (lf 7231952420594004721684) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056415)) (node (node (lf 7896026202252887867526) (lf 1116978477548830748) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 68723570745373) (lf 990902975072010314) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047258181) (lf 909834881834975268) (lf 7047258181) (lf 7047258181)) (lf 3440943)) (node (node (lf 778263) (lf 9298140897932261146678) (lf 778263) (lf 778263)) (node (lf 128106595147913) (lf 7305712368694143107080) (lf 128106595147913) (lf 128106595147913)) (node (lf 138554371817700) (lf 9003001997752602951730) (lf 138554371817700) (lf 138554371817700)) (lf 3195253))) (node (node (node (lf 4630814725) (lf 1116992774085738550) (lf 4630814725) (lf 4630814725)) (node (lf 32439284441139) (lf 945832893937762316) (lf 32439284441139) (lf 32439284441139)) (node (lf 1810629) (lf 7453313345080875483148) (lf 1810629) (lf 1810629)) (lf 16980599019)) (node (node (lf 1140973579) (lf 1008919572671741968) (lf 1140973579) (lf 1140973579)) (node (lf 66524279136309) (lf 1004413778987139114) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353243) (lf 7453367392674450538516) (lf 16980353243) (lf 16980353243)) (lf 2105569)) (node (node (lf 12416393365) (lf 1116992771199516716) (lf 12416393365) (lf 12416393365)) (node (lf 2105533) (lf 1062970465587028060) (lf 2105533) (lf 2105533)) (node (lf 7449944167) (lf 6567806593440074252326) (lf 7449944167) (lf 7449944167)) (lf 3277117)) (node (node (lf 2214797329) (lf 1135017065582559304) (lf 2214797329) (lf 2214797329)) (node (lf 893003) (lf 8707709954294892953608) (lf 893003) (lf 893003)) (node (lf 7852679219) (lf 8707809059874974351416) (lf 7852679219) (lf 7852679219)) (lf 3441021))) (node (node (node (lf 10134560903) (lf 702645106632753168) (lf 10134560903) (lf 10134560903)) (node (lf 64325255864371) (lf 882786897200971796) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798001593970114710) (lf 8707745985290935238668) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 114852675792889672658288700)) (node (node (lf 14161207443) (lf 810731499300421656) (lf 14161207443) (lf 14161207443)) (node (lf 12416622745) (lf 1099000916973879352) (lf 12416622745) (lf 12416622745)) (node (lf 1827023) (lf 765703198936973348) (lf 1827023) (lf 1827023)) (lf 3277077)) (node (node (lf 8043618171440365453450) (lf 1135043453861691436) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1026930679425286276) (lf 9002641686692668473352) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500755017) (lf 8707691958588081111082) (lf 66527500755017) (lf 66527500755017)) (lf 3195219)) (node (node (lf 10773132750418740527108) (lf 9298167939321234718810) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7315431437) (lf 8707854069482969071624) (lf 7315431437) (lf 7315431437)) (node (lf 13724936101522781798452) (lf 8707854098070271393852) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 98966985670672))) (node (node (node (lf 13490004103) (lf 1134992876326060048) (lf 13490004103) (lf 13490004103)) (node (lf 64324987297813) (lf 122608163455012) (lf 64324987297813) (lf 64324987297813)) (node (lf 1117015867253129368) (lf 6789149498030877360148) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 9335178535360133824700)) (node (node (lf 86321931657349) (lf 1116976278525575192) (lf 86321931657349) (lf 86321931657349)) (node (lf 138001260109995) (lf 1044957722250641476) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 1044932977064558628) (lf 1892581) (lf 1892581)) (lf 3195173)) (node (node (lf 103914654638221) (lf 8043681235024925491252) (lf 103914654638221) (lf 103914654638221)) (node (lf 1646665) (lf 828737101985251336) (lf 1646665) (lf 1646665)) (node (lf 16846266603) (lf 8560118010396182773810) (lf 16846266603) (lf 16846266603)) (lf 3539297)) (node (node (lf 1515657) (lf 1004393985495842824) (lf 1515657) (lf 1515657)) (node (lf 925775) (lf 765688905285795852) (lf 925775) (lf 925775)) (node (lf 7986798679) (lf 8707809067571555745862) (lf 7986798679) (lf 7986798679)) (lf 1116982327987077144))))) (node (node (node (node (node (lf 155653) (lf 837759151358033948) (lf 155653) (lf 155653)) (node (lf 58827026571307) (lf 1004411577682149384) (lf 58827026571307) (lf 58827026571307)) (node (lf 794697) (lf 891789696731217932) (lf 794697) (lf 794697)) (node (lf 16577781975) (lf 8707908153360427843666) (lf 16577781975) (lf 16577781975))) (node (node (lf 1138699) (lf 109955994976272) (lf 1138699) (lf 1138699)) (node (lf 134702322573461) (lf 111057050353700) (lf 134702322573461) (lf 134702322573461)) (node (lf 67626072694811) (lf 6936741465019331723284) (lf 67626072694811) (lf 67626072694811)) (lf 1007727)) (node (node (lf 1237015) (lf 900805692213280796) (lf 1237015) (lf 1237015)) (node (lf 1126002723126591642) (lf 1004413780866187334) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1925351) (lf 990893079265738788) (lf 1925351) (lf 1925351)) (lf 3309863)) (node (node (lf 121508719730829) (lf 8265069185507607035956) (lf 121508719730829) (lf 121508719730829)) (node (lf 4899528713) (lf 990866690986508296) (lf 4899528713) (lf 4899528713)) (node (lf 16846250187) (lf 8560136024794692288562) (lf 16846250187) (lf 16846250187)) (lf 3178857))) (node (node (node (lf 7158066364012550996100) (lf 123156241842222) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538124849165) (lf 1004393985764278284) (lf 33538124849165) (lf 33538124849165)) (node (lf 16309248211) (lf 7453250294686092181516) (lf 16309248211) (lf 16309248211)) (lf 16712114409)) (node (node (lf 1946263563) (lf 98963563118608) (lf 1946263563) (lf 1946263563)) (node (lf 101717107957911) (lf 882796792805621798) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369947) (lf 8560117993903508357140) (lf 8389369947) (lf 8389369947)) (lf 8658067577)) (node (node (lf 31337759285257) (lf 109955994992684) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399665309) (lf 1062972121162809418) (lf 103916399665309) (lf 103916399665309)) (node (lf 7852564549) (lf 1044943972181000228) (lf 7852564549) (lf 7852564549)) (lf 3359031)) (node (node (lf 1319055) (lf 7896134315027861192776) (lf 1319055) (lf 1319055)) (node (lf 1663051) (lf 7231952413996934955016) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 8707709980683172020280) (lf 7584210991) (lf 7584210991)) (lf 3375481))) (node (node (node (lf 13221601413) (lf 1135009371618508858) (lf 13221601413) (lf 13221601413)) (node (lf 133602945179827) (lf 1044957718492545036) (lf 133602945179827) (lf 133602945179827)) (node (lf 2007189) (lf 9002839847275296391180) (lf 2007189) (lf 2007189)) (lf 16846250203)) (node (node (lf 113259295359110) (lf 1135026961187029008) (lf 113259295359110) (lf 113259295359110)) (node (lf 1405189058262892568) (lf 882803389875388466) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 139103322218653) (lf 8117459186528457113620) (lf 139103322218653) (lf 139103322218653)) (lf 3293443)) (node (node (lf 3959660571) (lf 1008916274136809516) (lf 3959660571) (lf 3959660571)) (node (lf 581699) (lf 1062977070374420584) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 9002812839971183280166) (lf 6912794663) (lf 6912794663)) (lf 3260741)) (node (node (lf 15100813469) (lf 9150593980134220103758) (lf 15100813469) (lf 15100813469)) (node (lf 7315628107) (lf 7453376393276635529224) (lf 7315628107) (lf 7315628107)) (node (lf 16443662547) (lf 7453367414664683094076) (lf 16443662547) (lf 16443662547)) (lf 3383707))) (node (node (node (lf 13355901063) (lf 83570400100368) (lf 13355901063) (lf 13355901063)) (node (lf 64324987412517) (lf 990873288258060308) (lf 64324987412517) (lf 64324987412517)) (node (lf 16711950551) (lf 8707854071681992327180) (lf 16711950551) (lf 16711950551)) (lf 141304224719085)) (node (node (lf 29138736029715) (lf 1116976278525018136) (lf 29138736029715) (lf 29138736029715)) (node (lf 33539064487979) (lf 1044938474623066172) (lf 33539064487979) (lf 33539064487979)) (node (lf 1153045214564941984) (lf 882798990016725028) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3490073)) (node (node (lf 51129237020685) (lf 1116994970222805038) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217785703672605851654) (lf 6936642379230459625480) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016103) (lf 8707709972986590625834) (lf 16712016103) (lf 16712016103)) (lf 3424599)) (node (node (lf 1368103) (lf 1135043453861691504) (lf 1368103) (lf 1368103)) (node (lf 43435743043599) (lf 666609713080860684) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980582645) (lf 8560181070686570725444) (lf 16980582645) (lf 16980582645)) (lf 119857706909712)))) (node (node (node (node (lf 1106053) (lf 1134996726765027356) (lf 1106053) (lf 1106053)) (node (lf 129205167022219) (lf 990866691188293640) (lf 129205167022219) (lf 129205167022219)) (node (lf 794641) (lf 1044912086343516172) (lf 794641) (lf 794641)) (node (lf 2039929) (lf 9003074085033454960744) (lf 2039929) (lf 2039929))) (node (node (lf 2885902347) (lf 123151745122320) (lf 2885902347) (lf 2885902347)) (node (lf 1098979476296319124) (lf 120952655151140) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 121510733373595) (lf 6936777493816350752788) (lf 121510733373595) (lf 121510733373595)) (lf 115457138689183988937637950)) (node (node (lf 5838921751) (lf 7379535384781250838556) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860085) (lf 1044943972181205062) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925315) (lf 882808885621522468) (lf 1925315) (lf 1925315)) (lf 3309867)) (node (node (lf 8117414157133615939724) (lf 1008905280094470196) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 57729259970569) (lf 9002758780282980319240) (lf 57729259970569) (lf 57729259970569)) (node (lf 8389501035) (lf 8560172053591711318066) (lf 8389501035) (lf 8389501035)) (lf 3285391))) (node (node (node (lf 2483101701) (lf 981883685752750132) (lf 2483101701) (lf 2483101701)) (node (lf 11068532865973856059428) (lf 1004406080392364044) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1728709) (lf 9002776796880513089548) (lf 1728709) (lf 1728709)) (lf 9445854497302812360888)) (node (node (lf 3020136461) (lf 1008908577555300368) (lf 3020136461) (lf 3020136461)) (node (lf 828762948696850582) (lf 1004418176765280294) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6510321693) (lf 7305757411287486660628) (lf 6510321693) (lf 6510321693)) (lf 8658034785)) (node (node (lf 101715094462613) (lf 138546786975788) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980091037) (lf 1004423677276291154) (lf 16980091037) (lf 16980091037)) (node (lf 16443580645) (lf 1062960569982205988) (lf 16443580645) (lf 16443580645)) (lf 3277113)) (node (node (lf 1826971) (lf 8265105225299742343240) (lf 1826971) (lf 1826971)) (node (lf 1053962173398212802) (lf 8707691939896383438856) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 131407344877774) (lf 8117450199120411656248) (lf 131407344877774) (lf 131407344877774)) (lf 3473785))) (node (node (node (lf 1543577607) (lf 1135026963804553306) (lf 1543577607) (lf 1543577607)) (node (lf 8929043885775664726162) (lf 1099000914021089292) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 8560136003903971360780) (lf 1761367) (lf 1761367)) (lf 68727732084829)) (node (node (lf 5570207763) (lf 136347495825424) (lf 5570207763) (lf 5570207763)) (node (lf 12416639129) (lf 1062972119552196658) (lf 12416639129) (lf 12416639129)) (node (lf 794719) (lf 9002920916466635718676) (lf 794719) (lf 794719)) (lf 3457287)) (node (node (lf 10537361547) (lf 1008919572671741996) (lf 10537361547) (lf 10537361547)) (node (lf 1630403) (lf 5460866824533992112136) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 9003074048749571244070) (lf 15638257831) (lf 15638257831)) (lf 3211591)) (node (node (lf 303139) (lf 981902374027870294) (lf 303139) (lf 303139)) (node (lf 892997) (lf 8707754990291166740488) (lf 892997) (lf 892997)) (node (lf 16309182643) (lf 9002893916859104002108) (lf 16309182643) (lf 16309182643)) (lf 3506559))) (node (node (node (lf 40133852274697) (lf 819740897712504848) (lf 40133852274697) (lf 40133852274697)) (node (lf 64325524332597) (lf 1062972117538930708) (lf 64325524332597) (lf 64325524332597)) (node (lf 1843353) (lf 801722100888141844) (lf 1843353) (lf 1843353)) (lf 139104664527037)) (node (node (lf 10182836931263069331474) (lf 900803495874592792) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 94905178124558541550600218) (lf 909834883244310596) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 827459) (lf 1044928579017981988) (lf 827459) (lf 827459)) (lf 3359007)) (node (node (lf 85837127663781805736280084) (lf 117655261069358) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 113812943986823) (lf 8117233999950018412552) (lf 113812943986823) (lf 113812943986823)) (node (lf 1117020816129425608) (lf 8707854088174666743850) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3293533)) (node (node (lf 10847144912192639614982) (lf 630578720997998600) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1071978770998051014) (lf 6936642381429482881036) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443547829) (lf 8560235113882099269700) (lf 16443547829) (lf 16443547829)) (lf 138549404860432)))) (node (node (node (node (lf 1597573) (lf 117658683621420) (lf 1597573) (lf 1597573)) (node (lf 1053944578863022218) (lf 1062972116733624328) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7583899665) (lf 6936723446222775697420) (lf 7583899665) (lf 7583899665)) (lf 113643749955258445950943288)) (node (node (lf 11476770955) (lf 102258474074128) (lf 11476770955) (lf 11476770955)) (node (lf 31339772796967) (lf 129749620613156) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191345281055680184474) (lf 8707664924895688933396) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2105567)) (node (node (lf 12282159251) (lf 9298140883638609985564) (lf 12282159251) (lf 12282159251)) (node (lf 33538661785629) (lf 1099000917913403462) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876069) (lf 1062952873400696868) (lf 1876069) (lf 1876069)) (lf 3457325)) (node (node (lf 221207) (lf 8265069186607118663734) (lf 221207) (lf 221207)) (node (lf 110514274869385) (lf 9002776794681489833992) (lf 110514274869385) (lf 110514274869385)) (node (lf 8389501029) (lf 9002902918560800620594) (lf 8389501029) (lf 8389501029)) (lf 3457393))) (node (node (node (lf 4630618117) (lf 837769597188259894) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567594852366) (lf 1004411577950584844) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16443482323) (lf 6936804511016068513804) (lf 16443482323) (lf 16443482323)) (lf 8255332411)) (node (node (lf 10470137994) (lf 109958679560208) (lf 10470137994) (lf 10470137994)) (node (lf 1107986125593821334) (lf 882798991828877354) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101305051) (lf 8560136008302017871892) (lf 15101305051) (lf 15101305051)) (lf 2105597)) (node (node (lf 101715631349909) (lf 1135006070465789996) (lf 101715631349909) (lf 101715631349909)) (node (lf 516143) (lf 1098993765584724050) (lf 516143) (lf 516143)) (node (lf 16443547845) (lf 1062977062656868388) (lf 16443547845) (lf 16443547845)) (lf 3473723)) (node (node (lf 2214830105) (lf 1008916275210747976) (lf 2214830105) (lf 2214830105)) (node (lf 8634058124478159274122) (lf 7748479262460251439112) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242088) (lf 8560181064089500958776) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3375485))) (node (node (node (lf 4765048839) (lf 136350381572208) (lf 4765048839) (lf 4765048839)) (node (lf 33538930286643) (lf 1004396185324437524) (lf 33538930286643) (lf 33538930286643)) (node (lf 14430134471) (lf 7453367388276404027404) (lf 14430134471) (lf 14430134471)) (lf 68727329235005)) (node (node (lf 10403094675) (lf 702645112269930520) (lf 10403094675) (lf 10403094675)) (node (lf 1515701) (lf 1004418177973239864) (lf 1515701) (lf 1515701)) (node (lf 1843423) (lf 8707908119275567382548) (lf 1843423) (lf 1843423)) (lf 3326217)) (node (node (lf 12550627467) (lf 1117015860944044076) (lf 12550627467) (lf 12550627467)) (node (lf 11953940559313576148996) (lf 7231754255613330292744) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781927) (lf 6936804527508742930474) (lf 16577781927) (lf 16577781927)) (lf 3162443)) (node (node (lf 1368227) (lf 1117010363386036310) (lf 1368227) (lf 1368227)) (node (lf 892941) (lf 9002920909869565952008) (lf 892941) (lf 892941)) (node (lf 66528306044981) (lf 8707773033276978577468) (lf 66528306044981) (lf 66528306044981)) (lf 89620398407696))) (node (node (node (lf 9740205143287027277830) (lf 1008892084880637968) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 33538661720085) (lf 122606955348004) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711950537) (lf 1044916484390027284) (lf 16711950537) (lf 16711950537)) (lf 9445872513900345131196)) (node (node (lf 86321931657363) (lf 981868289167409176) (lf 86321931657363) (lf 86321931657363)) (node (lf 103916399583387) (lf 990899676537126980) (lf 103916399583387) (lf 103916399583387)) (node (lf 843811) (lf 846774590507466788) (lf 843811) (lf 843811)) (lf 3490079)) (node (node (lf 103914386186381) (lf 136347495825454) (lf 103914386186381) (lf 103914386186381)) (node (lf 8486430125394151096454) (lf 747672307484622856) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960491) (lf 7231952437086679138354) (lf 7449960491) (lf 7449960491)) (lf 3440993)) (node (node (lf 1368201) (lf 1004384089891045384) (lf 1368201) (lf 1368201)) (node (lf 8781650092016033906830) (lf 8707529812508821061644) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147479) (lf 9003056050843736145988) (lf 8121147479) (lf 8121147479)) (lf 819744752580083736)))) (node (node (node (node (lf 1204363) (lf 136350381572140) (lf 1204363) (lf 1204363)) (node (lf 59926403964965) (lf 666609717040283660) (lf 59926403964965) (lf 59926403964965)) (node (lf 12470404365078690807826) (lf 6789167508031340363788) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 16712130805)) (node (node (lf 11476885643) (lf 138546786975760) (lf 11476885643) (lf 11476885643)) (node (lf 65424633159703) (lf 1004396186532397094) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810525) (lf 7305739396888977145876) (lf 1810525) (lf 1810525)) (lf 2023663)) (node (node (lf 1253401) (lf 1134992876326748188) (lf 1253401) (lf 1253401)) (node (lf 11658900734477227950124) (lf 1004423676739420234) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 7047258149) (lf 990899676335603748) (lf 7047258149) (lf 7047258149)) (lf 3457327)) (node (node (lf 516111) (lf 900822187572265018) (lf 516111) (lf 516111)) (node (lf 15638012101) (lf 8117369107938839773192) (lf 15638012101) (lf 15638012101)) (node (lf 15906717924) (lf 9003056040948131495986) (lf 15906717924) (lf 15906717924)) (lf 3277173))) (node (node (node (lf 9463472261) (lf 1135007172595253302) (lf 9463472261) (lf 9463472261)) (node (lf 32439150206995) (lf 1004418175020449804) (lf 32439150206995) (lf 32439150206995)) (node (lf 2007261) (lf 7748461250260765179916) (lf 2007261) (lf 2007261)) (lf 16980599003)) (node (node (lf 3154255887) (lf 113257214492688) (lf 3154255887) (lf 3154255887)) (node (lf 66524279136281) (lf 945849386612178986) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832853149) (lf 8117450179329202356244) (lf 14832853149) (lf 14832853149)) (lf 3162371)) (node (node (lf 10805780617) (lf 900822184887795756) (lf 10805780617) (lf 10805780617)) (node (lf 1515681) (lf 1062972122370768988) (lf 1515681) (lf 1515681)) (node (lf 7986815079) (lf 6789167522324991524902) (lf 7986815079) (lf 7986815079)) (lf 3350935)) (node (node (lf 6509830169) (lf 8265105228598277226574) (lf 6509830169) (lf 6509830169)) (node (lf 614413) (lf 9002857859474782650376) (lf 614413) (lf 614413)) (node (lf 8255332435) (lf 8707854095871248138296) (lf 8255332435) (lf 8255332435)) (lf 3473789))) (node (node (node (lf 13355786375) (lf 83565836697616) (lf 13355786375) (lf 13355786375)) (node (lf 33538661834789) (lf 1004410478975811604) (lf 33538661834789) (lf 33538661834789)) (node (lf 1843415) (lf 9002893890470824935436) (lf 1843415) (lf 1843415)) (lf 114852675792889672121417788)) (node (node (lf 12013756563) (lf 819738698689380376) (lf 12013756563) (lf 12013756563)) (node (lf 1515673) (lf 882808887433527356) (lf 1515673) (lf 1515673)) (node (lf 1843297) (lf 1062940778772611108) (lf 1843297) (lf 1843297)) (lf 3293461)) (node (node (lf 1286173) (lf 100063074762798) (lf 1286173) (lf 1286173)) (node (lf 47834058006599) (lf 666607514057605128) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642313) (lf 9002839863767970807850) (lf 66528037642313) (lf 66528037642313)) (lf 3277139)) (node (node (lf 10773348927599370608674) (lf 1135026961187209306) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 7315628045) (lf 9003001974662858768392) (lf 7315628045) (lf 7315628045)) (node (lf 13724936103172250566708) (lf 9003002003250161090620) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 100066497314832))) (node (node (node (lf 10268778629) (lf 3087368208) (lf 10268778629) (lf 10268778629)) (node (lf 103916265447603) (lf 107758515421220) (lf 103916265447603) (lf 103916265447603)) (node (lf 1794139) (lf 6936723450620822208532) (lf 1794139) (lf 1794139)) (lf 9445872510601273245884)) (node (node (lf 10537345173) (lf 1134990677303492632) (lf 10537345173) (lf 10537345173)) (node (lf 846779546229620890) (lf 1062957271447494724) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1925349) (lf 1062947375842476068) (lf 1925349) (lf 1925349)) (lf 3260709)) (node (node (lf 121506840682637) (lf 900818889037381684) (lf 121506840682637) (lf 121506840682637)) (node (lf 4899528773) (lf 846751500763168776) (lf 4899528773) (lf 4899528773)) (node (lf 15906726091) (lf 8707691962986127622194) (lf 15906726091) (lf 15906726091)) (lf 3162467)) (node (node (lf 1908921) (lf 1004403881100640264) (lf 1908921) (lf 1908921)) (node (lf 647185) (lf 801717702841630732) (lf 647185) (lf 647185)) (node (lf 7986667575) (lf 8707908146763358076998) (lf 7986667575) (lf 7986667575)) (lf 1134996726496591896))))) (node (node (node (node (node (lf 90119) (lf 1008895937198424092) (lf 90119) (lf 90119)) (node (lf 58827831894059) (lf 1004413776705437704) (lf 58827831894059) (lf 58827831894059)) (node (lf 925769) (lf 909804095509135372) (lf 925769) (lf 925769)) (node (lf 16577781943) (lf 9003074072938827055186) (lf 16577781943) (lf 16577781943))) (node (node (lf 2885787659) (lf 113254932512784) (lf 2885787659) (lf 2885787659)) (node (lf 134702859460757) (lf 122609103093796) (lf 134702859460757) (lf 134702859460757)) (node (lf 104576584825608357357895706) (lf 8707628896098669903892) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 974959)) (node (node (lf 3691192343) (lf 85769423536156) (lf 3691192343) (lf 3691192343)) (node (lf 1548349) (lf 1004418178912763974) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 1044936275599491108) (lf 1990887) (lf 1990887)) (lf 3326247)) (node (node (lf 6936696433977169445004) (lf 927840486801653812) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 57729259986953) (lf 1044909887320260616) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846250155) (lf 8707709977384637136946) (lf 16846250155) (lf 16846250155)) (lf 3211625))) (node (node (node (lf 1089541) (lf 10939662382) (lf 1089541) (lf 1089541)) (node (lf 59927477723173) (lf 765688908842614796) (lf 59927477723173) (lf 59927477723173)) (node (lf 14698569875) (lf 8117333081340843999244) (lf 14698569875) (lf 14698569875)) (lf 16712114361)) (node (node (lf 24740957921293) (lf 100063074762768) (lf 24740957921293) (lf 24740957921293)) (node (lf 100617327796375) (lf 1004410480183771174) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869853) (lf 8707691946493453205524) (lf 6241869853) (lf 6241869853)) (lf 8658067569)) (node (node (lf 10330428900450345598996) (lf 117653515911212) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 139100906021021) (lf 1098989367538212938) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852564517) (lf 1062958370958917668) (lf 7852564517) (lf 7852564517)) (lf 3424567)) (node (node (lf 1826977) (lf 8265069196502723313736) (lf 1826977) (lf 1826977)) (node (lf 99740291233317385788735498) (lf 7305739390291907379208) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449927727) (lf 9002857885863061717048) (lf 7449927727) (lf 7449927727)) (lf 3408249))) (node (node (node (lf 13221666949) (lf 1008916278633300040) (lf 13221666949) (lf 13221666949)) (node (lf 133603213631667) (lf 1062926485121916940) (lf 133603213631667) (lf 133603213631667)) (node (lf 14832672917) (lf 7231970430594467725324) (lf 14832672917) (lf 14832672917)) (lf 16846119099)) (node (node (lf 1140957193) (lf 123152819290128) (lf 1140957193) (lf 1140957193)) (node (lf 12416639157) (lf 1004410480989077554) (lf 12416639157) (lf 12416639157)) (node (lf 16980353181) (lf 8707754996888236507156) (lf 16980353181) (lf 16980353181)) (lf 3318163)) (node (node (lf 6107144219) (lf 109958679560236) (lf 6107144219) (lf 6107144219)) (node (lf 614467) (lf 1099005860212703327) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 7231952430489609371686) (lf 16040927463) (lf 16040927463)) (lf 3293509)) (node (node (lf 1319065) (lf 9298167932724164952142) (lf 1319065) (lf 1319065)) (node (lf 6241738765) (lf 7748524298456525225992) (lf 6241738765) (lf 6241738765)) (node (lf 16443662515) (lf 8117450201319434911804) (lf 16443662515) (lf 16443662515)) (lf 3408255))) (node (node (node (lf 13356032135) (lf 85764859985936) (lf 13356032135) (lf 13356032135)) (node (lf 64324987412501) (lf 1004423673115541524) (lf 64324987412501) (lf 64324987412501)) (node (lf 14430052505) (lf 8707908114877520871436) (lf 14430052505) (lf 14430052505)) (lf 141304224653533)) (node (node (lf 29139004497941) (lf 1008889885857529880) (lf 29139004497941) (lf 29139004497941)) (node (lf 32439015923739) (lf 1099000917242314812) (lf 32439015923739) (lf 32439015923739)) (node (lf 843877) (lf 891806189405683748) (lf 843877) (lf 843877)) (lf 3375389)) (node (node (lf 51131384569877) (lf 1008916274136809518) (lf 51131384569877) (lf 51131384569877)) (node (lf 98531217821732469624815622) (lf 7231790284410349322248) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257865) (lf 7305793452179133595690) (lf 15638257865) (lf 15638257865)) (lf 3539287)) (node (node (lf 56628540203047) (lf 14965792804) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405532717255) (lf 6272559594774731063308) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712114357) (lf 8707755023276515573828) (lf 16712114357) (lf 16712114357)) (lf 123156241842192)))) (node (node (node (node (lf 1138821) (lf 98966985670700) (lf 1138821) (lf 1138821)) (node (lf 102266058326154) (lf 1004423672310235144) (lf 102266058326154) (lf 102266058326154)) (node (lf 925713) (lf 1062926485121433612) (lf 925713) (lf 925713)) (lf 66528440295481)) (node (node (lf 5033517067) (lf 7516553232) (lf 5033517067) (lf 5033517067)) (node (lf 1098981675319574676) (lf 122610311200804) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 138003407855819) (lf 7231925398996240449556) (lf 138003407855819) (lf 138003407855819)) (lf 2105595)) (node (node (lf 10268893319) (lf 900805694897848348) (lf 10268893319) (lf 10268893319)) (node (lf 33539064438813) (lf 1062958370959122502) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925283) (lf 909830483788398628) (lf 1925283) (lf 1925283)) (lf 3326251)) (node (node (lf 8117414155484147122316) (lf 9150593965840568942644) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7047028745) (lf 6936741458422261956616) (lf 7047028745) (lf 7047028745)) (node (lf 8389533805) (lf 8707746006181656166450) (lf 8389533805) (lf 8389533805)) (lf 3375473))) (node (node (node (lf 4630585349) (lf 1008905283517022260) (lf 4630585349) (lf 4630585349)) (node (lf 11068532865973856059404) (lf 882782499154460684) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 2007251) (lf 6789203536828359393292) (lf 2007251) (lf 2007251)) (lf 2056315)) (node (node (lf 85771370446980) (lf 102262098051088) (lf 85771370446980) (lf 85771370446980)) (node (lf 1107986675685277862) (lf 1004423674323501094) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 68725987057693) (lf 7453331363877431509012) (lf 68725987057693) (lf 68725987057693)) (lf 8657969249)) (node (node (lf 10268893333) (lf 900818886352863276) (lf 10268893333) (lf 10268893333)) (node (lf 1135011022429913244) (lf 1044950569250971730) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15638241477) (lf 1062964968028782628) (lf 15638241477) (lf 15638241477)) (lf 3359035)) (node (node (lf 1237135) (lf 963880278936961096) (lf 1237135) (lf 1237135)) (node (lf 981897982089117834) (lf 9002839845076273135624) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 70926084186217) (lf 8560172056890246201400) (lf 70926084186217) (lf 70926084186217)) (lf 3506553))) (node (node (node (lf 2617319431) (lf 123152819290147) (lf 2617319431) (lf 2617319431)) (node (lf 8929061900174174208146) (lf 81370236092436) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 65426781003847) (lf 8707709956493916209164) (lf 65426781003847) (lf 65426781003847)) (lf 70926889558109)) (node (node (lf 5570256915) (lf 138546787516432) (lf 5570256915) (lf 5570256915)) (node (lf 16711622839) (lf 882806688410271800) (lf 16711622839) (lf 16711622839)) (node (lf 778331) (lf 8707809040083765051412) (lf 778331) (lf 778331)) (lf 3178761)) (node (node (lf 12550643867) (lf 1008923970718318636) (lf 12550643867) (lf 12550643867)) (node (lf 1663171) (lf 630578717038575624) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 6789203553321033809962) (lf 16040911047) (lf 16040911047)) (lf 3260743)) (node (node (lf 319523) (lf 9150566962934502342742) (lf 319523) (lf 319523)) (node (lf 565261) (lf 9002902895471056437256) (lf 565261) (lf 565261)) (node (lf 2007157) (lf 8560181066288524214332) (lf 2007157) (lf 2007157)) (lf 3539327))) (node (node (node (lf 9739988966106397196292) (lf 837755296490422288) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 31339638464533) (lf 1098959680724262932) (lf 31339638464533) (lf 31339638464533)) (node (lf 2040009) (lf 828743699055018004) (lf 2040009) (lf 2040009)) (lf 139104664395965)) (node (node (lf 10182836929063844724740) (lf 8265069170114444247064) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916399648939) (lf 1004413780731969604) (lf 103916399648939) (lf 103916399648939)) (node (lf 876647) (lf 1062942977795899428) (lf 876647) (lf 876647)) (lf 3408159)) (node (node (lf 85837127663781805736280076) (lf 1117012562409111598) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127008023109831) (lf 8559955857719852957704) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925227) (lf 8707908131370195288106) (lf 1925227) (lf 1925227)) (lf 3342685)) (node (node (lf 15503646887) (lf 1004379691844468744) (lf 15503646887) (lf 15503646887)) (node (lf 999912930287337614) (lf 7231790286609372577804) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9298276040563618513076) (lf 8560280149878373056580) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 89620398571544)))) (node (node (node (node (lf 1138823) (lf 119857706909740) (lf 1138823) (lf 1138823)) (node (lf 1053944578863022218) (lf 1098953083654234120) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7584096273) (lf 7231871351402665394188) (lf 7584096273) (lf 7584096273)) (lf 13872528070710259515448)) (node (node (lf 13624254603) (lf 123151745138704) (lf 13624254603) (lf 13624254603)) (node (lf 31339772796951) (lf 129757338239012) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956933029675162) (lf 9002812830075578630164) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056439)) (node (node (lf 12282159239) (lf 1008892085954936860) (lf 12282159239) (lf 12282159239)) (node (lf 68723570810925) (lf 945866978798223434) (lf 68723570810925) (lf 68723570810925)) (node (lf 7315726437) (lf 1098981670956531748) (lf 7315726437) (lf 7315726437)) (lf 3359023)) (node (node (lf 221199) (lf 8265105215404137693238) (lf 221199) (lf 221199)) (node (lf 15638012103) (lf 6789203534629336137736) (lf 15638012103) (lf 15638012103)) (node (lf 8389500973) (lf 9002920932959310135346) (lf 8389500973) (lf 8389500973)) (lf 3482023))) (node (node (node (lf 2483200005) (lf 900819991971561526) (lf 2483200005) (lf 2483200005)) (node (lf 11142328850567594819598) (lf 909804096918732812) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832787605) (lf 7231952416195958210572) (lf 14832787605) (lf 14832787605)) (lf 8255135803)) (node (node (lf 85771370446980) (lf 1117002666804314128) (lf 85771370446980) (lf 85771370446980)) (node (lf 1515577) (lf 1004410480452206634) (lf 1515577) (lf 1515577)) (node (lf 139103322218715) (lf 8707709960891962720276) (lf 139103322218715) (lf 139103322218715)) (lf 17249018081)) (node (node (lf 10805780629) (lf 900819985864507436) (lf 10805780629) (lf 10805780629)) (node (lf 1548473) (lf 1044956066809110620) (lf 1548473) (lf 1548473)) (node (lf 1099008067021611204) (lf 1099005860212703268) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3506491)) (node (node (lf 2214830097) (lf 9298167929425630068808) (lf 2214830097) (lf 2214830097)) (node (lf 614469) (lf 8117414143935113560072) (lf 614469) (lf 614469)) (node (lf 1990771) (lf 8117477220718175928376) (lf 1990771) (lf 1990771)) (lf 3391869))) (node (node (node (lf 79187223900077411688054791) (lf 138549404860528) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 31339638579237) (lf 1004403881905946644) (lf 31339638579237) (lf 31339638579237)) (node (lf 16577650887) (lf 8117450174931155845132) (lf 16577650887) (lf 16577650887)) (lf 68726792364093)) (node (node (lf 12013707411) (lf 9297861658262689251352) (lf 12013707411) (lf 12013707411)) (node (lf 12416622745) (lf 1004423675531460664) (lf 12416622745) (lf 12416622745)) (node (lf 1827035) (lf 9003056024455457079316) (lf 1827035) (lf 1827035)) (lf 3178773)) (node (node (lf 14698111115) (lf 1135030259721961516) (lf 14698111115) (lf 14698111115)) (node (lf 13490495621) (lf 8117197971152999383048) (lf 13490495621) (lf 13490495621)) (node (lf 15503777959) (lf 7231952432688632627242) (lf 15503777959) (lf 15503777959)) (lf 3195211)) (node (node (lf 1400995) (lf 1008926170815397978) (lf 1400995) (lf 1400995)) (node (lf 7315628101) (lf 8560235080896750436360) (lf 7315628101) (lf 7315628101)) (node (lf 68727329300533) (lf 9002920938456868274236) (lf 68727329300533) (lf 68727329300533)) (lf 89620666875920))) (node (node (node (lf 9740205143287027277828) (lf 85769423388688) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 64325524299813) (lf 122607492284452) (lf 64325524299813) (lf 64325524299813)) (node (lf 15101141145) (lf 1062930883167944724) (lf 15101141145) (lf 15101141145)) (lf 9445872513900345000124)) (node (node (lf 10537312403) (lf 9298140881439586730008) (lf 10537312403) (lf 10537312403)) (node (lf 138001394393259) (lf 1004423676336767044) (lf 138001394393259) (lf 138001394393259)) (node (lf 942187) (lf 882803388063301668) (lf 942187) (lf 942187)) (lf 3522847)) (node (node (lf 88521223348365) (lf 138546787516462) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486466154191170060422) (lf 765686706262540296) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7181262891) (lf 7305739413381651562546) (lf 7181262891) (lf 7181262891)) (lf 3490145)) (node (node (lf 1908903) (lf 74773166325768) (lf 1908903) (lf 1908903)) (node (lf 647241) (lf 9002677717688710758412) (lf 647241) (lf 647241)) (node (lf 8121147447) (lf 9003074065242245660740) (lf 8121147447) (lf 8121147447)) (lf 837759151089598488)))) (node (node (node (node (lf 1335435) (lf 136352529055788) (lf 1335435) (lf 1335435)) (node (lf 33538124898317) (lf 1004384090159480844) (lf 33538124898317) (lf 33538124898317)) (node (lf 12470512451469747699730) (lf 6936741460621285212172) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 16712130793)) (node (node (lf 13624369291) (lf 900818886352863248) (lf 13624369291) (lf 13624369291)) (node (lf 93696104730989123407855638) (lf 1004400584578973734) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321755) (lf 7453313349478921994260) (lf 6510321755) (lf 6510321755)) (lf 2023647)) (node (node (lf 13745439023113) (lf 9298275991627431346204) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107381) (lf 1044946171204460618) (lf 12685107381) (lf 12685107381)) (node (lf 7852630117) (lf 1044942872669356068) (lf 7852630117) (lf 7852630117)) (lf 3506479)) (node (node (lf 86441664369572614215221262) (lf 8265105217603160948794) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13490495625) (lf 8560090965708674318344) (lf 13490495625) (lf 13490495625)) (node (lf 16913375466) (lf 9003074055346641010738) (lf 16913375466) (lf 16913375466)) (lf 3309941))) (node (node (node (lf 10000343173) (lf 1008908582051905594) (lf 10000343173) (lf 10000343173)) (node (lf 92487031301390908245950482) (lf 990868890211549196) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1810581) (lf 8117396131735627300876) (lf 1810581) (lf 1810581)) (lf 16980598971)) (node (node (lf 3154239495) (lf 1117005965339246608) (lf 3154239495) (lf 3154239495)) (node (lf 66524279119897) (lf 1004423674591936554) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103053766813) (lf 8560172037099036901396) (lf 139103053766813) (lf 139103053766813)) (lf 3187075)) (node (node (lf 12416393353) (lf 1008908577555300396) (lf 12416393353) (lf 12416393353)) (node (lf 2105529) (lf 1098999263142862940) (lf 2105529) (lf 2105529)) (node (lf 7047274567) (lf 6936741474914936373286) (lf 7047274567) (lf 7047274567)) (lf 3547567)) (node (node (lf 6509830161) (lf 963883577471844430) (lf 6509830161) (lf 6509830161)) (node (lf 6241738821) (lf 7305793433487435923464) (lf 6241738821) (lf 6241738821)) (node (lf 7718199347) (lf 9003002001051137835064) (lf 7718199347) (lf 7718199347)) (lf 3506557))) (node (node (node (lf 11208351879) (lf 900803493189845008) (lf 11208351879) (lf 11208351879)) (node (lf 33538661834773) (lf 891794096455729172) (lf 33538661834773) (lf 33538661834773)) (node (lf 1761481) (lf 8707754992490189996044) (lf 1761481) (lf 1761481)) (lf 139105067245805)) (node (node (lf 14161240211) (lf 900803493190008856) (lf 14161240211) (lf 14161240211)) (node (lf 2039993) (lf 1004410481660166204) (lf 2039993) (lf 2039993)) (node (lf 12987084341976450695200) (lf 801734195516096548) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3326229)) (node (node (lf 15944730714125) (lf 900822184887795758) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630687883271) (lf 6272559592575707807752) (lf 56630687883271) (lf 56630687883271)) (node (lf 13282160193960349040712) (lf 7231970447087142141994) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3293523)) (node (node (lf 10773348923200854310916) (lf 9298276025712291807322) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1695823) (lf 8707908112678497615880) (lf 1695823) (lf 1695823)) (node (lf 139104933028083) (lf 8707908141265799938108) (lf 139104933028083) (lf 139104933028083)) (lf 102265520603152))) (node (node (node (lf 13490004101) (lf 98959536521232) (lf 13490004101) (lf 13490004101)) (node (lf 101716973740181) (lf 122608700391460) (lf 101716973740181) (lf 101716973740181)) (node (lf 51133398278219) (lf 9002758786880050085908) (lf 51133398278219) (lf 51133398278219)) (lf 1056891)) (node (node (lf 12147957909) (lf 900805692213264412) (lf 12147957909) (lf 12147957909)) (node (lf 1126003273486450858) (lf 1062972120760156228) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1990885) (lf 1098976173398310948) (lf 1990885) (lf 1990885)) (lf 3309861)) (node (node (lf 103914386137229) (lf 9150485879449511854132) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729259987013) (lf 882780298319003656) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726059) (lf 9002839868166017318962) (lf 15906726059) (lf 15906726059)) (lf 3195235)) (node (node (lf 1908873) (lf 882780300131205128) (lf 1908873) (lf 1908873)) (node (lf 6510207049) (lf 828739301008506892) (lf 6510207049) (lf 6510207049)) (node (lf 16712130743) (lf 9003056051943247773766) (lf 16712130743) (lf 16712130743)) (lf 89620667007004))))))
set_option maxRecDepth 524288 in
private def p22158 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcd411b41e1839a07820eec1cd03b9078e0e681e283a7074c120441f8692107a1b1c34506c50d961a2836488370d2420d441d86921072243c4cf090d1bb639f86ec8e731cfc39c47298e7e1ca20cfc779033d1cf63bc876a80171cf400547018e7a1c0236ac73d0da91b163b886c48edb1dc43b6475f8ee21d7a02bc79700ad1e563cb87948e3b1e5c38e47158f2e1c523b2c7ab0ec91e763dc87b68e631ee439847138f721c4a3bec7c50ef91b263e286c88ed31f143b447638f8a1d8a397c7c50e5d1c963e287248f1b1e343ce473b8f1a1cea396c78d0e591cae3d9872a8def1ec437b46bd8f621af23acc7b10eb11a363e5868c8f871f3c34647838f8e1a323c0c7cd0d191dfe3e4868c8efb1f0c34644f98efe13e237bc77d09f11bd63c184f88de71e0427c419f8dea067a378c6f3033d1bb637b819e8d9b1bc40cf46c98dda067a02bc6cd00ad002e364800a8d8b1b1400546bd8d7a002a174c33105d10bae19882ea85db0cc4176445389a2114a210c3490841137e26684de9d77075c75d4e2f89ae38ba745c5771d1539a61a78e689cd70d3c7354e6f8b9a39ba730c34f1cc139362918e4c9cb70cc472d4e63869e398a72cc34b1cb138ce1a58e32884b135c2124e29897e38a21fac4db07e9083e0eb820e8427075c1094ecd83ae08421adc34b06b5124e26b8492876b0d3c1da43af869e0eba1d6c34f0759389e0ec8e2687df136c1f743ed89b60fb21f9c4db07e507c60ea81f09c4b0264712424983b20922126c1d9049910a61a8842886ef0d341bb445b89b2116a128c1d904a1092e0ec824a849f0764127421783ae085a1bcc34d06f10dd61a6837486e30d341b84373869a0dca1d8c34f07610ece1a783b28937135c24d449789ae125a24ac4d70929126626b84989c3f0d3c70f44e589aa139275bc34d1d6d08560eb8214832307640c84ecb8a5a17ba764c7750dc71eac37146ef8dde067a763c03906a93a0e0788e8306a93b160668eae9d87141c2f747278f561c9a760c5d91d7f0d543a3879e9d7b032c7574ebb8132084a75cc6dd0f3d3ade033855706f10d561a183548dd71cfc3754eb58c7e0bfa759c11105593ac63ba87a98f561ea25a6ceb11d66059c0b48b4c9d672db40b18b569d632d945a98165176d3abe1a1803901de3a0c1aa4ead834206a40a0470f8e7a1c3a755c1a703620502754cea9038206a40c545558aaa1544351423f83a608fa754c1c102813a9e31f83009d4b1ad41a04ea38a7e01442b080730f131e24369c7710da53a8605e82369d3f18fc1814e9d829e063210ac5890142085274dc6a50ba6196a74cc51b0ac13a560e8808704153a4e7498e9518ae0f046324e959d263a541df8c5a9d2f0e3428d83549d2b0f14749cc6318c20f5c62a4e9187a60f3c1de8de89d1f170c2e383049d1b0f1c1e18df09d170744047820a8e8f1dc43a34e89819a00dc13d8e3b1d0f38d407746dd8ee21b723aec1cd0eba1e3437e81e09d0b14c433685ee9d071d2436fc73d0dbd192628285070c913a0635d81c9068139fe35d84e49cfb1ad433c4e7b8b4a0cd405e82349cf3148c2b981d1010e39341048e778e121be273ac34d09b613641bc47218f621c82739c5930b1e255a738ce710a4e148c6fb4e719a42147c6914e6f81c210a214fc333053d39b636887429cd7025c1d74e6982a205341d747178f8a1c5a733c7730dd31ee43744e658c7618e428940b98b0216b205ac0b5001e02e2731c0970761398604b83b2884b190421284969cbf14ac72ec57d0b391dde3bc87769cb718dc0a482ea9cb3011c1ad41918b9a0384126418f831e06840c84e578a3a078272ac1df1ca701c4711c6fb0da31ecc36847878e820d52360c7430d821e1c7114e518ec61f143704e4f8ce2045a726c1cd006608a40f14e4b807a02ca724c1cd04ee08640f14e4782f602ba722c2771c87194c2ed46c38d861e742ed4e418c12046415847558eaa1ec437c4e3f826604ac0d94e3d819a03c271dc52704f6078a71cc3490b7203342104e3781e238d637e86db8f1a1b6a719c04506b538c608485f50f5f04a430cc6190dcb1b943bc87ae9c5f18f424b4e2d812a02ba3cdc61f0c521a8a09ac34f0f3504b60968135020504b606981b3025a040a3cdc58901420ec2363c5190da21b4c36086c70f361e242ec8e2389e2158206ac0950425034e06a80d3036519f61108cea8cf719ec347867c8e0f07641428e2287e3136c1f846cb8d961c1a715c7050ea31dc43a8474b8f621d5235fc6bf0e951e8e3a587b10f091c263d887088e9b1b0c3ae47238a7e0d92385c6c10f0d1c0e360874c8b471ec4381459f8e461e8c38541178b4613f42cf4115822e04540124e298c7a054424b419d833a065c31982ed0cba1cbc3e287b49c4f09fc06b824c9c4b07541074e2381ae171c1264e21834606a40c64e1f829a05441d94e1b834a06ac0c64e199c32313c1ec8dda9c330f6c1eb8c4a83bf07340ef424783aa141c12381f09c2f386470d8e169c3b30c4600826518a1386e70d8d1704ae362270cce1904da09541348cfe9c37096c1388cf49c2f385c70cce1904c209dc6794e199a1609746bf4e179a0235cc1328da69c2b26d420688b49c27101420483f71175384602f80630365383e7078e11005200b45f24e119c1e2d740198b4c9c1f00ac0188037169d) (ReplayFast.packedGroup 6 0x7340238b73019a285c50c8359004e004c008800f06960d2420c857d076611f400587090eb210847db841d09ee13ac2db8ba11fa6144c5de8fdd1fd22e540438e9504121af417180bf0a9a042c1278be104a63f5437f86dd01e205840af819f0e6e16f2005c00f00822e345ea857d076611f45c581cd008e2dcc066835706b2009c008834908321be45ee825304c609d41378ba1177a2ebc7f48fdd1faa077c5ca8be109d213ac04384210ec21c3c0058e950a9a0b8c12482d30ad92f7637c86d701e205945ee8fd103b52e3602083c7171916f62de85bf05d53fae0b28b8d88762f722a6c54d0a962e3402a8bce9fcb093c17182ef1fc93fa6114821b17c62e542bf8fde9fcf152c1ba4fe58ae62e527e9c2251fa53f8e71b8e4c9fc30ddc5b44fdd8afe3f743cb82169fbf0bbc10b4fdd8ce23f627edc63d09253f662bf85a09faf15fc2ce4fd184363f442bf8b949fab14740ef4fd384ea058c71b81e29fa308942d0867117792f4e13d81cd0b7203340b28e3d0dae1b6c3ac86fd08421dac23e847f04362f4c5c98fcf8b120eca7e6ced503bd3f2e2a0804f03d53f2629f838700a20d922b9c57304463a527e3c63f0ce93f1629f83870ac13f0e1c785b10abd3f063048f129f7f00ec0f14fbd806600b45aa4fbb8a5200ec0f04fb781a23eda7dcc5290076077a7dbc5bf08413ed62988f449f6718ac2b64fb18d7a1b5a7d7c389024a3aba7d6c011003a02ca7d5c01701653d6601e8f589f5300447d3c01d016d390e2dc8e428f433d543d04fa589fe3e8e28585a09f43013c0394f9f8c2617627cec22903bd3e6e37c86ff0df61afc369870b08070e3c29f805108053e6629f855e9f2f05fc05b4e6d805e0d5473680709f2b10ac24c4f5d9d9a3d741074f938da63e227c8c7270d993e3e28285989f1b13ec282859c9f171b940934f8980a201ca7c3c037024a3c8a7c2c50b0bdd3df67be83b09f0700ec7c0c14d03c13dfe028812500e53df61ef83649ef71bd438081de9ef305340ef44038e4601c4201855e9eef00b413283a69eeb15cc37b4f73801a0d6a7b8c6f903c13dbe20f8f6d8e9a1d3a7b5c51d1dae0e9a7b4ce2303bd3a2e1758e8a9ecf1be437f86bd0dba02940784f658ebe1bfa7b1c6c50dfd3c167828e13134e0ff44594f618aae019c0f84f3b806e09bc0928f3a9ebf0eb41d78f5d8a0a005c0f84f5b8afa39827acc0831eaf005c0584f558e0207827a9c043030239227a8c14d03c53d3e29f82a09e9b12247304f4b88aa3d2602e83769e8f0e241aa4f458afa16627a1c04106b5167e297839d1c65000e00180050416167c0e94f4181de3ae42ec4f3f8b8e092a79ec095041d3cee0778e35074d3ce61c3853f048301441204f37806e3cd60778f339c6a078274cc37f0a7e3a62798c54b06ed3cbe0f08f2d8bb21e3437e4f2b866218cc3be45c98b961722794c03703b53c9e2fa810908a53c96016852704e23c8e0398f219c4607823cbc1590c8e125a0f6c1c90f2d04362fe810d03d93c7e18d82031da13c7639387328f8312c43e04f1b8e621e0a78cc7010de93c5e11c85cf051d1f0618987c08ef71ca43bd4e739e2e39cc4a94e559caa137a78bce730b2e278a78ac43509353c4e08c845a9bd317d430b40df9d261ecc6f483db1c05036e06f80db03653c462c9858f12b5245625584ad093e2452787c14f03653c360a783029dc301b47704f0b83860b547524ea3842616a47514f09812a3c1e2bf82129dbb0c9c76e4f0587f2103420288b09e073c0c464840b11993c0e206840f13c13c060d58ebb06053bfe01e80ae9dfb013c0e74efb8b0e085a77cc0e7036a05b277bc6310cb93bd601f80829cb708ec72d4ef381ae09220cec20303393bc62118697092d3b961018e7b1dca0bb2777c01902053bb60a981b29dd71a3c34984991dd306ac1f84ee78dd605ba772c7310e311f060a286330f8205ba771c03f1c760092751c58907e10db61b683ee829b3a8c1aa414b829605340124ee1820e04a276fc15103193b760a78e9e81ef052c07b818a9db7180435146438c860c042e4c5c90d453b660e18e9c9daf158476ac70b0df53b4e35e86f903c53a361898e8c9da3051431982ec9d9f15fc76640fb81f603d40124ec984060bb24c8c77f0eca114a0e2c6b30389263e764812892ff2644767898f08d2101c4bf4ecf88162642751c7010e913a860d781409d2f109c7174e8d828a12bc0dc87730dd202a40b74e8982220ac273fc04301611bbe37486ee8f831974375c6eb0f8110962128e609cf304441594e6782a2126272bc55706ed13163188486832f1e3c38b872f032e08d20cec6330cba06743da87170469071626281c49cab399c0b74e49812e02da0e2c1c509c9065e0cb82ec9c8f11741bb4e458e9a1d1271dc05900b606ca3e7c6c50de51f360cf87808f97149476047c98d521f1e25784de81c303842e6824e845b1c4c11647878a4a1e1a3e2c3871d451ee60168e548f6f149c72247b387923a323d8c02f1d2d08460ea82108f570cd4750479789aa39fa3bcc1cd1d111dc61148e788e470d14391476b806e38ea39fc5271c910e9e0e68e5686cf00f472340d583ae03520edc1cd03b508d619a823484170744105420983a208221b0c347074d0a861a2836084830d141b341ed86660a820e7c1cf03d907ae0e781ea846f)) (q (ReplayFast.packedGroup 6 0xd641de8b20875f136426b84db075e0eb400e850b08510d6626b84db06b239ac52243e389ae136c050858907690d7e2e3824e86b30d640af8b4486b30f6c57d843b07ba2ce21a8c64b099108fe228844f07ca0f8c3e640e99e6603a205fc4d909ae02fa119c5eb0ced082675c85da83d307bc28941618732033a085c6371e36396a052ca450216146c0528a2d02c2287c01c83550e921b7c38081e90412293421e8a4102ce03c413a8a22841328b413c820883d3136426b80c9019a032c51e8a290b9a10a20b0ca45014a28b4085851b087e11142188a41149a28f432a85b903d20d543a2878d0bb609dc51140bf86a239ba052c1e90216146c0b0815f0e821d243a180a50eb21c043858a41017e10fc3068233143e08fc5268a2306af09ec0f0423f834e06b426b84db0cda3a1421e850b0b8a171c5208189147a28a47db847f14720ed40508e8f065d08ce129820983c2288a0f5ca351d6e28920f4c03b144505860af80a5148210fc1aa8039143d057e26b84db021b15f41d6410b89b2136c1bd838d06fe27bc51a80cf80ba0dca05fc51b09b2136c74c8a351d6e28942a0856106f60e341b9805d13dd02961df83d91471015e0338e5680a70b44159400b8082002c21d83d31709002e02b800b0b72009c0e6852703d2029413d8fd3019e08e405f805304361dac37c86ff0dfa1c243ac86dd0f1a108471e85db0bb2057c0b286a50c6219743df87b50e7a1cbc7458486817f09ec2dc8041004e003c7268fe30df205943ac842108fa0ecc21d83c917a1014e01381e90016149c0528fd304f607342dc8041069202fc3b587790df21bfc37e87590dba1e34210841f1c7a176c2ec84cf021205840af81650d4a18c42fa865d0f761efc3b2873d08a6121c04486c500a6067c21d8a0a817f033c01381e90016149c0528fd304f6015c2dc8359008a0104023800f0216043436e8e3d017e085c177843b1699043629386ff0f3e176c32585a10e1a3f7c5dd40cf804e07a40058527014a09ec02b85b906b20104007810d0452086c067810b845209ec29385b902ca2f4c07885a10dba192c3cf85da819f042c05f821705c6074c39087990bb6192c2d080ce821b009c2938fd304f607342dc80410ed61de437c86ff0dfa168c39087590dba1e34210841f1c7a176c2ec84cf021205840af81650c621a942fa810b03a608fc19882bd02521b84392872f0ec61b243be810d1da2114c119854300aa07aa085c43b173902960f4800b0a4e015c2dc83590082011c013800f014a13ac08582290b3a2dc2085c10b03c5029600780470082015c05281e90016149c2dc802703be042e37c8759084211f41d98b6b08fe042a0f4c00b0a4e015c0208047004e003c06880cd16c202941698047008203340f48b710082011c21d83dd16d907a606680470082002c02b81e904e22d8c13b8b6504a61afc00780d116c227d4004835706b2004420c82090ce219a45b683c716d60ecc3cb824f0a0e17241af8fb316dd0d7e1d883df07ce2da41c1872284130d642d041e98b72149c013800f008e010406680d116c202940f186fd0f1a0d6429385db0c9616845b8865102150296112821b16ca3f7c5af4057801601040238057014a03345b583c7021710ec5b640a58016015c28585b906ae01040238027002200340528b5d16d60734293808903d21be4085825309d609dc1278b6505de2d7c10d81de83d314142b783490eb21bdc35e841f089a0d7c7f0410b9c9a078c5b8821b0afe2d7a052c0a50015033e21d8bda814b07a4085852704f6010405280cf0ade16e401383490ec21bd420f820906be3d9c0f0420986ae0034282844d06ee015c0208bc5078e10ec5e441e9804e042c293827b1ea9042e02080570215033e0e681d1171215fc5bb40a580ae010405281cd0215029628f856f0b720d2406780a50ded033e02b80410df2033c085cb83078e13da067c2290ed5029601380570a0a16e41ab8041001a0d243ac841f089a0ddc05280cf0d7902960448b8304f602947f140cf86be0f245e24057808215f402b8b890082153202bc10b047200340088027008e01041ab82090b1215f42b785b90692073429380570e1a033406786f90dfa27cc4f88b7116be1c2437b878d04521edc3b88e950bb617642d386330d4a17cc3c1873105d5042e02080470b6e015c06880cd16c1015e293800d0022009c023804106ae08242dc857d0b121c3437e878d0bb2176c35281cd0ade0d2437c86f70eb21414210841f099e113431883770e1e0f7402b80bf88762e4202bc5fb039a021c3b886bd066a169c08580bf03d20d7c02b868c8e1f2e4c5e6808706be1af2386ce4d03c616f610d8b928b6f01042be8b890a9b0f7427bc43b1709082610484eb89d609941338b5c89d72d8413d8b788413094c2c4857d0a1614142dc8349049e0934171820916ba2e245bb80cd04e60744043857316f61c34151875f0d8a2dd420f8055089a0ddc5c042098b1215f413d852716e22d7c11485730e120b4a005c041004e2e2c0058be30452148c10482d38df2077a104c041004e011c5b980cd1716002c5f185231fa62ef45c68bd50022003c38487590412094c1318ba105a60ecc23e84210b6e3f92169c50b0b12093c5ca82e30ae508260208027008e2dcc0668b8b00162f8c7f58fe2801701045c68bd51716) (q (ReplayFast.packedGroup 6 0x14fc21786f5087a171427884450e1a033410586cd071a00bc27383550e821d642108481083e1d2436a86df13d214f426580eb009b01dc03981b7009a012c27584528f3f14fc2a08559014a156c36289f50a7e1504052855b0d8a082c366838d005e139c2788125087a10bc1aa85c50dea1d043a480cd0eb21b7c21084a701d5156e07782710ec5082e2ac879f0a7e150410584410d89082e077827b0ec503be29f85410a721564105855b0d9a289455481f905ca03bc3cfc4430b4d03be29f85410f3e1b142ad86cd13d214f429d84e709e2132c015876303c21be437f86fd0eb21b743c680ef085a1bd2077c0cd083e03bc21085d90bb6042430886311321289626c84db07220dc24f5c1670caa08223cfc55b08821b322adc55b0072139c1c483550e921c043cf49e989b2136c4f58eb713d1156e29f854109ce15642d38763088a00ec3628f8109ce13c42ad8f2e8db31b4436c49fb83f22aa236dcae11d6e2a8a21ccac91d6e2a7a105c5410a7e029421c80bf0db60b94105802b0dea03344fd46f589b2136c5568eb7160d082e10586c78ab227d2105c5410a7e029434a869f0ab21b14316861312fe1b1c2d380ff04151b1e2a0853f014a1b1430986950d3e156431686db05ca135426c80e300560494755847b13f60dec00486c700e51b6e2a0853f014a139c278869509aa136434f85590dea1c3451286db14521b14316861308f60dec1cf8ec10d9928a621c80bf0a7e058458386f50e1a289406684f114521be437f87590dba108407884a7087a1712514ca2509ce1e7e0f087628db710e405f853f02c22c1c37a870d144a03342a080a509ce047407786db0dba1d143cf8a290d8a11047a386cc9453139c2788f9e8deb04e410544398dea1c3421c8a25806e1d8a21cc4390ec527ee092853f0a82139c2788faf01de1b3436e84410f3e3e7c36244398dea1c342a0853f014a139c29c84d909b6078437f86d3144a3adc0b089fb024a10e2512c5410a7e029437a870d1592032c5128f3b05c928962a0853f13bb07d455446f583621a7c15885410a7e139c29c87630416047409c82e5005a078437f86d308722aa41c78073009207c221cc4d909b60dc473a837b009201ca172c4d909b6281475b89fa841711142ac87630a8214fc05284e709e21a5426a84d90d3e1b14316861308f6110c1bd86cd00763b020d6c5a701ae0b4c0f5825304e2029406881f31551034602184d909b63adc1b88aa302fe11c408140a589b2136c5698eb71541000e26b8f5b000602944fa8f0906b21b1406883590d8a14645398aab15522a7c54e81cd068e16ec2bb86f50e023ddc0b089fa81a3146426c84db1d6e2a0c5828ac9157207341a385bb0aee1bd43808f7703f22812001c0a513ea169c169835909ae14e427a84f309ce150429f87630d8a07ac7ad870f00062aa454f8e750092005c02e89fb005a3ddc37c86ff0e8e06b454e808f0d7a0344556843906aa1b320d6c0430d3606b42bf82171c5a05fc180400386b2136426d8eb71e1214fc564826509ae3d6c38784f109de2ae4047833715c20b9410c820b00061c2437c873e83d7136426d81ea8f7f010c13fc095016502962d3813b0b4e09fc2d380a513ea1efc4ee40a58b4e0b4c05249dd81ae1a6c34a81ad0086040c0c0817f060619dc7d2824e8f7f169c06b82d3034e06b42bf8f091d9a084c3df82ef001e2772052c0a5088628c250fc5db00763afa3b1c4d909b61d8a50bc6d50ea5282e016804f1e4527d622285a6923b14cc71945a789ae0b4c50f891d14da3d6c4fa8a5d0876169a4fac4d71eb60edc531491d85a6287c26b84db077624721dac4d709b6025c1da49f389ae136c735491d9cd6298a3dfc0a5088e28c23dbc1d10a2e3dd232ec7bf1239169e53383b914c50b4e2d3815f05a619743db843b07b629723dbc65d05a60f74533465d85a610fc32e478395723adc54e477d888a1b1232ec44307b60f7457b42d385a62a5a1d7c5b90bb10b4e2d383590efa1edc1ea8a6d0b7e0b4c1d78b328b7f136426d85410a7e1972169c4d709b6073428e83e30f060b4c2df856f07590b4e1f187830066147416949f1803a040a2dfc3490e121bdc74a85bf0b720b8c566828516951ee602787b893bb063408147bf93ba128c4f147b78b4e0f8c3be8a5507c62b041ee83db157e111c55b47838452086c560477d82be169a0f1c22504ee078a3b8c0d702051dae1f083e48cbb2c4475b8ab08b4f169c21f865c8ec7150429f873d94e63adc541437389b2136c7b983728cbb298c2d3843b078629722d3c65d0b4d1c3626c84db0a8214fc5298eb714c11976221865d07b21c32387c4d909b6150429f8aab1d6e2c120b0c4d909b60582386c3c715dd1b3626c84db0a8214fc364caa71d6e2baa362c4d909b62acc75b8b148d87035c127465d963a110c2fdc3c315ed17ce507844d1615171626c84db0a8214fc5578eb7161516de3368ae28b4f299c1e38a6283c7147401981e28a9b00cc1d342858b8e035c142824e8a8719b42988fd889ef14a47df43e580aa15141b242098b72082471e435986b213dc1f28a4489ef135c26d8e6b16420ee421d8b3886a305741a844eb8eca1b32243c05d1ce9113626c84db089911f6361874486b32bec1ac83b71641114627d8f8e889b01741ca83728833033413980ee87cb) (ReplayFast.packedGroup 6 0x7641574b5f8b06035232dc319095e174c32d84de8a8f151c2b64b4d8af216725a5c02d1ca61bd227ac5ab09e9207e02580708fe31fbc3f885128f3b207440f8512848b091415846eb9a4a0e0468f465b8eea1dcc3d4879d0c2e1a0c74d416d8c62051c32d86eb02d92ce659c847a968b03341934b3988463f02599c4bf1ccd2c867c5861695f70bbc766410b899e042a570c0a911fd0ad608c82b4959b19c40f64ac992aa0af449c410b8666042a560c2cf0c59285e50b8070825339440944ab9820e19ca3d3c79d0f4d2ace1c683871a3101be790806e8f1301443c48f989563034c08d46578cae194c6df4aad884611ea20fc0cd083d2aae01686f5070e014472946e582521b9430b42b382320aca554c01901052a9e016803316b12a8e11d8882910f2f7c6f983811bf9100620a8401110d2a860a38ee71ded2a7e01b81de953b11ec215845a94e734d45c4838d1a4127766e08bad071a36c24c8c9911a420f3c607470f93ba34b469083bf1a6118662fb86190e1d0fe645e83f9118d29b62e98c6894c7174c6f44a5580ca11641bb4a538dc61c9c3d48673024e099c30b4a4d8d4a174c30b4a458bee041c3e64a3d801a3d5a4f4c04313d105d60498175016d1e7e007879e946b00ac5bf4a2d85ea085a49ac58f126928a606b824c944b061405a49fb81a6040a4fac4c7016927ae1c3838d1bcd1e263c4807093d305fc7d3810293bb277468e83c51a3527761e083d71a550e6e1cd805d1fcd26461e683d518051e0e39287828f633ec4078479f802e020a3c3c05d06e91e0e3d286168efb0274109476790ce220c18988928ec70d0c3c34571805a15c23a8c5171f851d0e13c8e428e7b09bc7c3470f83763b822e6c5470b991c360198f9c85cb00dc17244398a3610e22adc6090ab51bd60168fd480a7044402946ed80763ef236dc3291e151b361a187b08d93135c71446c7808a3922362c5470a921a8a34dc52f1c6519ce2fb829e8c4f09bc1398b8a8c2318441c78383178d18466fc838517ad17660d481a3031117362bc852b0a25018603081b28b7f10142048407118d16be2df85cd0b5e0e0c5e045cd8b9a16fe1c585be8b9b16bc5df45c5870a34922dfc38f070a37922d7c38906fa2f2a2b8cf6900dd158e2e4824e8ab710bc789453b8b12028425f83b289eb16a428944f389ca06840d284990d320fc2275c095042d121e34986990ce5121626b8eec8907070c1a04481806e09ec104443986fe3b1a1dac15f07aa2cf21b9c0cd1e6d0d5e2e385ee864f00dc71b81e085cb09bc0f041eb8a623a143368fa2835b0f8439140ef85de0cba075c7510dfd02960158f7e8007000c05240bb84f227aa052c4d909b61cf2001c55901de169c00184310de9000e2ac80ef05a607ac2d3835705ca00b428e81cd009a0d2424286c50b72000c55480a50dee1be40f08f7704ee02ec21c8507035902962b783b501d62c12001c4850d8a16e41a480ef0ab2169c16981eb008614740e6835705ca013434d869509b2135c26d8eb709063d6c55580030dee15bc2bb8a9d012a085c05286ff0e8e1ec410584470a66168405b83270ced02961ab82e5005a14740f08f7704ee10e417784808007156416981eb06ae0b94016851d0df21d040f087b104e2082c052853300060dec1b94483890a1b142dc83490ab203bc16981eb0a3a07340268ab1090e1bdc3c28482890f15bc2b883b51555121607786c689070d5c172851d009a3f0c558420b89b2136c36440ef84160d5c17284831e7603bc0f980a484170334065820b0dea173421c40ef95520d341ab82e5005a14740f086fb0e161bf43c686ff0e8e135426c8f3b1e6a029408e848506f611ec30686270d8a03bc2ec4485809a135426c83550ac22a9c306839108f5120e1ab82e504a609ec13a826f04c61b1405284390b8e189c05f86f50692120474281f31562120c37f87470f621104553448395520d5c172802d0a3a3f547ce821d03d62a7404a82ef042e093c28280191ce9120626c84db0db511fe28e826f1e7600247c3435782c22772151c0371fa5082e26c84d70192033421486f483f305fc73f40ef89b2135c2dc85bb0dea39bc21c40eb8aee035455c40d1806e0d5a05dc26504e210e405282a31c4d01362ac85390a8214fc02682e5090e02ec2d380d1014a156c3be40d1890e27ea05dc5410a7e013417280ef15521d8c13781f90149013607782530a7e150429c85590f3e11fc362804d05a6169c0f587630276010c13282770872035c081817f01a22b82026c53f0a8211fc362820b0d9a0e3401780ef13d214f427384f10996099c1aa87410e921d6436f86d5087202fc37a80bb019a107c0758421028e013205dc5410a7e11fc36280ef04ce10e405f86f504161b341c6802f09ce0d543a0875909e2039421081230a7e150410586cd08fe1b1407780e5017627a408f84cb0a7a13c41c6802f09ce0d543a0875904ce10e405f86f5083e114c3b386ed0eca1d0c385853b09061214387877f02be18442df85af0ac510e626c84db087102ee1c6802f09ce0d543a084f309ea012c35e80bb1cd911fe29f854104161b341c6802f13d214f427384f109e613d426c84cb09b61114386843d085e0d542e286f50e8203343ac841f084211fc240870f07c613ac091811f08a61d9c376804b0d7a022c3c144eb8a82)))) (q (q (ReplayFast.packedGroup 6 0x3ddc129827704f62b1456e8a5b01ae093c178804302fe04b2527c399162528de04b8043016527de04b80b28837107420d89f694570f3459d49f788320f2c546851500762b64595843114ca09ec7c04485899e134426684848a6f09ec6204485935611a44e5441b879e106c20e84190a2a28842428ad9005e00e41db89f7149e2a140c08a98890b106c2158a888837106c2ac841d083214dc1e78117076e19c424289f5146d121628a803b15b213f42428a3b1456122413b8f3b144e086476344859e9a398436480b48837107420c841b166a14ac24283cd142512161e68515005e121259aca11166a0f2c59b4b358a2a10640178ad908562cba20dc41d0832106c2c581ff0a6d106e28a841b0076121656c83cb0909106e20d8a90890b0f3c1db848495b30d547228a6e890b13f4242852b14862cdc58f8f4d165d121659d8a4716463d34598441b8a562a5220cc4fb06f6121459a838b07120df45088b0d00ba3d2422a8b2f167e13442dc84cf08361d8436f811d027204fc5348ad90072106259fcbdd079e290a59ac48506f613ec26784d115f20e0c1c78ae913fe01747a4845515e216e42318083004e00fc52d8a7d04f6106c7b283a6964f09ec1d34b1389f63d24231805d17b92c062bb8ab4953300f4724448589fa14ac2428afd07aa0f441dd8a2f15ea2bb47a68af114de1d643cc8a990a3f06040c28a5b0a3e2b7254cc4fd1e9a2bc453787610e0214ac57e8a7d1c92009c0218a5b04f63942537c5b9099e134420d475d84f63d9c01b875c943316e426784d11431292e04b802494331d6420d44858a560dec1c5837d0a06140427e84fb079e0f341db8a47161e284c5918e6307d200f402e8a551cc2025c0128485027a020a20ec41d14323ce45808389079a2d1c2958b48943310741bd8a191f0e2c0250cc41d06f6132c1c5838906fa0f3c1e583cd076e28645a38b1314962cfc5a48b270a960e6c1f38f490afa3d6c22b848b0d46199c2cc441d9eae29bc26784d11e722c0401c83cf07960f341db8a4b167e2d24593857d1e9a2cd4066841d0e9a1d141aa852915313ce679c859f1efd3ce679c8f879f0e14cc5a483d108762cfa7c3ce331eff10ec52583d3167d3ce65a38f5714de10b459a8f391eda3d9a7bac091012e0fc27a7c4d309a23d3a7b9c4610ad93d9e26784d1019a107279cc4d1073e0e4450c8f3916253d5e7b38f569ed305fc7244f67876e2c9c1e783cb14963d4c59f4f5788862c027aacb8d042a0fc27a8c4b703d93d1e2ff86a29e7702847e74f3580ce3cea708c013003e02ca67bce1103e12b8667b827b04ca323a559c0ab15c11bae79a8ab30dd53cee2ab83749e6b2e1c5bf837f17013bee17b8efa99ef31cc1338cf69e6709ec19345c18b861704351416f836e0c6c053816e9e4714ac2b64f21835e0fca789c329090501de5f2826717f901d603b800100e93c2e2a986a29def1b142b647a78f4e1962776c111028103a601b80e89c8708846894aa1836e0c6c0538aa09c5b131c33d40f385aa3a02076c52906e50016079800501d91d0e7168daf06fa36d2240c5270901147e28f87428aa3160c2a845218a521482671c58b1c852ae615e8ab8988300b41d3470d8a461c32599c63d16650ace30482b2847f134c11f4c39988230e41bf8c3698c7318c1e68ce29dcf3b9c1e683d5186d3b9e6d883cf18853b861148ce09da31ab426f4e6f877636aa713cbfb1c4d338e1dd83d518a93086610822904463392610cc21043a300a5fdcbfb19c537ae69a8e6f18cd318e63183bd079e37aa631cc5b076e318a5fdc22b0442089c5fd4ce399c6300410e8c1e99c708a46714dcf86fa0e246e74eaf9d5e08641128c209a1f343c6004ec780763d42760cec11d71265e0838109132d15462a885ac9d8333841118bfe9d7f14741c380511ca53ae66848c430436356a671c2230456338a5a8cb51044608a45bb4eaf99ca087c6014d0f9a1a0f0c6874eab8a662d320a6c4f70a5200ec0a64e9b819a14947574e998a4a34da749c51d1c191486290851b1a693a3e28e85230a5237ca119c32b04653a2e2dc85da8ae3013c2b84e85880a101c4284e75997e0e2c5b74bb99cea2ee41c48bb09ceb0e3c1c58dc896a32d4410e8b4e9cdf086c6b745bd96b216f45c44e53805a394c0f040b987ce02e2736cd211ad208646e54e6780721f2a72bc03716cd394629181e09c9b379c1f28d4a9c8714847384e379aae0874681494187f62502716c389070636a2714cc4d0452344a713cc4f1aca086c68a42458bd619dc21f829083d31e542da411985922da408c82b3048a07a20aaceb502aa3a9a6fccdad1b830f3c61f47b3815a08ba339c55d0b690d5e2988356832b19cc0ca82ea81bf3a4c06f87b307ba0f646f54d7380aa073a3e3c6a50f8d270e1fe89c29a4b32646b982631a01346606b8b74972b090c5ca830097bb00f40414bdb9ed201ca5ebcdc118820f6c6d74bd59f2a126a5e9c3c319812f4663b826719f92f2e1328c94979300b472981da973b0afc32d46a18d321a843498b9c978f024c04881b2978b160c1094bbf813a06ca5cec55503e12e560d482b0972332bc1dc8cb2971b160c7664a53820e17dc5294b858a0e142c2d6477d85fe1df4180415582aa084a32dc6a50372196a5c1c1a906092dd6021810296d715e42cd4b6983aa) (q (ReplayFast.packedGroup 6 0xecc04d848d079e28ea246c3cf0a4a132c50e803903662b6422c837d1465078e22e81e286c30e2c50841e3891a02dc1b0834f08c6118422f84bb0016001c26685990832078c1e68b4283c715b42a3839b0a96078a246c007016e0d8473183cd079e291c25d859888333a14423436188ba12ec22f843b016e001c2668361136e26d42cc858f15f90e6e2a486010a250d8620e848908ba10ec5788a6f0ebe16e41a4800b15f212ec22f8461016e001c26684070ada213c2cc89e30a722bf42ca858d0de5078e7908a9c82fb031c72940b78a0a15f405b8489075205f422e84d3099a12ec4e38597129905f6005841d09a613445a18b3108762bf42928a6f0eb61c0c0be8ad9000200bc1b18a13161e0e843c3417d86fa0e2c587839b142502de05b84cf099a117422f8407136102de26784cd08ba275a005c41d099e132c266800b0b620f3405b81e306c20eec1ea8aed145e106422b817d0b0a160435184e1091a0da41d484b99362124620488c2891b117c782417d88b2132c7318e6107d212340d9817d0169106657684d1099a106473084bb096a274c32984ee8833134c26884cd0a0a10641d48379137a12e451e4419899e13444e643618876078e05b800b000e078c1c883d107aa38cc51f41e380160f341b040b780160f3405b81e306c30f4457a41e383c602dc0058007083a0f441ea8419008a28fa0f1c0b700160e0c1e88b08816f002c1e680b70706078a05bc00b079a02dc0f1c43b15d102de005841d079a3d3c3a7874d085610ec248400b83c602dc0058360896715f4289400b800e10740058419008e010421d842d14ca28345468b2b0e7e14da20cc35b072210ec2168b090a3e2caa005c41d000e133c26884cd093a10641ad8391073e11a4221842d08be272c1e98797133e12cc53787610eb61c043818f4f0016297c29b8a8089671344266896b14763c2455e8203129d106620e8045083229bc1e9842d147510660208047008a001c20e875b0e063d3c005841907a62872005c00b0722280a20cc7610e0214dc1e98a2086c302dc0f18007083a0d8420c87610eb61c043818f4f161e0e4472c8a6b0a6e2a5220cc41908390d86509839f001502de0f180b706c2107428c84b315b200ec54a44b387962cc42158b3a86c3107400383cb076e397458d851906c210ac58b436195b200ec54240b783c62bf405b8361145e001c1de8e5d15d90d8600384690b3a134c267856f0afa15fc5768ab5011e0d843ab87031e9e2ba405a841b1666045a20dc4d3099e134426689cb06d2270205bcafd03c610740038a7d016e27fc20d86f5188209dc13d8add14b61204517821b1fae2ad2240c17f0169106e53e802d083a146437c86ff0df61afc369870b1e9e2ba439f8af108aa015c5528541009e157c2078070816f29f457e81e3000e10742598af10862296c05b86f90d7e3d3c5748f4b08562bd4240841b159d12ce20e84bd14b612cc574851f9e9e13c63a7874d14dd12f628c875c896701743b641e3800e0dec1c4838f00162bf41c48383000e0dec1c7800b15d227fc20e851903c62bc421584311e962bd452d8481159e106c1728a7c883709cc30985190dfa1e3420d85dc8903001c20e84cf099a04fc53e803704f60e9c380876f083612cc1e9815d1eb228ba20dc5050c9616620f1ca7d03c629bc3b0870100ba0dec05b875514b5078e53787610e0200fc52d80b714f9002e1ad8e331e8627b4005842d141102de01b8b26800f001c20e80b703c6106c21d83bb07a201144fb8b1a8867025c725441b8a662a5428a844314d6034437c8759083329bc2168b3083c714cc0f18a9507aa28820f1c1e30a66291c1e8843b147d078e29983d507a62cec0f1854d04f6111c53541e387aa14cc1e98b3b0df21d642198a6f166102de00385330a5e2d0c05b83d51485036e25e83b2816f001c2978a910a662d0c27e841d016e05741e883bb166e2c7c7a68181030a2cbc5348ae50ca6120205bc007008a14bc2998b43016e025c1dd8b1e800f13f420e841b01b6001c57e83d5077628bc5768f4d15e229bc3ac87990a3d001e20c852b15f229f40038a2f077a2bb47278add03c61be435f8f4f15d213c43a58af08edb00fc3aac13901051d2e53e852b15f22b740f1873f94321be2278c48908aa1212003c00709df289456e400794fa09dc00389ff09a6133c05a8e4b0302021404b809514b62bb455a80370aee1cfc3aa8360800f29f42958af9083213f428a84d3099e310437c86fb0e961d6438584f115da001c207855f09de0d8404780d51569001e2958af914fa310437c874b09fa145426984cf1ca6001c06a8b0106c113c627e84f08a3f13f47a68af10a3e02d2278cf4d092329bc57840db88362bd406d8af90a5604b61e88afc81b7106c57a841d083214541e883d307722bf45178aed012e29f406d8ae91e9e1d4c35f86d50f0a392c4ff802d00a201c42078f9881b729f420c8515149e27fc01680db159e184c1388f6b074e13c479640db89fe29f427e8e6307d2133c266812d0df21bfc3ac86dd0eda036c56e86550966057405a40db94fa2a2427e8e6307d23d6c28a84cb1532296c7b38af10922115405a815d02f60c9c00280db0366032c08e806502360a945624a9980863da2544c25304ee09ec1328add14b62b14178c17f02763462096c4cb1882) (ReplayFast.packedGroup 6 0x7d4507805109ae3d6c58e83470a4e00b40e681e10df21af405a836302fe299a108cabf09ae3d6c58e8577068e2d041b48527039a0edc57b891d073e283c01681e10df21bdc29c837083a72d041f18b1d075a0b4c1f48a410452022459e85fb0afe09ec01b836306d2149c0e68f7107c62c741a387210d7a074c1088aaf00aa013c2f941d385c60bbc0e98aca87d32d04169827b06c60eb41b4809507d22b2c211872103a60b8c107442384f600dc2938f7087d30254177820e86e3136426d804d0a8a0d64585839306e10b4e1d683e905a60d642bf841d8a5616721f5c5270f423a2a1f4c3ad14ce2cf411483e885a7299c2ac82d307d3290404a81f8875b2b8c112822714823c2459e43a98a56166a1b7c21d043216dc59e4363819a032c1b143698b7616e41b1cacb017e2cb21b0c5331e890a8628e86f51daa3f120cac2bb047617dc31981950f4a29320cac7250e5e06520c9c6590d0a16d20abc3231d4d054e0dc8e548017152c1b84007891e002c26984cd09a226f422f8006825b055c0a94119807a292a003c12d0232134426684d3001626f400385cf0d12064c0cd8681134e3cd4150846308c223bc4e2834d06c201a437282b7057a0acc4ca434d8a9615b2096c4cd0016134c26889bd08c6133400584d3025a269c26889bd000e173c344819303361a04477834d138a11042ad83e9092226521a6c4cd0016134c2688461137904b6266800b09a604b2150c441000d0466005811909a61334096c4d108be26f208cc0070a5a14d427d800b09a613344d382a10f0e0d82005c00700160464349868f088210bc21e834d025a0ea433284e08233002c35d84cd099e002c1b48363075a26c426889cb056e18343498691000e118c220842f11e6046415f82bd06de262c4cc85ed056615b40fa8360875b133c26684d108be272a1b1c4cf09a213341d689cb06c60eb400584cf099a0fac35a89da87d70fac1d684cf099a275c2c8895087d70da41f587ad0f2a0eb434584cf0d02133433989d687d7001c2e786890d02185a1d6c6bb00150da60058369099e134426689cb0d6e273a1b4c45d0016001c26784cd0c4627621a6c3ed075a0fc208cc11907e5002e246848f08ca10741a6842300150d3620e848f06d206ac1f58ef106990da61d4841d000e122424b86970d32170c31e83f306d21214009850306b616842454485869e001c28984850a6a122a24bc41d0996108c24b81a9097a1a8c22b83f289c314c42cc44b9859e120a259cf29006e032c743441d883a123e0f6848d887a001a22cc2c71d0110660ac864706010b8617081c706810fa61c5838515d10d86246836115f10d360d784cb0d46123c1a6836f07d20da4266841908b2106a247c45b091e0fb2246c389071e27fa096c12d0919124615e86e48917132c09686a3091612365158af4825b0f2c09644898b560dbc1f942a185420e241c18ae8890b0d3c29884b288b3001c298853508b22c8c1db8afc88b30eec1e68aec82a7054c01243ad83560fa424d41e3857a186208cc1af08b502de428840f0fcd002e24984950d323ba2003c119016e134c26884cd075a121400389bd138e108c25d8fda800f046420e846308c2001c05b811908be12141d684cd155a002c1f883ed03560d3424a84590976214a005c48502322ab405b800b000e132c349869909263bdc21d81e2890b0464232c4cf09a213344e5845f09710eb608c84cf099a0eb422f846513621334267849088cb04641d6845f09a6133423289a70232384a232c007016e04641d6845f099a11941f6834d08321162232c007016e0eb422f864b0016132c349869908c2108c77b8493163e10ec57c8b6b07822d0a1d6c41d023311a408c41e3963e0edc57c411988ba046425a81e28233117426784d1023202dc1d68eeb09e50eb622e84d309a20eb44d2445987da0fc422a836f0356126c20dc6410c8a144a05bc0b70016116459b841b07962be220dc4590836002c00384651486117c7194465816e002c22c83d3166d1166003845907960f441e984650b3e397457e44659cba291a22cc0b7000e11642cf8a3f07aa397459d4459816e2bd41e68b3b000e397220dc41b083b134426688c1081e274220dc0b703d90eb626884d3080e26fa1b1c45f13610a86586837d15f102de1d6841d001602dc244846508760a8457883cd1cbe2cc2150c41d00160eb405b848908b211941d0843b06f60d8c27882a086c72ba420d8a028543134c26882a106c6139c000805115b227fa232c45906f6134c2688b0d165e12141cf8af90a4a2b64537800108c912165978459161a0dec26984d11422014453784659eda0d8a22cc37b07220e641cb8a1115f22cbc20dc02f0a4a2b6205bc3ad06f602dc24243ad816e134426683ad096a26b420389d0875b02dc0f1c4cf09a204664d58407139902de0058007099e132c26680b703c6046420d83ad0766003c04d845f06b62be423283f308b2138c25c4465899e132c26686930d323bdc23284b88837078c05b809e8233078c05b8119091a027e04f83b2823313340f184e3099e069426989c1034610ac25e83f3083626c41c58457016e0d3c005800708c6118447989d909c20af415f89990232262a270c6890326066c34087ae897b1a741f3845a891b10ac21f848c88b311641f481b2891b10740f180b71cc2))) (q (ReplayFast.packedGroup 6 0xae43f741999d021f6c20b882e82870b5c411833505ba0b5416f81430b4a1a9c16c87db12fe1fcc05e85f7037613bc17f882b0c6613c40cc868d0f861c743948e7b05ce2ae2278c8230b4a02f40dd82ff10563b9440742ff90460cd40ec81d702b20bfc17e862f105913be16b84ef10020c6c40744ef83b2075c27742d985ba0b5416f85030a2217bc0ec802303ae004c16c8261020613be3a5830c85b30b5c16e82d505be140c28885ef0286076428781d705b21d2c27781950ba6166c40985911bc513be41181d903ae210c11d8d510406207216cc1d90046004c08184ef0ba613c440587fb01ce31c20a1c8310fd2208c05e81d903ae1fe442a81bb032a21040ac874b05fa212c4048143099e12a418c86e485af21643f6883d05ae0b74426885685af216441e82d90a2207642818857109a0b5c2f78e17106521660ec81d505960abc156869110a7068c1a0484d8ffa06ec16c8859104602f4426884510a62082426c6ab1046169419a81d903ae056417f82fd109a18be3178143099e2912429c7fd05b2216415e81bb0d56208c1018e7b0e361c9c55c823b10a620ca16cc1d9004607540eb801305be1ae417082d909060d043a687fd1066203408181a1107a039c17e82b9061a32624a7c1c31dbd0b3e167874c929b201405387de91df071c75242d783b20b5a16cc1d905b223ba185c94d0616204c18a880486170c2418587fe929b203c415830f10010c36186880f10560c44419430d929a0c3418b8812929b2084184884491e731dc12c8cfc85930b2415648ef8bce0a2a413c637029220960dd86ab1489208e4778825104e101c41148ef8816209a411c4691045230631e867690c30764281850f03ae0b541458d011aaa17ac10e859b1b49191e0ec8c8b04ca31ba277c1d909de345a0acc1590c8d1ade1638f12832f080c2d281970b690c0634b8691063e1adc18048538bee041c37187270f52049c55c861701c63c5a427c32d1cf91f1e0a4863705da08bc38ac7150e69115622a80568ebb0c0417e858701a9188e0a7874b0606172c3ae461d8c3a188c35147b98a8214742b0464783b2075c32383048ddf103c1fd88608a1b14941aa4501870e36a21a7c1fb0b5d0d2e5d3837f175500861c0838d1b69005600a802101661404286834b069e1bba3d7cb510b791cae39586fa8f5b1a6433b47a58642120a3d0c1c70d6a0c8c1a047998d2e19da3cacc47077e31220f1c6ab03c51e1e26081ec8e970c843a5477b866e389a3b7c5d30ea91d861ed8c448ebf372c1db8dd48ebb1a3c12682cb0905078e2ae81e28eb70ca414847578786375a16bc0ff05ae0a223aacd0b1aba086c622474f9b2e30cc1e18d908e9b17fc157474b829e0bf239fc1cd0066022476945a18cd616822a2c5451ae51c8631686970ce91bce27884ee8ddf167463146e5820e0ccc3778ef88d6f06841a0468b83860cb475246819a6633e412d8d048cfb06a40d1818a8ce719cc6ed8d61043a3442339c6730cfa34c2339c219044e35b2320c1c30652062a30cc1bd0f8e1dec55c46098a621672300cd231b6609bc66145fb996e345413d8de284c3098413b84ee84c317ec63c826118d917ee12f827919fd054e0a284ad061e02b40a9437195c20dc22bdc5790af61a8a2f6c5290bd917ce2f98d21076e34b22f9c3cd0776346a2f1c4fd1f09148674785211a42145c68f45df8bbe178c28945ed80763de22eec98d081a22922e1c6b51f8d16de38581d28b2b0f5460b4485890a319c24283cd18b1163663a825f19f516262948f82825304240948f26856b182415a437186e2348a2bbc1c71dd912f66e184bd1889156e2ab81f31c8207c22a6cab31109152605085890425147e28384ff0ad913ce7c986fe89e3099413b827b191913be277826304ea3622277ccb904ba325a273c1071f222ae2170c6b905c1138e10780c11ea9138626c8eda89a7172412844d1828a0ba2266c5b9019a3d02265c63f1cf912f61118d5c832b0c340ca44b98d7212e224bc151166612fc0c58a37031912461078099177d12262448c69079a3172247c4c303d912360fd81f50565122e1e983d118b5077628e81dc89130f3c1ea8df6890b0f3c1ea8df281d703ac1f244658afa0eca231c5650ad2144a226cab10365108e1f48c37076e30ea1f4c3cf077a36aa1dacc0f043230aa0d6c3cd03590eb61158bfe86e32b846c8826319850dbe294851d1b5d0da628d8e9885e33c444ac859713c90b4e28284fd0ad908466108d691a42086c62d41d38a82157a0d6c3cf07963192047c08f151d021e0e880870d79023e1788359011e084457b81d31616113450780030a3a0e3c0d6840f0f71074e17883590a3a074c4f98b1d011e135426d82d306f606b41f0840b12990b4e0e9821115ee27cc58e891d05a50d8e26c84db0726002a178c1d305e22cf44f983bb16390bc61088af703a60e7448e42d387762cf20d6c1d304222bdc4f98b1d011e01342af87850f161afc38081df0dea0004507844d035a2c2a108c1d309ae136c735821083a729041da83bd1639023e0e98af7011e0b4c55f821d06de2cf47da821085a7074c57b83e304230edc58e41d38882023e5a081d3157e087410c821b167a2b8c520808f04a609ec132827114ce2b2c1788ad6811f2afc26b8f5b163a023c5a084d909b608445578eb71616) (q (ReplayFast.packedGroup 6 0xadc0ea820102da02042ae88368bab07640ea81d7055e3acc156869717061fda2b8c0b702b20dd415b82bf0576050c41181d90a1e07540cc82030ae20ea419188351d661fda2b8c159056e0aec15f8199016e0dd400d81d9018e133c67f821d1b3d133e05b825904ae31e415a8c1086eb07640eb8d5304ae33c20ccc1d903aa204475987ee82db07646ce82571a6d05660a1833703b2140c2878159033209ec32382b50b3a05b215ac143003e004c7cb419982b2050c0ec801f002633cc133864703323e5c5ff419982b2140c28781990b3a34220ccc1d919e6099c32383dd1a0a0f6c2238d0282db09946be83d5185d056605b8159003607646bf8d0b04c632a412981d900460754009819902063acc0a18307103620443ff86ab047606dc409880502da0c8c41041998c1a050c0ec81d5065a066441082b51d660ab43f788150bfa1a9408281bb1641056605b814303b2007c0eb8013066e05646bf8d0b0eaa098c057817f1951056641180b702860cdc03582030676140c00f850f0026174c0858149015e2ffc277894d0646166a0a4c1430f4a0cb4422410b816e01ac0a181d9003e004c10d826504f630bc7cb864680d707640eb8d4f19c209946ae401b82860c1c411833503b207540eb87e90b4a17bc00d87eb0d5601ac3f284cf02161f7415782ad0be21a5c0d483050fbe18dc0a487d91e363b22085c06b0fca1fa400d87eb0d5617bc41185a5016e050c183801f03ae004c15d85f702161f7c3ec8321064602bc3b787ec80d7006c3f585ef016e208c0ec81d503ae05643ef806b023a3acc3ee82bb047635fc6a78d4319e6175413d82030ae2191c09c8b9680d717bc00d87eb0fd2075c3ea82bf0fce1f641ba8e110b263ae200dc5ef059e1f7400d81590fbe11cc11d882303b2075c3ea82b91a9e080c3ec401b88e611bc3ea85ef0fca19bc16787dd0fa202dc0a183070036075400987e10106080431487a50fbe396c78e81070572208c0ec81cb03aa075c11d8d7f172e353c6a18cf3053e01ac101820703ce149c0ef85f91e3119be2f7866f08e61f9e3eb80b704a6008c00987d50206039c3238ca88cdf0b3c3ee82b908e61f520ccc143065a0c840cc406580ca206a2f7c337028502de05b846b08de1f9a05bc2530286144428185ef0cde02dc206840b0fd11f9e3f3884910a2104c3f4466f8cde07b23f3c8090fce10443f04809882a105c423480783b2050c63c8c9704ae0cdc65448059026056440b45fd8a22140c28785090bea17f43ce82cf10210666410819910211fee41181d71082215c2cb80ab040630aa032c2031081018603280608ff312a455042338d6a08ca3f9c14b031116167ad83b30b0a19e23e7c0510f9d1fc66a88cf5043a361a3b1cd1704ce33d21cdc0c300490dd6345811686c315f4299854b07260d6c006800f06ea0ddc1d983e70736106c351856d0d620d823a5c097008a02ca394c69d0d2618b22efc54f1e15005600a85de88c700542314119802a046220dc01508350e6e00a839a825b0054096414b802a052a27ac01509e9173600a85cc81f7005407d46e5802a3b8a346c0151cc9045600a8114804b00540124513802a144a03bc077182117162e28b868c5f08741148c128ab7050c41a88390646156a2bbcbf90446336a2adc591107913c66a0821b183113be0eb8ec084c30c1c130436980ce156a186c52906d10b36166857686171474172416d895205b2184c2bb14a50bf601d876285c3208c4158203101d050e0a1881b0612102c40c414385fa0c2c0eb88230286080c6b085030a1e16741e88d64828707640eb81431d6a1f7c17081c5081a20fa185c143098e0b82184c143038a0b8217ec1d903ae050c75a82fd0fbe103c42042ff882e20fa17ec14305c21b6c170814303861a2c24b82fd0612208c19a85110a06143c28482df05ba0b2c3ec881b102e1e743f88811017a1694267882685fb0b840a181c3092e1a2c41183350fb620c441680bd0b4a133c0a4863705be0b74165897f0fe6209441442e185fe0b843eb81d903ae050c75a88051046007c00987ff015e080c17e42e78046004c236810285c30b840ec81d702863ad4411801f00261f643ef80af05cd0b861708823066a14440ec8503003e143c2848013017a06dc17f8e8106160514057830d10b20b5416f82dd1022203c3ce87f104762b0c273430d85ce208a185c2e11d020bfc0ec81d702863ad4011801f002602bc40980a71862300416a82dd020620ac1318bec85cf080c17342ff828607640eb8eb5061603cc170c30d05c207640eb81431d6a208c10182ff107d0b86170830d8fb2206420b881a85c307640eb81431d6a0b8441f81d903ae050c75a82ff8fbe105c42042e1803e004c05782e705c10bf60eb80ab183d0b9e0ec81d503ae0c3c69f8d51183e029c42c87dd052a08ec43087da85c3201c20687d685b33d8c62042d7906a0b3c421429d853a067a167c1d903aa0b3a0ccc80f103a0654409414390460764281850f03ae216416b8143107206643a588350b3620442c88311040635920ccc2d7028621644018503003e143c0eb80130b3602bc408831b1c4d050e0a181d903320a2c22282888333050c16c819910610b660a1851103b2008c281801f0a1e075c0098e170bde1ae417084830682040c0d082fd0b3602bc1868e271a4a) (ReplayFast.packedGroup 6 0x394a14bc085011e10ec23c8359052e0edc53f4297876e147402682b514020a5c1c78c41097b1bec385840f0abd0a5e15a8a0114fe000c14b447983fa0b82239c6fb0e163e62214c58914010ea60168f6a868b135c26d869b1cd62bba170c1b1034e27f417080e302820ea41bd8085011e10f41a243a994f20c045688375856a1622157c525055d0d1656d82b5010a023c34a84d509b21a7c215843f08f62b5452b843b0c1a18b42dc8ad10016399c1c08ad2860b16e43db42e9856a135426c84db130a0d744c442b585d20cdc15a4301810a10ec04742eb887629fa174c2c705d22a6c5738275059229c2174c2e905d50bfe0168fa085d729ec13d82c914b10ba613b827905cf0b2452842b5856a0b1c56d8a7904f60b861648a5685b7007410b42d7801a3bba167ca1b16060e0458a42b5810a023c163843f05690b26042843f011d0b1e042843d011d0ad615a8a9b04e6294215ac26f04e229c2157c2671d790a7e1c68588853b00fc081429b940a0df41c28a008017136426d839700150a6601683ea847716e42dd823b15150a5e1c78e52847702fc53b4207803a10a20f3c87b10e6128443a41d78afe0ea20acc1010c81052628584ff0b3902161dc814902b202141ce83b9010a052434d81d6810b05241dc80848293057c0a44085810a05661e58aee810b02140ac891d03af0f4c51c408583ae15bc28581590afe2aec0e883d31472079c1ca80851609079e0ac81d70afe2aec0e8856f06b2013450383910882110c2168b051652169c58c83450a3216e401584f90e061c2c368840283af05640e5c5330b39000e0278051000502161a28359009a011426c84d71f5a02cc214808516321104221839f1652169c50385190b7200ac06687ce833b00347d5419b8b7216ec57980bf158d05661e883b91649052626b84db1cd60f441e98a4882170b1c1808b9505621a3c42940b797a209ec5e5406b98d2086c6b8406584e60494266401f8a52287a00dc01b0286019400f87ed06561f6a00fc0650036208c19a814303b2007c0ea81d7002602f4035880f10660c8c19682e1105620040578145036e029c05b8c1b144e0cdc0cf8c1d020a0a5c156882880d7050c1958065028601ac0db810a80d701940a1806b063e2112035c0651042050c035814502170ca4406406b9046080c05e80b7000e208c19a81d903aa067c082806b059220f2035c1d503ae01ac083829705361ff416d8d3c816f208c1018143060e1c7c39b8077846a1a14764406b82860c1c411833503b207540eb82e91a761cdc0cf810705321ff416d8d4e80cb01943f487d90b221a9c41185a500361f6c0a18307063e0ca43ef87d709620672032c64b081e006c41885030a1e16640a1881b1c220c7c3fd402397fe31141328c2e8037056405b81431046006c032833700d6206c011820306462102032c01b02b202dc0a1882306760cdc3d2806500d5006e0a48159016e050c0ec833b066e006c3d2832d00ee35fc68582af04c60ad4403407782b2076403b82b50c8e099c13d8cf280ef140c287859b016e05640358149104607640e581d5053e204440987d3104208ec10385d10bae33cc6178d431afa079c78c870c8037050c19b88230b4a05240ac801b016e007c00980af00ee008c19182af0336204c4a6810b17fd066e035882303b2072c0ea8203040e0a7440887d30ffe06fc11d814519e630bc6a1819b0066149c0f386351ef50abe0ec81d71afe1d54408823b1025008e00f8013015e02dc0ac806b04a6050c281850f0b360cbc17180231a16370c62285731cee1c32011c2530a06143c2cd801f002602bc0ac8023053e11e43ff811d01ce040c3234077803e004c0578143066e05240ac80b70a06143c0eb86af0d4e0a7403b859b104212f414fc10b09dd01de00f8013015e02dc129814303b2075c1918813107e25343aa810b05ce01da14ec06b04a6208c0ec82031022206411d82e71afe33cc116c27b1915066e41180bd02860c1c19a82eb0e661cdc39a87390e4e1c743d5822d03361a2414f422d853a1f0a0a4c29302b2052405b8823028614440ec85030a1e075428481d7059e0cdc3ce806b055e0ab4101869703520c1416b4159829214440ec85030a1e075428481d7056e0564149874d055e0ab442a869703520c1416b879d1c2208b20acc1490286140c00f850f00260bfc15c881106ea0b5c1908323015e166c0ac437585fe0ae44088839023a02dc1298143104607640eb8203045a0dd44f4825b04e6320217fc149016e0bfc2ad8473104607640eb87ef099e1fd22adc8230a220764281850f0a12075c41d879d099f08ec101837504e2337a116c01b016e050c18388230406056473d83750b161c64138822c85ff0bfc23cc149103a11cc3f742ff856e052400d8143067611e43d282fe88f3052400d81430a06007c2878013015e05642cd832305ff210c42087f708f20bfa0acc1d903ae0564138825b17fa066666f822319f9056605b837502b2086c0b6c2231a71056605b81d9099e30ca0a4c01b0286208c0ec81d702b20adc15d82bf067606640b685d304e2096c1398cdf18da080c15a85d502922ff4053880282db056415b82bb057e06640a1833b016e208c281801f0a1e075c00983750406175441c855b106a1e94191816d015e166c0ff85710b7905b615d82bf0fea))))) (q (q (q (ReplayFast.packedGroup 6 0x1be016806e8c6318c41c7838b1b5d17e62fc8b928c6b3554680821d1b4913c62788cdc8c632e941c48baa8c5708741148c288c3b18745bb822116f9187610e8227171d181e7218cec876b389c1da821f044a33ba302cc1d044230d2301c38f170117fe1c18385170d17f62fe8dfd071e2f322fec383070a2f7a032c02b00c917e610c8bba8be3356c10c8da486fb0df410845ef8b0e3b322efcc3f045234122edc2251885175e113822918691756606822319d917462e8822b043e356a2e8cda5044635522e4cda5186a0f6c6d045c19d7217041118ee08b832ffc10e8c1c8227044c305409d813a28b22dec52b0af516ee35686a513c516a6292852919c634e2076c12501d9169e007835a8b43197425784a11225136e26d823e883f107c3cf4599876e31822bdc2a30b350bde2c382f68ae7184c67845718a62178c2cd456f854a093208dc01702350bde17b8ecc85c31ae417042679a1633cc1338c6e89df34242778ca681a73ea45ba40898112034a270c4e10c0a144a2b1cd8f04c633022adc0150e5115565e98cca8a232fbc5fa83c117e1142630386030a25140e0bc80be89f3102c20683f889df098c6be411b803a046a26dc2f50099136633186690109135e04c80c489ab184c6e644d3910e27ac5e1837f179904de05680ab10e104be0978137009904d609a8c62812b02543ae820e899f024c057410d821a0aa4151851288c3118402b44cd835606940c544bd8d2e1a3c316449189222dfc1c78d1e89230e241c58b8688f30e1c3c4444d8a621682223c0cd1e6510d613d85888853369c13d8c98817700ac05d44219a260e345be441f826204f402643ff84e6345a1f1c1b301650dd6606861318210d8e0a5804c86c3035c01240d18a4e03421aec10d049904ae095835d18be086c6b5435d843a08a4611413388361262095cc051a4e088c67340fb99d6302c1118d308163010c0958133036603ec0588171017d0d660d28ea086a31bcc3b18c708217090c18f810a81f7006c0d9804301f602c2031c06300be01321a3c1ab1cd2387c2d483f2860301441c38300868b0e7c7a14301824a00ac03942eb82e20132157c03f055d0ba631f83230ced0b9e04e804c85c317fc56042d98386053c1908186859f01844a3858f129501862c985971375000e00180608593000c2ef42c780060d8215ac0030c390abe00189fa8547000c2bd429b8006113214bc0030f3508fe00184908477000c269420b8006158a0ebc0031ded06ce0018bc68363000c2e041a7800633da0cdc0031e8d05860018e3e82bf000c362410d80061722078c0031e1d034e00186e4819f000c32140bf800638ea047c0030aa9022600180d2810b000c351404d800606ca005c00302e227ea001c00300160edc1e684d709b62a5c0868a868007013426d84d900060dec067800b06fa135c1e683b716220434582404d86ea002e180808915de002c1de8a308017002c1638085011e0b240018a2503f60a42005c00302c22bac15a84db001601341d0897907c22bbc1a283e302be0844497404d809a000c0b08aeb07c22bbc044c15f13e62bfc1ea8a30809b0d641638b03000601a415a808509aa136426d8985130601343098ad1027e23ac0de8109131e3b42026c00b056a136c4bc846f12fd002e001816115d6002c1ae82e9056a136c20988a08017000c0b08aeb05d20ad426c84db07fe260a001c00b0006022415a83010851002e042808f087a0214047843b010a023c21f800306f6013415b81b10d2a135426c81a70d3e050423d862d00160a6a001c089009a0adc15a8085011e06c434a84d509b2069c34f802d058e000c1bd843f087610ac0a0847b0c1a18b400582cf0a4e3cbc0cd85b907022c1a001c2c7009a022415a8085011e10fc21d858914ba2c0c092804d01120ad42c48085011e149c7928a0b0012000c0288f3706b2082c1b1844714c1007e2dc801e811327e40268085011e022417381250876183415a8a7f017e0d64005862515062a6c1c0823b1ccd0226042808f011210fc528408993f2013415b82b5010a023c0d884d509b2069c071812502820b1c23d8a9b087610ac1bd8a7f1d362a2a026c085011e0134175804d13f20a5c51180f106b2002c541838100a20b2452883430052279c15a8085011e136c21e842b15362a2c292823b0a1a03347628e670e821d243a2808702461d6436f878d14ea107c2108e3d1d160f8c0a386310d4a2a1c044823f018e1f8c35e40f1859229441a9802901e1013617082b5055e075c02682c90b120ad4042808f09aa13641bd838d070211ec1ac842b023a002c58380ed14c1013601682b50c1a18ac1ac804d071a3daa0ebc1d706020b2452e41d7855e00b40e68297056a021404784d709b60d44086830114622bbc1a38089087a10ac5818af30a4e03341518adf03ae0d6400182d883af0214047867109b6135c0868aef068e0ad40058aeb00a21cfc10d81d7156d0d461a8830114610d461ea830115fd0abe042808f055e10ec50042af852e27bc1e183db140e057c50a40f1856a021404784d509ae29fc28d843d08561b3454d8a8b0e921d1411d80cd0dbe1e342ed835101e102fe15a8085011e29fc28d838d1d8a2a2c21a80bf15360abc53b429793e60214047843b056a0a5c5038aef150e0e2c294847906b201340018c41097a) (q (ReplayFast.packedGroup 6 0xfc09d811709aa1eb400d80f907e60fe200fc13b1f1a045c00d86b505aa007c2958244803f045c09d82d5097602d40c6844304a6192c1bd85ab0862042c76787571e06087c00f83750d11135621f818c86eb08942eb421f843e162475784d51b91087e1ba8573043e1ffc68b45738ae633b23f2c0ad015621d21dfc2251d5e08641df8c2489770634080813a847708ec042418d82760b54148813b88d20bec3f28117031a04ec477418d8fca05240c6843f022e0ba43618e1705961eb425d845f088602d419e86d908cb027c08d846482ab15fc7678ebb0fb605523f2c46910020bea125c1bd0fc90376126824b01ba3a7a400c1170292098421482cb049a092c00e80dd1e0e3a7a25bc6b3096e23021e2c0ab10d5027e04f83c508c9063640080fd031a11a417d418d831a20040218149022e09fc76e86c3016602440bb8171033a385c165845f05352006234880104c20bea400c18d1f5a052408b824f1e123b723abc757081610344474757911a103c4a9474f8a0a182a0c6c1170386125c234818c8d2b1a5433746d98eae1d3c379418d822e070c3fa8e1b0f5a063404f86d88feb131c08b45999a2209c46ee442988520ffe3fa859907fe31c22ccc26d04d631e2214c4290b32342c13c8c6e89c31a4427047ff8c26344a3fac26f04d209c465c401f97fe311461b801f187916ae1d18f610401129e25884a686d70dac2d583ec89eb0fe41cd84f507e11a861f683ef00be1a823f5c7eb081e0ff44e447eb919a0fec45f46df8b7e1b7a0bcc17902e602fa3c4c01115510c363f5830d1a46146468f43f7880e0fdc20488bc8f031aa4205840d119d0fce1cd83f28eab32ac13d8dcc88231d5420a841111451d3e13b825d0e9d04661cd811907dd12fe25f8f5a8cbf0dfc5cd44a7894e276a0ebc65f0cca075a36cc3f107f101ce36c80728787371c1e18dd08dbf3854207840b11650386070844a89771b7c25d879889f300bc01c8b5c87f313e41fc4187835606940c347579a1e38743fa83c30eae09946c143f98f1222ec1fd83f88d5f16943c045a1882e16821f3c3e707451aa6465840f13c516ee2dd86a90d5e27923fdc7fb01090e6e060839a8ffb017c1f947ad8d261eb23ccc6910f311d5e3ab8c508ff7023c2d647f78d1a19da3facd0d1b0209946e645cb8b963c323f5c30d0a4e14746fa47c39172103c4dd45dd878e0f646e2449582a212522c3cc7504f234da2a2ce2b0a89138634b869d09c1027e2be809e85f71f0c2ee42db82ee0f8a15cc7eb05720afc49d423b8b0e0bec16d823a87770f341dd8dc4859315245ea40038592005c00c8002899f133c73f87ef812204ba2a6c68d0ce914262848e788a0310fc0d642e781320b9a1a5c0d704150196309851900c900862808021069504de09b854c8fdb006406280d88caf10f40c7461d8cae370c32a8dbc8bf318742fc47eb91ba239415d88da8a0336bc2808ba48fd308441c587ae848b1a3412243c5813601321e0c7e9078a0f5c1e047e99b6236f41df8db88fcf06dc43147e5837e06e442d4635887e10f414845db9c6e36c220cc4190bb618d22f4c5e10bd2144a3f1c38d0bd90f166d683c51b551f865d7827b16c51f7e1e68bb08fbb1f74138825b16f11f765d08257171510de21b8e6f1b611cae3358116858b0b1439581e08fb7036412647d9898219ea3ebc5ed1b411f5619d82f7010918166748c09044634ba2f8ce8d0cb905b6608816d19e1176e110822719c117462e88605188510662f88d08875b0eb420c85db1a111f4e19d833905ee3d745c68e25010a0aac26d45d7843e3382128c0d904a1000e0ad8002875b10642eb83ac8db31b6400247d18b221a9c3fc47cf8952230a214c4291a011f2635c8482883330d468082291b4906463cb819108311f0e207840b11451ede27a83ec8f3b098c6c0479b844a319a245ce291bbd0b261648376835b06b42454789881e270a245c48b1be20f5462b43b597f60ed21a8cbed077a32ba130c26106a11dbe3818d128ec71d8c62b816717dd1d8e0b4816319790b2632482c88dcb06a43724755880a26323a6c4fb1d851d261278b8504151d1601c8e828aab1ccc08b4511994a341c1318d7a87b714442aa83c907b632ea2cdc5310546197c2cd47418a3a3b5c0ef40d981ba0364026462d8d6218b236fc6b50dbd1cfe39f840f07f6228239fc8a507fa261a39cc7b90a3a3f3239ac03b0e69191e01a86468e6b00cc01b8bee8e6714c433282a30b391c0e381827504ba324a381cd8504c632d2379c6f30e0634741e38c028e070efc1e18c0a8de7301c68d83d91a551b960d181868b4313742d046c58b2624d22ddc6ab0b7519760dc87c885d31ad417444e780fe01ec00d802486670ccc27346238642188a2ccc27504ee32a221bc3cd076e36e2158c4370d8904561588b690229126e32e8598886f0f2c1e88db08267126c21b81328c87190c6fc83d3186d0f061e08db68d8b36f41e68dac8b331b14748859889c3138404246df8c7a021233cc6990cf11b361c18bce8d8b3a4462b46a3976236840928caa8d3f302c10f8cea8d2b089410c8c268d1330d4680821b1aa919be6b08c4b04363442096c12d013d19761e983b907963152323c03917c9190e1e58dc08c7f355c61b821b1a0518de2998f428c0f181c1138607043a358a2fcc5f91711) (ReplayFast.packedGroup 6 0x2e841c7804f003230cc06383cf1696364410d82250452354c6c48d9f1c9e14cc1ba4019802636740008ba10032325c67f80051a8a15041c784811b121474041855f0f161c0401386f5044e367a041c0131b3a16c46cf8027802636740008ba1004e047400c8c9719fe00141c784811b123c241008d5305be0b5410c801f01a61c0c0c081ec804f33fc0098d9d000a35142a0800117420e3c027851d05fe1e7450586cf0daa168c3c58efd0ea215846cf82bb1e1235fc6a983370432362200cccff002636740028d4500022e841c7804f0a3a038c39e8d7f00320cdc1304019871e013c28e873d0a82310450583a90df21bec2d1870b1dfa157c55c85f70b661e0a000c01b19fe004c6ce851d00020e241c18d911b2a010402e8083023a04e409e813f0262325c6bf826f003230cc0d98025019203a40ae8efe803307e40098d9d00020e246c8837b0c6d000667f8019007600cc6c88c33000202746cf400199fe00640198c33006e325c01d8d910002009c00d80051a8a004c6ce85410a3a16c42af87850d7e03d40418d950ed60d946cb83df012e1b1c062834702ee0222041c05d072a020a07ac01919fe00dc09c8c96803300146a280131b3a150467f851d003230cc0978d9f0b62157c3c58701074e07ec07a412f803230cc01e89f71b2e02741db8d90813b0e7c48e401999fe004c6ce80051a8a150428e812f0abe0f3c3c58d910e0201047ea83a70e1a086c1128d9f1aa636240fd857f013a3aec6bf82e5192e058400c839f010504be0098d9d0b62367c1e78d91020714cc1a24013802604bc0818d90825f110c009410387960edc1e78d9b1b2e3d4c6194013825e004c6cb81ff1742040c6c8852f072638cc1de8c32802704bc0ff8ba10206364429783931c660d6c6198013058e07e61ea8d9e820700146a2804f19fe325c294838b0e7a040a097cd9519fe325c0028d4503fa07fc6bf8ba1024a09bc1c282ff14161b3c29186bf1b3e1dac72f8d96820707f46bf40f5807a094c67f8d7f1c2e0c2c0ba8c9713d207e404881608133147437a838708e5025628e838700a21e72002c503000a325c0fb8d9d19fe07cc3658d7e800b0b040028c3319fe03d411482250436367c6c48d530a923c1c6cb80950276060c1e38d9a812b001461980f5012a33fc1128d890436354c1148d9f1e0e026417a812e81eb07d45d080051866040c67f81f71b3a2aac07a4103800a30cc0fa81028583140c12981f71b3a33fc0028c33018e3afc07acd95079e0da402b83911b21025667f82290436367c7678d52800b1ee400281f30515001607a81f5174207dc6ce8cff0f72001404a8c410df61c2c37e872d0dfe1b4c37c86bf005a14740698c97080636540f98f611afe0a4c09282c0812b094c0698260800b1ee400281f31c2d00160ae8cff0f7236240028171012a354c10c81f305163a043ff8930800b07d45d081f71b3a325c002812503e635fa07ac7b903ee367408e80f5192e098405a815d0a06001667f8005188103d602184cf01ea010c0ea81c102e2018c3f7802481eb03d47d447b983e635fc0fb8d9d19fe07d45d08481192e1b2e185826f024a1bfc37e86d30e5a0c046ca8f6105260b02281c1f517410b5e74087568207031c5d040059c6a0012005c2d700b200340058177017d00666bf82530032003470b8cff04de325c16b81030a05073e2a087530d7e1b2c3808785039e078415d87b88ad309d4193454d82861ac42b285690a99200600d801100323eb43f947ff9266105c43f47fd926624bc20a887e82b70c7c0ad430586920c123fdc7fb08d223fc433841512051fee480840b120518262be86088fb70a943ed45958b2a352a3f3cbe717ea08745f246478e6a191a1bec37d02550ae612982b88f5b2b2447046798d2619e20c8c3210321077e01981de8f3b00b45ed41f19ec21ff40f840c580b203123b8ce211d3a08fa202c4050e051dbe22183a28eab318c2a482108e671d546864703928e1b9620589448a9f1ebc1c785ba8173153c05c46cd8dca0e3c36646e59bfe0e145f04405880a101c4a9469f8dca08fc37280f08d2b24bc4a58937032a24f2341c6830c291a26033839704010dc61b883cd016e367c69c826319b116a62d48e708cd33564682821d1b79138633484e0834f3bb475681a689c30a8c33486630ff5116e270845a8cdf1e7468646458bd6045a315c5bb07060e246298de70446359a2c6c7030b1a1dba23ec52508f9166e34b868f0b3517862dd87af070e04aa249c51d0a32145c69c42158f2e085410b86450925175e08b8f8d0fed17561158c0c8b7737ac2dd85d48b8714cc7eb45bb8c5637aa2d5c1b50fcd166610e8c2c86f3154c1bc4585843a357a2c1c3cd16b10c4e4808957062624fa16dc46f08be160c16a8571059617847c6860b0e65081e10383b282e702d402182da820705cc0814583866e007a2b9c0a7123d12ae43a84ab10f5129e04781f086db0db448a8919094a2442136c59904da09a4699436d895a129a061c0c306d913561908ed8897713742dd441b8646170a1b0c5831d7507660ec83608267106c099410d83b20432005c1a100150fce04b858484772f1411d43759d9e0ba47ec424588521dc470b421f8d2a1a7c337418d81f205a40b38bea8277003c4f840f99932368c0b28c34803f11a400f8399031a))) (q (ReplayFast.packedGroup 6 0xaf408386ad037a1b8c39387a90612049c55c861710fe038c11c85cf051e0cac194831f11261fec441888f10fa1974319877706e906c629681b10a250dce137812506e5024e05980918122024c20f434581561fea11fc5250a1a1b043e5411386fe1652088cecd068a08fc282850b0222044a1e3c1170aaa18b20e6c6c51266165c4c9407d829e0c840c54079803601f403c81cc8787060c74043bf8d4e1f021decfc900a2285a1d8c263096503e61d680f90ff5099e3f38223045231aa116c267045a00341318000845b099411643a9988200b42794383862a039c074437f879e0f3460c436384ae09bc6498c8f06fe32421a8c25704de324a1a1c949057e237a17ec26f197d0b06138800c85371d2400e87ec83af24f4053890c839b07041b140158a56188430d8565054600542bd417d91c2238c20b885c825f152409740e982fa32ac0748cb708760f44659417d81d20f3465b40e9839a03a45b28637195605f4219838282fb03a45b2863702f907360748b65073e0dec6388cab05b600ec64c835102fb32ac1e78bec81d3075c5f680e90e962e443fa80b481d3075c5f6817d196a32ac1a1851b071a0ea40f98c7118fa07342a082c107960edc14d8cb3195e3f2c2be844d1e9a3c240068cb1190a0bf42dc80e887533264655802f02fa32d41c681d717da0d460be8cb507960edc6598caf0afa11347a6800d1962184c2dc83ff0f95075e0eb80a301da0d420ebc3cf195505f60be83a9195505f61ce844118e2003429381ff16ca07dc63e804f123a2fb40eb81fd085205f20ebc1ff08820dec5b281d7070a32b20ebc54b1e46050c295843b03ad0ea61db8e5f195d0e0e1db8cae84d709ac1c18d170452378a1c1c225045634e2135cc1118d2089c628425584d209541358c6c828301e40a0421f8de6087c1df83830f290bfe17f865887370afc53143958b9a1ca21bac3350d5d0026092800884833dbc12043618c263f12110c221044e0864643422198ee0884635416986c239b20b3c39b07dd058e0b18cb717ea05a46684123887a0baa08fc123023e1f32045c03906e9012e025808b0d79058e1ca816702c631921cacc4f02ca376a1c1c5dd07850dd623e850c86cb195466840879cea0e3c0434187830e1a7a1b0c361044e16121b0cce5044234321a2cb8d0fa908de2d2823685ff19fc341409b81360e6c1d842f58a9216ea037c28306bd002679b800900dd002e77a8f590202002a07ac1ab01e90bae19184ca85cf0d4c3234177837216aa02fc05f09ad02be02180af02ee0baa08cc03d02310b262f782c885cb15141f242e3881e0ff44d442c785ce084a127c3cd07960edc70142478b8a17fc301418d848e144c0f7824c81f3063407c8c3f02c6328a11ecacd1d0107c621d81ec82b73a0436f40d58652056a043cb6f07122d9a038c46d17b900360068cc306c2003466183cf076e0f2c08b8bf7199a334c25f80b4801b03541ce800c802311b436f400d83e216fc06a81ff16e614bc1ad800d00220144664854b1ee60dda008c0d503fe2dcc34d8bf7018e14bc1ad801118f2383c03886cf0da21c2437d870d19b20b1c27484ed05ca2f2412982f51912021c74a823d05c600040a4824e85eb03542978fd685cb086c7eb8c88858f1c3466c81df0436170c64441f181aa14bc1ad800f001a31e434d8bf703fe2dcc0f882c719b21c3437c86bf08ba11ac798856d05a60f246648539199a01447be42c781aa14bc2358f8d0ad907c606a852f06b600340f88cc90a96391a0f8c0d503fe0e145b940d5858e2fdc06a891d05fd035606a81f116e50b1e06a8b7303e203545b982c70c6e3362163c2c70689035606a8bf705ca33640768ccd08760f1c66942e599ae145c06a8bf700520e3c06385b108f233241c882f518f1035666b80d505ca16c42998cd885cb01142d882e519b1035666b836518f2147402280d506f60e446648f990f0a02cc35f80971f920f8466640d5923a336471984fd18f2035410e8c8886cb335c1b2838f128d0d961b2839119910d9666b809918f10d861e68cd8868b0f2466642ff99b20f4421d8cd285eb16c4114894683e307c41cf8cc283e307d40f8807f18f20f3466c803b13ee333463f8c7903fe335c16d8ca906f614741cc8cc900aa073c3b542e5923a1d2c0a4859d08d2143c7d684f485830e3c28e802d009e2d2c1608fd4858f0f540768cd885831bec20785b68537013c28e802d071e1c142d186d30f0a01c420781d2840b095c00041f1879e2fda0d9c08f03e105ce25a847a82e302d410281b302fe08140b981af033a10fc0bb80fd02e20a6c25c81ed08f5081607e845f08d206740bb817102e606bc14d8043016605fc16584830d263dd41fc41f9895e1f3a0ebc6290aca1fdc08d416182c223da0e5c695129106ce22e86de835310fc27241978c3a369c6d186511b4905864ef82bd133504f60f78508826314c40eb411b8a56114408d856c825f0fb41b083ee823718a430f85bc81eb06a426d40ef975e09945cb40ed8afa072a074c2050ded034e2d88d06818b094c0778428813b00cc39c408986be10a2041c0070b221aac2d283110c66020c3078196810718cc3558f2b0f1e1ed42da86130cb101d608d82e6804f0da402b401984de03b2009c30b024a388c03a4005866e0802000ccff000a35140098d9d0002) (q (ReplayFast.packedGroup 6 0x43e0878140849314641b041d588120b8a018c2e70061068601d830881eb068407a413d85a204f20c6c1d50319090602e868880a301443e1402b86ba0aa4015423f84b609cc6364001801a000412c822c81a7034c684421b8ef61702093c3370047008c10281271821034610d80d0817702ec44880ad10f1086e05d80ad10fd082e18f8e8084131ebc2e0812500e507462d38efa8363163c1df41a984e609c463b41a3835a3d1424d419598ca086c6b6412784b62ff2017c6bb039206a2014c02f0dda2dfc0148c0280631cd4601803118e501de38b872f00ed02de05b812682f70f2c5d4415f8a3e3b2a0a5c0e91a4a09bc12c8cf48207122c081879b1a69040e11385d481df184c11f40ed832a1c7411a40cb81da032c75281a50d6a006c2b58567003e03bc2bc85e881df0fc42be81b081971ad400d80cb01de005409840ef8a56006c2eb40ed9d020fe206cc1f3047a0fe2066c67102b502ee05483448117131c21d80cd017619c4335864b087e10ac03e80b5188a30d461b8c3d04f216e404540cd81da033406c8671054503b606c80bb08de04da06cc0bb0ce219ac263801f026d03461e287fa819b032c1ba856b0197199c330815f0a5615b45a6829681771304338866b087e18d42148410816f0adc1028680813303bc5bd408d807613e201cc039006e28d2042c64902bd01ce13387e718ee086c64340518812101c467404b872207c436f83f9005a001c221839f073a0f7c2df8757025e383c1da812b0f5e16ec1838fc9077a1dec3a980c70b821b5418087e6805b03b475583ec800f001c1cf8092800f00b400340458492172c126402d808a02d40bd81af030a0e440f6874b07de0fe2015c08505e6082a003c0b5008a0e442cf800708761dbc0a1819d0296070c0c5400787221104221843b085a02d401580070b3e00b40ae8e330a2a0b3c30882470d9a111c5b68385198900b61e88006805738cc27e891d008a121c33d86c9038a05ec73081af0059001e05a80bb035e38cc27e842d123a10ec22083910056001c24386c9038a3984016c3f51e0900ae48e859f072217f2003c43b088602ec33e815d1c6613fc28a842d123a11042cf80cb000e2dc45f184471711001e2cf8441088624742168e330a2a13fc05d815d087619f406580071a6a034470440078b3e1104221891d085a38cc28a84ff0176057421d867d01960d2421d84430cfa057471984fd0a2a247422083910132094c19284eb005a31dc6988a931a72349c67780cd005608242dc8e3d0a7e01440e8864f0c9a090436b80730f62113c02586f7011a15d4003402d805a310437c86ff0df61afc369870b168a100c66340998876110c0d781a31c6613fc28a842d123a110404c8d391c1600341b982771b86098c3ed8000813310ec221867d085a24742208391013231dc0328337020502660ae81af034638cc27f8515123a111c6688277016e0aac06c824d054a026213bc981094a1d2c24a897a8197381c6978ccf1c0a2f6423f827b1b760c9c06480cb1b3209f42b740bb9c661454216891d0876110c220859f008a0e4405a815d017605ee0bd83e2817702ec6fd8e071a5e333c7028bd9006e3e6c29b40bb87920d9405d827704f231da05dc0bb18ee2dc4199829881772d1469880bb17110f2669c800d1bc603342b443659bb60d94074421584ea09dc00640a18142085479d439187220ee60f886de81a338340688cd4840b09c4102437f822e0dd63958671003d0d9e37788f107fa21921b2cd1501a23762199c0e90ca60d92176c14503221cdc17643058c5e13c2081cdbd01a2342203ec10317d601f464d874b193e0ee421d8ca2820701f464d843b07a6328a03ec353066601f464183cf17d60edc1e580b5022e327c29d8ca280fb0f3c5f58c6f00fa086464c8a250796328a03ec3cf17d601f40818b63071631bc1db83cb193e328c2be8a25089a10a40a64099993a329c2d8830518f607d45b18045013231ba182cca118de01142a08559194e148c2d8837503a61e14182836686eb32941bd838f16c60dd40498bea827b006c27d85050279040e0818c9b076e0f3c64f843317d50dd61ea8ca68133026410e836784fe320a199cc9b00fb0f346534035838601f2017c035005e00ec5a742ff85fe0aac3f042ff96f6189c5ae42a38bca18b4263879883d3071436f4077828a080c03b41938d4e064c3d482ff0c2a1ef434381e883271a9c3c987bb0325041e349869d05461072058c8911102041c446400b8162002a184c02d1cad07e6220843b1c15034601b80d083cf079c0fc88c50946232a068c0d10dfe1b7437c875904f60fac71c84a91c790b0625584ad0962232a0bac79f007a2f740ba8367017d0aae13782c0809b0aac02642e9868624ba049c03d012509965c6820b003a083a0ecc087092209d45dc411f8cda19940e281c306820b6c36f40799d5219f42668078800f001c08f41c1800e1f320dec0070665067e003877e832b001c3784191800e067a08ac1d9022905660e081890bb206ac03c8eac824f36fc68282651af1041e356885d037a041c15e85f706121dd4768849d02b2224c0c887fb0946222c31e823310fe039c0938b210dc2173c39282e915462ae20c8c32d0386125c24f888a82b33b4424e82930cba12843fd888b02a2056443f8191032a220a184c0070bee) (ReplayFast.packedGroup 6 0x204025807f040e112c19c868b04660aba03fc0d100fe041c27e807b025a11bc1bf8399009607fc08b8e2f084e07bc1d583f88137041c27e80d108de0dfc03f8117035606940d781b3013e3a5c04d41b381a20e64016410781a205241cc8e5d01b30a8c1fc40d18dbe034400a83971cbe00b601683f881a30344220811701a219b406e80d9034a3a9206cc6df022e03440838609039a03741d183f104820952068c6df08de045c06e868b022e1b7c00f832b01a2067c08381cd01ba080418380d90d2e1a4417d81b30552016a068c0dd04021b7c1bf801f022e041c0e686970d22036419580d103660aa41e980b6839b03741e3855509b2007a083c6df020e3aac34e85551f1a03742bc8117053a007c10084e107ce0dfc11f81a181ba1a2a0cfc11701ba1a2c05a4189809634320c1c6a50bea067c1cd408d811a09341ea8bc282f303cc3ab408d879e093201fc58b0642070c1968307039a00fc21e8189100203d4037821b00e609641378cdf04462ff201fc03f030605e40e18445053100e604681a10071071612e8c8e82a327d40e280dd066e19e405a8171099a0fc405a8337067e05441f941c5816a07141fc41d582de07541fd88b0827f102420388a48037006c09f41278036049a04dc01b0135046600d81188547006c3db4133803604ca14ec01b0ab504b600d812c8533006c3f9429781ba0cdc1da42899a0609ec6d94191954e07820c7c331032106062778181031d004e063801282db3c5424c403796fa00dc5dd804b0fbd00de0258bb1006e0edc72f8bb2806f012c5d88037079a2eea01bc0dd17460f3c1e583b716a62edc5d98f5301d200dc137814b074e1bf43c6851d087a2ef430983af08562ed2035c613004b05b4012806a819303246c68d8b070e2e6213ec1f31b8509e65f98c3f024a2d5a13bc4d502e200d20b7c8b504f2123c13b89b3121e05bc3c389ba84ef385413b8f51137509de00888ed1c2a11744d784b50c9609dc23589b90d4a05441908329060e26744be82cf0c66174c3d3839a84ef09dc70a4279881a26d213bc90f02de26cc138c4b503d9099e00a820084bf089c1128c5a84b711bc230425588ae0de211ec3531dcd0576246847a80f303f403c414b809637240ae814b009637241db84331ba5052e12a814b1bbe012c5dc8dc91a2605c4074843504790956025815d1b91052e025814a847b02446f0415d879e31320a5c3cd1b91036e0ae874504a6178c06d40898112052a10bc4410c5504460e3811083bb0bbc13241d18a5e0e740e8835b052e003c0ee41ef89ce0e8a0b7c8b5045a12a40a3815d0c9605bc3738769098a0e940f88117016a318a076c33501d90776169821680af015c1bb85531cf1076e28381ef145100ce7dc81db03ba00cc62c422186d23ada10fc1250761036606c800483f31104000414b8296095403e827504be33ca0c8c1450321073e27883050aed07061e181ec834714bc2b6419d8c863b9c0458116831f23cc684418184de095c64a4167870e0ea20b2c27504f22e2a0afc18503020a2207cc18f01f1055620b892882870884074413f835e0d6422d847a827b04f459c4039807231ca00ac0150dbe10f40f64015887a0e7400a852d0346045c312846900360e5c05a8fad07f204fc12787b702ce0fbc3ab87810b8e010c0d585970e1e19042b182fa827f02d404b8347016604fc0218640827f3b2c2f18424802b0e7400d852d002a159c0d6868d109e02d209cc3cd174904d618882031e3e1c543d940dd85b60372048c091022d037636f811705b6037433581ec81bb0b2c16a82dd07721b7c0e281c9016a0cdc0a484b702aa0374260845d08ca087c36c87fc826314bc1c9834c824f18ec31c84630979047e358854d0e41032e20b87ac8193032432f8b9e81930e041c68d928123047c05a40158c8a024400a862502bd0056098866d02860052048c1fd0ad607ac065857080e30674038405b824e387202cc3d518a501561a78743056e01542df809100b2016c09a837c81230154097809106fa02be203822c812316fc15b805b847a045a02cc401045901561bd80930b5d01060ee84f71e5232fa01dc1450c660702012c16d0452166200bc7891dea05e414e400d9a7207fc02d80550076096c00b804100361db40488bdd001a009409f80591b85015612d805b085a381c634844303f200340b28b450556015202dc489002e00ec5ee803b002e00f42d48139027e006c048800d1b86009402cc2ab0191005e0ff8e0d03f6016400b800d00ba38046e1830b0dfe1d1c00384391bed01666348017001a01646fb81f902ca07ec6e182ab085a381c5a281ff04b501661a98488802f10fc70584431bee005c1ec8c68802f016402d8017015d00ee01d8d3880ab07ec6e1403b807607fc706403b80760e64700403b83f6370c0fa8d4d073e37dc01d837b0b5201540e7872307be11a41fc425b8a463a4a126c58316a908b63ab888f08d210244a3421d85be1f22016c02d022d0006000822c805b0fb410e802d0ce20b6c345823f816a126a000c00104e208fa10ec01b05b605241ca801e815306dc05481b083170eec3af4151838605444a781710315067e3d4819e833310f40acc0fd02b106566f48eb11da105062e3825080470814011816d04b6066207dc0fb032a08741148c26819303243c4811d1e6d)))) (q (q (ReplayFast.packedGroup 6 0xbbc08c804d0d3a2f147448179027602ec0c0825b00910136023800f003a1f4c17782211ec207cc18f811906460c8419d80f505ee07d41838557011200a41f8819b1d7613f42f1805b018a026406381330582024200ec00f03e607d4023855701120ce4059801f03d607dc2dd825b003e3c0c222806a801f007c04483b501120fe40238f6103e6019c00f802909c6042c08c804d034a070c0e38ea307e2003c00e820d0d3204b43be818d0a6a318a026c0471ec202241fc84e30216007c0fb810303e60eb40148ea506821a4c35c83f11e063aec30985e304d5011e023812f07f1011e023801f01120ed2023c089005201341fc86df0d420fbc1f6836b018607cc0fb81f50672030434e80b30746011c08a404d825e0bdc07a83390aa20cec02687d48123132405b40498232007c044802905e205b415f836d09920122044c0290172001c0448337012202d4512802b078102260f9814f1e7a02e40fa80b503863a0400f8171028610640a785f9024a05e41ac81b3059a02240a0815e81af17e40b4838d0c0e052c6b7821914e502e60f980b902e2074a05cc1f3017102ee146809f8002046203cc47102f100ae15b8329030900a60158445005201e405a81f503e6079c2a4820902f20fe423b809e808711c436f40298a9201e405a81e7005607d402181eb07be00a4095855703e60ce422280b383ce08240d38178805300540f3854f0f5e16ec29f8fc90ea61afc36a8785060201cc22482870a4200a408c8561057e3e2203cc0b300f2010c0158fad029e01bc0bf81f303ce0ca408c8181000e15240c285db07ae19a2059c07903ea07cc01581e70a9205640bc8445041101e621e802a808707d40f9802b03ce15242fc83b50832025c05980b50086050c0928179087a01e2015c1f30056025c059804303a602e605a832901c100ae0f3854903ee16ec07781eb056e00941da833b03ea1ebc05d81190046035c01581db0b0216b405c83df02563f243d18248817715240fb81f503ce00940f585bb0c26124c1da825306520cac0eb829305c20b0c05d82f10e5a303c37e819083af152407781f703ce16ec0fa87af1ec204ac01281eb04921e1435f8fc907be3d7c22181d681df07dc0fa81e70a9216ec012807303d609cc15b8e0f041203bc1c8805c83d707cc2e041e7803e077e3c3811681df383c2a482f5004a153c077821083af07d41d182710dbd06160708089030a070c0b8814f03ae200403741d7811206140f6811902e2022407080f703d6060436f868b023211c40bc82bf05e103de235811e81c302240c28119000e05c40a780e1000102260e18171029e04640e98089087a03da0a7c14f064202d20a7c0b5029e00d416582d5067e1d747d6835d16be188a01ac0b5029e1e9434783030f7e00d421e81d388520a4408c419f882e246a0bcc13f02f2067c20688f8833f04fc0bc822d01561e1c08b88fd0b2e11ac47d86a5091e235405a84b10ff2319425a88f482f3103c09fc865027e2194203846910bd04fe205886282330bec08c8469027e05ba0aec03d02b900ee0db803a8233103c17d813f08d2227a089c319062e1fea064c0c90dd503ae0b7840f110901662e0826f00e500f60fd803d073e11a400f83f91dce03ac129805881d7007c0d6811905f5016601e839f03ea044c1cc899107420dec1ef80eb0eaa00cc37c86bf07ca016472640eb879e0f347dd80eb18bd04664c8843f087a0aaa03dce81144a07b201ec1d300d200f40fd800a807b01ec01e808107323eb408c83f908ea1fac1b3827f03a6067c1cf82bf0e7e07b4512816902f1074e03d819f073202d47d684330232093c26183f8837b08dc3d5881e835721dc2c8887a8353235c2c888d4834308b40aac15510f905ee5c385b11711059605e81bb037904a64ad857311a102be15581a91a710276222865680c705945ae405f84be300a026c05f00c60134253400d96b600341148b8a80bb124c2e080250f5e04ac30987c48093177c6de400b801607fc045400b8096022c005817b00921e7c7258c370c7e15241f4404982f60042005c08b009605ec202804b1b5e002c116855d082a11ac448400b8116012c6d7817b1a060dbc04e804900ba36a400586f90d7e1c8c1ef80ae8017077c54f8c37001601f204ec04b1b5e022c0bd846d03ea351c681836f17ba30dc04e81df0df21afc46f80af110a0f7c0dd83e5025211744a140af845a02bc4a0417b83ea36bc0bd8db10b620dec681836f1a8e074c1ea878b186e1c0401e827f0bb62a7c21b82b11ea601f20bdc1ab022e0dfc0d080b50c85049e13d807c8117022c0258ba48117049c5d6817b0116045a09cc253065d049e1a981388193095c064411f88de1b7a066c46f0dbe03342f280dd0fb103362f286b1023e049c0d580cd0ced0656356819483ab10840c441358b2e04d20e6c0dd0769033606e80cc836703f475441af834238b2006c00d17c5026e141809a8117037404541ab88ea007a062c0c50001052619882ec825b094c1224077861e01da04cc7dd0131041e0eb88aa80070c7c19d83390005036618984170ecd03462d081e6813f0fdc0ea409b8cda166c2988b6b056a0d5a03fc6b3022d00b635585b4803f1b7c06883990292007c298860901b1007e0688399005a026c08384fd022e034406e846f003e198c1bf845f0292) (q (ReplayFast.packedGroup 6 0x42c0a7809d082e25d204ec097001a105c053831b182a23a44ae8c35052a186204bc4dd0341020620b84af037e25d45ce85d311d20204209816e8103119c040896d032a0aec4ae8089805e0b32042c02f03a501ce43e81bf037624a423688d8800f0e74003401b8c1a0b4c57d400783fa0054221852f03fe074c05d805d0262068c28f82d303e2001c08c833906760c7c195842d010a006c09e8250800f07c400a844303a6017429785470176001c04480730809022617781d080430324010402f805e01d600b806388d21d5a017c02f0dbd011e10a8047071e018a024c37b05ba056a023c2150b0d005e2388017029e003c00281e7007a11bc0248075056e025c222843d085e0bac3cb809d02c6011c04f8119021605842518179011208ac13c409780ea012400784dd08de005c0a7800503ce106c04b843f08621e5c04e809f01a2079c20d80e3013a05e425d824b09be1dcc37480a102c2051c0b580a702520af445440a1821609b408c409f863612bc0568c4a813b05e404e82bd057e0464085809e812f01d40248096813f242c20b886c813b067c43c4097856e074a044c03701d204940bc40758096012400b814f00ea10f42178643039a053c0f3808880eb012400784dd002e079c20d8075087e025c0cb8780812f005c03a843f0862079c0a782970113028406f4075809201d41478261023101d600b846f0092117c03a407785aa046203ac14f00ee0be40a7854908460cfc19e82cb00ea2f14109823b019e1d3a03bc1e7039a1742024c017029e0cdc18f8119009201dc177808900e7079c012807304e61702044c01700ee0bbc191800f029e00140f3843f08621e5c48a80fa80ef012400b831f02320c8c19b800f000a01dc21f84310f2e245405b4077802e0c7c0248337013d012619b803d015d005e007840b08de005c0bc800f009206e422f808900ee275446689a3021202f418781450406025a03bc077081a22ba04bc1490d0a03b2044c97512c601de35681528093001443b840d001f11a4007403f86460332007c00f0057225c2078970801f117c01f802b08e205dc187800f000a079c1018179009202f446380b5015a164c6158c4f0f8e03d416488c28093080c18780490d0a16940a4810913a101261018145061e003411a80ed0e3204144cb873105960ab411c84d0807f003c4d0840f1159003e00781e70d52048c20d402b800a00aa007c00f000a11a4015c875081e245a007c469001d008e0db81b5027d003e3258e73001d005e08e8078801f005c4638971017a029c23789e10636079c00789a1029e313c19b831f1886046415f8078802f164400b840f112e0c6c00281e70fca04d425880b5189e22b4632831f087a29b408c401788de103c4644005805600140f383b5038602240c34005801a0c8400b802300be1834766820f02220b4c3cf800480470ca419080170676099408c8337001a00f413380010382138c1fc4017807e0ca408c8321066e0cec183802b0386079c006821b039e008c012829b04e60f7c03980fd06963bcc361829309fe005c1bd803d05ca08041cb812a802f003402f80170c1a151c100403f802a0c8419b83290056079c0068005007a00fc0cc8048808b00f436f402b9f5a053c79e8171000e02740f3802b0866025c061833705aa0b7c0fe82cb05ba01dc0b48143023201142908179079603941b880db0ce5030e0b8800d04ce1d6c070402b829e3cf40b8800703ce0034061843700f6061401586df052200f413340c383ce17cc19b82d50316050c13a8118813b1a2c1968151013903060f38c9518da08a45f4409d813a06ba05cc4430175017e02e805e81670c7c08c40af801a099a04cc00d040100760f3825f003a08ac69040918516385c08c408f83ce062462382291b95022621f877080ef0cdc19e806b00ee01fe0c381cc80ef079c79e800701ad01ae0a782d880bf017c0358409119901ae203805e80cf082c08c4065913624243e8896e80bf1b7c23588b7081e05ba02ec46b0dbd016e13780e88093046400b878900520d7c0c0402380461702014c0af1a12049c6e1400f840608bc03b8710801b003c3c38117001a173c0f9802900ce01fc05d4029812201fc006808903d607dc2dd86130b9e124c0fa87af03e608240398e0f04e6019402e82c508aa1812006c00f0f0e045c0fa800f03e63a0400680290112009422282090092094c1418469005202240fa87af03ee16ec0078787004e04ac2f0816700c2303a024c08903e600340148025088a01cc0f5811900b209640248bfc805307cc00787870112019c23586bb03923a040fb81f5060e0bdc02f808f0232016c2a184450bc6069c0c082c702f20bc415f84690882295461c8060801b0224014809900d600a4222800f1d02017c08c81f503ee019c048802701321e1c044800d016608a40308d37070e34a2059cd39040a09f204cc1df001d0246234800e80ff00bc007406b888a0092014c06b005201260248067801e019c74040498b8e003c3c3846b08ba11b40fa80490a62114403f8b6b0af60434305404981120122035c029001e1e1c04481d3022e0094033c2ef0fa500a6026800f0f0e045c044802918c5017e18f87d2809b110405d4049841205e2023c38302f1007602f8c46801f007c023800f003a07cc17b80f51ec21f4c190831f0646) (ReplayFast.packedGroup 6 0x27741c6801909a50076008800901760004129801b0026005414f8cd48033115400c8e048027004400180090176099c006801b0026363c660821f1b61006e0088003001202ec00a8267001a004c11685b10eae01ec242401380220024026401185aa000608c80130002004c0018559040200a408c85590042003411681e5001e0024001802f0072007400f8fd50dfe1b4c008871b0eca00c401982bf02420a843a0801b0a7a0da4229840f111100ce00e80090bda35d2018c01f003a00340048079012a009c00d40298232002401781f8800300bc0048001002a00c2010c00900060dec0138020803f00740048003011609bc5b0401d84ae098c03e401b801232441378d76802704640fe801b066e0cf400e811900121104009802f0b19004e08c8029005e037408c8009007e1f8c009814f1e7a00ca009c11905ba037403f8013001209d400f4033828609d413187f0805300241c68445007d0076017801c803f0974060401d8012000c01b827504ba2d8200dc11900120cdc01782608013012c00440118b4a06f2004c0110012006c00e801f005e037408c82cb1e7e0b740a7806b002609d40148225044e2fd2014c02f0ff617b421e8762802700bc08c80e90052004c21e8e1880531fec0738028803f00bc08c82150e6600bc06e8119042a0f342fd401d803600bc00881fd0232002400181d880370b54008c01b002200240018483043a070c345868f003a021413382850e0e178c1538f0101e100760e9803d03a60054019401b8022040400481d3007a002416b4013803a023a008c02f0012074c00a803d006603cc3fd822d04a6010437e873b0036003c11c801f02fa0044009864b0bca0c740588145082e24e40b28954803f08b408e807900921b92008c009006603cc129817d0026004401a801f045a074c2f386350162032c07c403d800602ba019c00302320114045807d04ea36840a5838d0fad006e121800903a6005400d402980f2237a00dc45900060b340e98267001a094c0be80130bd60042009c003006e052c14f86a2802303641164009805e0cdc00480150006026400980110bd9004e0048013029e3eb4037401380120054008809b0506046400d8029002e004c11640298012026c00a801102de0a0c08c801300370bf45eb4011801200541418119000618c4137808680130cdc004801b002217b400280b4803700440048003003604641c582fe80230044004811900370ca405a4009866e0022008c2ab024e1802004c07500120aac0f3807d005209ec3b082888013004401980090b120044019801b001203aa00dc05f00360842019c01f0f0e046a004c00900060e2c046400980122fbc1ea8cc0801300cc2d4819d08120022019c003011900460f38003013200440a680110006026401986ff0da60c3401e8df5178236bc65f873d024a029402787791bca352422a8dec807b00440b78013800616c46d88cc118b6004c5e1401180220e242424011800602640088df51be631645e08daf197e0f740928def0ef210ac6f6401180060e3c0464003807a024c01781fb0096000c0f381190022011403e82750b910046008800303ce017408c879f00b601c402c806480e30cec0ee8213041e03d40ab85e280cb000c02e805b087a07fc0fa879f0f12079c08c819d05d209bc15c82b302ba10bc3c3874d0bc63d241b1806f0f2e0ecc1ed405b8006079c08c8069055600a403e800b04f61d82022c26900b500c61a885108007000c07f803d008a07ec0018ef50f121e7c0e48e81017e09c406a400383f600f402586df08da07fc36f8787022e148412980710062078437f874708d63a040188787022e148422e83290f0e045c0f6817300060154167813706aa316a01fc03f04ea19ba01fc1c501d100ae00b86de801f003c234802a801f00ac007803f03ce04640a781ed03e212d4261843d00e601942e9848880cb00ac235892b00ca25d2039c02b00871e1c028403f863e03ca015c02b007e03dc040403f801e00ac02180a1007e105c44e40438056025c04f8972801f01cc0078043027e23a420b88e6808701cc0214025804a16ec309805e80e7003c2368178801f02ac03980a9125a22744bb800f082a25a2055c0a90f0e24a4054878712e2225c06180a9001d028630680a1045902a604f84dd023d01ce05680a900e6225c20780aa818710544b340ad80e60554055c971045a02a6040860d0143005c02f4073814211ac039889912ea06ec352822d0156165c3e08005120d01ce235807312561374007805e80e71a9c05086bb023a11a422e8073015a10540548904815b21a443e8023015a06c2039c00510fa01cc49289270aba078c03689211c621adc15f81188143031c4af80c3018a02840078922818f258c20a8894818b030c4b28787012e2582061c89512c611ac20b8960813f027c20b809712e9028604f80810141029e07382bf016d025e04f8081012e028620b8976813b0ca408c4097813a046404b832b0db61ad426e801f0bd6106c33a80b50bde0ed204ec09f09ba028415f80a7013a068407380b7066e00bc1c140b7805e01f2053c4dd000a0682050c0a109ba010a050c09f082e23a2040c081013f102c44c40818102105c002822c8103020404ec417120d02060408417082611c40b740818102046404e84170be2258a04ec2d5063e))) (q (ReplayFast.packedGroup 5 0x17c0f3800d0576229c15980891d66014c02b81ff016a1a4400a803d042e0092005c00300be001c00080050dbe1e1c740830708da04fc15f80a710f606ac43885d30aba064a004c00503ce02d42e040078006005c015846d00561e1c001800500023a0409c814f00be079c207816f02f20afc036823d0015000e008875708d2000c11684071109000e3ab8469001e1d5c2368043045a000c11685a5066a00040178757000e02dc07387fb00d6002420a893d08ba18cc0c1894280131d5c235822d082a2522003c22d0eae11ac00084150685000603b802b08da00ac3c38001002e0144000800f00563a0404e8067001201a400b846b0f0e02641698ecd0026001c0b7817900da04d4457400788d6005c04c82d31d9a001c2ac805f03ce3a0418385a50b2200c401680830f221c4c01480a30fd2041a009c1e70026080c00f8061035601b40d4401390de234c036890c8013000400b81e7001a00ac74080090882099c21e81750359002600081e7001207fc2cb801c8013000400b81e7001a00ac7408067040205d43cf820f004a0082000c02b08da00ac740809d000211a40038787023602d40044001805611a40f3822d0072006410081e50056003c740809d0ff6019c00d8035004e008c0098000804700dc4424013804608b42d280bd0f561c7c00988df127a04840c7401b803200ac00780431d0202743fd806708d6006c0198000803708b44488885027e157400d4033845a1a9c2d28335017a004c46f8949127a048400d860f00750006000822c8033079c015804300563a040ba809d0ff608b4004858f096210ec00c402b80561d5a010c3ad0b8202cc107401b80660084092801a802303740fe8010802b373c00a4001800205ea01ec25303b900e600080d2806f0004123403585020462019c0011a0d00c60008d0880530004118402180022e1a00fc00119dd00760008b888037000463a4019800234c200ac001031100460fd8001002a00442208490802301dc00a8337005e004200ac075002a07a416f807700ea005419b80510032006c2618404803701dc1298075002a0cdc028801904ee0b2c0e5401580ea005436f40198002018418b8d14802b0cdc03a80770f0e01440b781130002163c68a40118002011c0ea400980022642001c41511bd000600080110012000c133800d00c5002600880030002099c0048027000200440018267002a003400c805501d5000600080110012024424080ba8003079c00c80030002023200cc4410022002405c400183ce00040b8850108860002009c4150459000600082530022000c00480bb04ce005400d8013003a16241a9800306f6) (q (ReplayFast.packedGroup 1 0x29c09f40098006017c005860d000e00040028877014e04fc006865b119e23bc3d08111001100360e38001005e000c087800b000e001443b831502de) (ReplayFast.packedGroup 0 0x22000c00b80070006000402f800b0012231c002846d10ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22158 : (runProg 6 (evenMask 217) (s22158,get4 s22158 0) p22158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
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
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h82 h84 h86 h88 h96 h102 h104 h106 h108
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s22158 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4134,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z5992,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u40 Z2036 40),(R Z6906 u82 82),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u127 Z3056 127),Z7796,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4786 u72 72) u86 86),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1320,(R Z6199 u82 82),Z1320,Z1320⟩,⟨Z2302,Z7069,Z2302,Z2302⟩,(R u63 Z3235 63)⟩,⟨⟨(R u106 Z504 106),(R Z5084 u86 86),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1496 u95 95),Z6567,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2528 113),(R Z7227 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3496⟩,⟨⟨Z715,Z5550,Z715,Z715⟩,⟨Z1822,(R Z6755 u82 82),Z1822,Z1822⟩,⟨(R u113 Z2738 113),Z7578,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4310 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1085,(R Z6035 u82 82),Z1085,Z1085⟩,⟨(R Z2108 u42 42),Z6936,(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3108⟩,⟨⟨(R u65 Z239 65),(R Z4818 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1366,Z6248,Z1366,Z1366⟩,⟨Z2351,Z7112,Z2351,Z2351⟩,(R u127 Z3260 127)⟩,⟨⟨Z573,(R (R Z5314 u86 86) u87 87),Z573,Z573⟩,⟨(R u96 Z1529 96),Z6620,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u49 Z2547 49),(R Z7255 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3553⟩,⟨⟨(R u79 Z742 79),(R Z5702 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u108 Z1864 108),Z6817,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7633,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4502 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1260,Z6088,Z1260,Z1260⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6979,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u79 Z341 79),(R Z4890 u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1415 u20 20) u32 32),Z6344,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u106 Z2386 106),Z7135,(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3320⟩,⟨⟨Z612,(R Z5374 u86 86),Z612,Z612⟩,⟨(R u96 (R Z1655 u95 95) 96),Z6700,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u49 Z2598 49),Z7305,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3632⟩,⟨⟨(R u79 Z785 79),Z5828,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u38 Z1930 38),Z6845,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2940 113),Z7685,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4743 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1295,Z6136,Z1295,Z1295⟩,⟨(R u108 (R u106 Z2271 106) 108),Z7012,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3211⟩,⟨⟨(R u65 Z452 65),(R Z4948 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1439 96),Z6500,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u108 Z2492 108),(R Z7190 u82 82),(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3432⟩,⟨⟨Z682,(R Z5450 u87 87),Z682,Z682⟩,⟨Z1786,Z6735,Z1786,Z1786⟩,⟨(R Z2671 u20 20),Z7440,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3706⟩,⟨⟨(R Z888 u20 20),(R Z5869 u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u40 Z1978 40),Z6882,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u106 Z2997 106),Z7731,(R u106 Z2997 106),(R u106 Z2997 106)⟩,(R Z4010 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4178 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1046,Z6007,Z1046,Z1046⟩,⟨(R u40 (R u38 Z2043 38) 40),(R Z6911 u82 82),(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨(R u127 Z3063 127),Z7849,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4793 u72 72) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1335 u82 82),(R Z6211 u82 82),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2326,Z7081,Z2326,Z2326⟩,(R u63 Z3242 63)⟩,⟨⟨(R u15 Z519 15),(R Z5100 u87 87),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1505,Z6587,Z1505,Z1505⟩,⟨(R u113 Z2533 113),(R Z7236 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3517⟩,⟨⟨Z719,Z5573,Z719,Z719⟩,⟨(R u40 Z1830 40),(R Z6762 u82 82),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2745 113),Z7587,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4370,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,Z6052,Z1095,Z1095⟩,⟨Z2135,Z6943,Z2135,Z2135⟩,(R u108 Z3114 108)⟩,⟨⟨(R u38 Z262 38),(R Z4837 u72 72),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1382,Z6260,Z1382,Z1382⟩,⟨Z2358,Z7117,Z2358,Z2358⟩,(R u63 Z3267 63)⟩,⟨⟨(R Z590 u44 44),(R (R Z5323 u86 86) u87 87),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u96 Z1538 96),Z6628,(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u49 Z2551 49),(R Z7264 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3579⟩,⟨⟨(R u79 Z747 79),(R Z5765 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1911,Z6825,Z1911,Z1911⟩,⟨(R u127 Z2846 127),Z7643,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3860⟩⟩,⟨⟨⟨Z88,(R Z4578 u120 120),Z88,Z88⟩,⟨Z1282,Z6096,Z1282,Z1282⟩,⟨(R u106 Z2182 106),Z6984,(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3175⟩,⟨⟨Z406,(R Z4899 u72 72),Z406,Z406⟩,⟨(R u84 Z1422 84),Z6416,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2398 u102 102),Z7144,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3327⟩,⟨⟨(R u15 Z634 15),(R Z5380 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6711,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2622 113),Z7359,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3641⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z5835 u120 120),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u38 Z1934 38),Z6852,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2953 113),Z7694,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3883⟩⟩,⟨⟨⟨Z141,(R (R Z4753 u72 72) u87 87),Z141,Z141⟩,⟨Z1299,Z6159,Z1299,Z1299⟩,⟨(R u108 (R u106 Z2279 106) 108),Z7036,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,Z3218⟩,⟨⟨Z480,(R (R Z4963 u87 87) u120 120),Z480,Z480⟩,⟨Z1468,Z6535,Z1468,Z1468⟩,⟨(R u49 Z2510 49),(R Z7196 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3452⟩,⟨⟨Z691,(R Z5472 u87 87),Z691,Z691⟩,⟨Z1796,Z6739,Z1796,Z1796⟩,⟨(R u84 Z2688 84),Z7451,(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3733⟩,⟨⟨Z936,Z5890,Z936,Z936⟩,⟨Z2016,Z6888,Z2016,Z2016⟩,⟨(R u106 Z3008 106),Z7744,(R u106 Z3008 106),(R u106 Z3008 106)⟩,(R (R Z4038 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4262 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1071 u86 86) u87 87),Z6019,(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨(R u40 Z2047 40),(R Z6916 u82 82),(R u40 Z2047 40),(R u40 Z2047 40)⟩,Z3082⟩,⟨⟨(R u65 Z221 65),(R (R Z4797 u72 72) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1340 u82 82),(R Z6223 u82 82),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2339,Z7098,Z2339,Z2339⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z544 79),Z5183,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1509,Z6596,Z1509,Z1509⟩,⟨(R u113 Z2538 113),(R Z7244 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3527⟩,⟨⟨Z723,(R Z5584 u120 120),Z723,Z723⟩,⟨(R u108 Z1846 108),Z6789,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2768,Z7596,Z2768,Z2768⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4410 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1102 u24 24),Z6064,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6960,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,(R u63 Z3127 63)⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4860 u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1390 u95 95),Z6288,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u38 Z2368 38),Z7122,(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u108 Z600 108),(R Z5336 u86 86),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6667,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2572 113),(R Z7288 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3591⟩,⟨⟨(R u79 Z753 79),Z5779,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1920 u102 102),Z6829,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u40 Z2871 40),Z7650,(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4710 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1287,(R Z6104 u82 82),Z1287,Z1287⟩,⟨Z2204,Z6991,Z2204,Z2204⟩,Z3194⟩,⟨⟨(R u1 Z426 1),(R Z4903 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u84 Z1428 84),Z6456,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7168,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3352⟩,⟨⟨(R u79 Z648 79),(R Z5408 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6716,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2633 113),Z7412,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3649⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5857 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 (R u38 Z1938 38) 40),Z6859,(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨Z2972,Z7708,Z2972,Z2972⟩,(R Z3895 u72 72)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4758 u72 72),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1303,Z6168,Z1303,Z1303⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z7042 u82 82),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3223⟩,⟨⟨(R Z484 u42 42),(R Z5033 u120 120),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1479,Z6547,Z1479,Z1479⟩,⟨(R u49 Z2515 49),(R Z7201 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3463⟩,⟨⟨Z702,(R (R Z5503 u87 87) u120 120),Z702,Z702⟩,⟨Z1812,Z6746,Z1812,Z1812⟩,⟨(R u49 Z2706 49),Z7488,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3756⟩,⟨⟨(R Z969 u87 87),Z5957,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z2027 u104 104),Z6893,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3018,Z7764,Z3018,Z3018⟩,(R Z4060 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4298 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1081,Z6027,Z1081,Z1081⟩,⟨Z2083,Z6930,Z2083,Z2083⟩,(R Z3096 u44 44)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1349,(R Z6231 u82 82),Z1349,Z1349⟩,⟨Z2345,Z7107,Z2345,Z2345⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z557 79),Z5189,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1519,Z6608,Z1519,Z1519⟩,⟨(R u49 Z2543 49),(R Z7248 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3538⟩,⟨⟨(R u15 Z734 15),Z5643,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u108 Z1853 108),Z6808,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7621,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4458 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1235,Z6072,Z1235,Z1235⟩,⟨(R u106 Z2171 106),Z6973,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u127 Z3151 127)⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R Z4867 u72 72),(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨Z1397,Z6316,Z1397,Z1397⟩,⟨Z2378,Z7127,Z2378,Z2378⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R u108 Z606 108),(R Z5348 u86 86),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u96 (R u88 Z1646 88) 96),Z6692,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨Z2594,(R Z7292 u82 82),Z2594,Z2594⟩,Z3596⟩,⟨⟨(R u15 Z762 15),(R Z5786 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u40 (R u38 Z1926 38) 40),Z6836,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u49 Z2920 49),Z7665,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4730,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1291,Z6128,Z1291,Z1291⟩,⟨(R u108 Z2224 108),Z6998,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3199⟩,⟨⟨(R u65 Z446 65),(R (R Z4937 u86 86) u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 Z1433 96),Z6483,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7172,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3413⟩,⟨⟨(R u79 Z660 79),(R (R Z5415 u86 86) u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u106 Z1758 106),Z6729,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2647,Z7430,Z2647,Z2647⟩,Z3697⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5864,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1942 38),Z6872,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z2989 u42 42),Z7721,(R Z2989 u42 42),(R Z2989 u42 42)⟩,(R (R Z3986 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z4766 u72 72),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1307,(R Z6188 u82 82),Z1307,Z1307⟩,⟨(R u108 Z2287 108),(R Z7052 u82 82),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3227⟩,⟨⟨(R u106 Z495 106),(R Z5051 u120 120),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1490,Z6559,Z1490,Z1490⟩,⟨(R u49 Z2524 49),(R Z7223 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3488⟩,⟨⟨Z709,Z5543,Z709,Z709⟩,⟨Z1817,(R Z6751 u82 82),Z1817,Z1817⟩,⟨(R u113 Z2727 113),Z7574,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3763⟩,⟨⟨(R u84 Z1004 84),(R Z5964 u82 82),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u40 (R u38 Z2032 38) 40),(R Z6901 u82 82),(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R u63 Z3031 63),Z7784,(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R Z4110 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4138,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1025,Z5995,Z1025,Z1025⟩,⟨(R u40 Z2040 40),(R Z6907 u82 82),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3057 127),Z7813,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4787 u72 72) u86 86),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1321,(R Z6200 u82 82),Z1321,Z1321⟩,⟨Z2313,Z7070,Z2313,Z2313⟩,(R u63 Z3237 63)⟩,⟨⟨Z506,(R (R Z5085 u86 86) u120 120),Z506,Z506⟩,⟨(R Z1497 u95 95),Z6568,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2529 113),(R Z7228 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3498⟩,⟨⟨Z716,Z5560,Z716,Z716⟩,⟨(R u40 Z1824 40),(R Z6756 u82 82),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2739 113),Z7580,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4330 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1086,(R Z6036 u82 82),Z1086,Z1086⟩,⟨(R u106 Z2110 106),Z6937,(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u108 Z3109 108)⟩,⟨⟨Z247,(R Z4822 u72 72),Z247,Z247⟩,⟨Z1369,Z6252,Z1369,Z1369⟩,⟨Z2352,Z7114,Z2352,Z2352⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨Z576,(R (R Z5315 u86 86) u87 87),Z576,Z576⟩,⟨(R u96 Z1530 96),Z6623,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u49 Z2548 49),(R Z7256 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3557⟩,⟨⟨(R u79 Z743 79),(R Z5705 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1867 u104 104),Z6818,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z7639,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4506,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1262,Z6091,Z1262,Z1262⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6980,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u79 Z344 79),(R Z4894 u72 72),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1416 u20 20) u32 32),Z6407,(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨(R u106 Z2387 106),Z7136,(R u106 Z2387 106),(R u106 Z2387 106)⟩,Z3324⟩,⟨⟨Z618,(R Z5376 u86 86),Z618,Z618⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6703,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2607 49),Z7320,(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3633⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z5832 u120 120),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u38 Z1931 38),Z6846,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2943 113),Z7687,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4747 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1296,Z6140,Z1296,Z1296⟩,⟨(R u108 (R u106 Z2272 106) 108),Z7014,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3212⟩,⟨⟨Z459,(R (R Z4949 u86 86) u120 120),Z459,Z459⟩,⟨Z1447,Z6520,Z1447,Z1447⟩,⟨(R u108 Z2493 108),(R Z7191 u82 82),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3434⟩,⟨⟨Z688,(R (R Z5451 u87 87) u120 120),Z688,Z688⟩,⟨Z1787,Z6736,Z1787,Z1787⟩,⟨(R Z2673 u20 20),Z7441,(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3716⟩,⟨⟨Z889,(R Z5870 u120 120),Z889,Z889⟩,⟨Z1989,Z6883,Z1989,Z1989⟩,⟨Z3002,Z7732,Z3002,Z3002⟩,(R Z4017 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4182,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1048,Z6013,Z1048,Z1048⟩,⟨(R u40 (R u38 Z2044 38) 40),(R Z6913 u82 82),(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨Z3068,Z7851,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4794 u72 72) u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1336 u82 82),(R Z6212 u82 82),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2329,Z7095,Z2329,Z2329⟩,(R u63 Z3244 63)⟩,⟨⟨(R u15 Z530 15),(R Z5124 u120 120),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1506,Z6588,Z1506,Z1506⟩,⟨(R u113 Z2534 113),(R Z7237 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3521⟩,⟨⟨Z720,Z5577,Z720,Z720⟩,⟨(R u40 Z1831 40),(R Z6763 u82 82),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2753,Z7588,Z2753,Z2753⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4374,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1096,Z6059,Z1096,Z1096⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6944,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,(R u108 Z3117 108)⟩,⟨⟨(R u38 Z263 38),(R Z4839 u72 72),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1387,Z6264,Z1387,Z1387⟩,⟨(R u38 Z2362 38),Z7118,(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R u63 Z3269 63)⟩,⟨⟨Z593,(R (R Z5325 u86 86) u87 87),Z593,Z593⟩,⟨(R u96 Z1539 96),Z6659,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u113 Z2568 113),(R Z7268 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3582⟩,⟨⟨(R u79 Z748 79),Z5774,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1912,Z6826,Z1912,Z1912⟩,⟨(R u127 Z2849 127),Z7644,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4698 u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1283,Z6099,Z1283,Z1283⟩,⟨(R u106 Z2187 106),Z6988,(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3177⟩,⟨⟨(R u1 Z414 1),(R Z4900 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 (R u84 Z1425 84) 96),Z6436,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2401,Z7150,Z2401,Z2401⟩,Z3328⟩,⟨⟨(R u79 Z645 79),(R Z5381 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6712,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2623 113),Z7360,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3642⟩,⟨⟨Z811,Z5853,Z811,Z811⟩,⟨(R u40 (R u38 Z1935 38) 40),Z6853,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R u113 Z2956 113),Z7695,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3884⟩⟩,⟨⟨⟨Z156,(R Z4754 u72 72),Z156,Z156⟩,⟨Z1300,Z6163,Z1300,Z1300⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z7038 u82 82),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,Z3220⟩,⟨⟨(R Z481 u42 42),Z4971,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1470,Z6536,Z1470,Z1470⟩,⟨(R u49 Z2511 49),(R Z7198 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3458⟩,⟨⟨Z693,(R Z5495 u87 87),Z693,Z693⟩,⟨Z1797,Z6740,Z1797,Z1797⟩,⟨(R u84 Z2693 84),Z7459,(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3739⟩,⟨⟨(R Z940 u20 20),Z5918,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2019,Z6889,Z2019,Z2019⟩,⟨(R u106 Z3010 106),Z7746,(R u106 Z3010 106),(R u106 Z3010 106)⟩,(R Z4042 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4266 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1072 u86 86) u87 87),Z6023,(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨(R u40 Z2048 40),Z6917,(R u40 Z2048 40),(R u40 Z2048 40)⟩,Z3086⟩,⟨⟨(R u65 Z225 65),(R (R Z4798 u72 72) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1341,(R Z6225 u82 82),Z1341,Z1341⟩,⟨Z2342,Z7104,Z2342,Z2342⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z545 79),(R Z5184 u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1510,Z6599,Z1510,Z1510⟩,⟨(R u113 Z2540 113),(R Z7245 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3528⟩,⟨⟨(R u15 Z730 15),(R Z5585 u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1847,Z6791,Z1847,Z1847⟩,⟨(R u38 Z2769 38),Z7602,(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4418,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1141,Z6067,Z1141,Z1141⟩,⟨(R u106 Z2167 106),Z6970,(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u63 Z3128 63)⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R Z4864 u72 72),(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R Z1392 u95 95),Z6292,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2371 u42 42),Z7124,(R Z2371 u42 42),(R Z2371 u42 42)⟩,(R u127 Z3293 127)⟩,⟨⟨Z602,(R (R Z5337 u86 86) u120 120),Z602,Z602⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6668,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2573 113),(R Z7289 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3593⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5780 u120 120),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1922 u102 102),Z6831,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u40 Z2876 40),Z7651,(R u40 Z2876 40),(R u40 Z2876 40)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4718,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1288,Z6108,Z1288,Z1288⟩,⟨(R Z2214 u44 44),Z6992,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3195⟩,⟨⟨(R u65 Z434 65),Z4909,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1429 84),Z6460,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7169,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3357⟩,⟨⟨(R u79 Z657 79),(R (R Z5412 u86 86) u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1712,Z6720,Z1712,Z1712⟩,⟨(R u113 Z2634 113),Z7422,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3651⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5859,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 (R u38 Z1939 38) 40),Z6861,(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨Z2978,Z7709,Z2978,Z2978⟩,(R Z3911 u86 86)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4763 u72 72),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1304,(R Z6172 u82 82),Z1304,Z1304⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z7043 u82 82),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3224⟩,⟨⟨(R Z485 u42 42),Z5047,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1480,Z6548,Z1480,Z1480⟩,⟨(R u49 Z2516 49),(R Z7215 u82 82),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3464⟩,⟨⟨Z703,(R Z5504 u87 87),Z703,Z703⟩,⟨Z1813,Z6747,Z1813,Z1813⟩,⟨(R u49 Z2707 49),Z7567,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3759⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),Z5959,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2028 u104 104),Z6897,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3023 63),Z7766,(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4302 u86 86) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1082,Z6028,Z1082,Z1082⟩,⟨(R Z2104 u42 42),Z6933,(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3099⟩,⟨⟨(R u65 Z233 65),(R (R Z4811 u72 72) u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1355,(R Z6232 u82 82),Z1355,Z1355⟩,⟨Z2347,Z7108,Z2347,Z2347⟩,(R u127 Z3255 127)⟩,⟨⟨Z562,(R Z5190 u120 120),Z562,Z562⟩,⟨Z1520,Z6615,Z1520,Z1520⟩,⟨(R u49 Z2544 49),(R Z7249 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3539⟩,⟨⟨(R u15 Z737 15),Z5646,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1854,Z6809,Z1854,Z1854⟩,⟨(R (R Z2801 u86 86) u120 120),Z7629,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4462,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1236,Z6079,Z1236,Z1236⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6974,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u15 Z302 15),(R Z4879 u72 72),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1398,Z6320,Z1398,Z1398⟩,⟨(R u106 Z2380 106),Z7129,(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R u108 Z607 108),(R Z5350 u86 86),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u96 (R u88 Z1647 88) 96),Z6695,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u49 Z2595 49),Z7294,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3602⟩,⟨⟨(R u15 Z763 15),(R Z5787 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 (R u38 Z1927 38) 40),Z6837,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u49 Z2921 49),Z7676,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4733 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1292,Z6131,Z1292,Z1292⟩,⟨Z2241,Z6999,Z2241,Z2241⟩,Z3200⟩,⟨⟨(R u65 Z447 65),(R Z4938 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1434 84),Z6492,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7173 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3417⟩,⟨⟨Z669,(R Z5417 u86 86),Z669,Z669⟩,⟨(R Z1761 u102 102),Z6730,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2655,Z7432,Z2655,Z2655⟩,Z3699⟩,⟨⟨(R Z885 u20 20),Z5865,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u38 Z1943 38),Z6879,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2990 u42 42),Z7728,(R Z2990 u42 42),(R Z2990 u42 42)⟩,(R Z3994 u72 72)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4767 u72 72),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1308,(R Z6192 u82 82),Z1308,Z1308⟩,⟨(R u108 Z2293 108),Z7056,(R u108 Z2293 108),(R u108 Z2293 108)⟩,Z3228⟩,⟨⟨Z496,(R Z5054 u120 120),Z496,Z496⟩,⟨Z1491,Z6560,Z1491,Z1491⟩,⟨(R u113 Z2525 113),(R Z7224 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3489⟩,⟨⟨Z711,Z5546,Z711,Z711⟩,⟨Z1818,(R Z6752 u82 82),Z1818,Z1818⟩,⟨(R u113 Z2731 113),Z7575,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3764⟩,⟨⟨(R u88 (R u84 Z1013 84) 88),Z5968,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u40 (R u38 Z2033 38) 40),(R Z6902 u82 82),(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R u63 Z3035 63),Z7785,(R u63 Z3035 63),(R u63 Z3035 63)⟩,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4142,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1027,Z5996,Z1027,Z1027⟩,⟨(R u40 (R u38 Z2041 38) 40),(R Z6908 u82 82),(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨(R u127 Z3061 127),Z7840,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z194,(R (R Z4789 u72 72) u86 86),Z194,Z194⟩,⟨Z1324,(R Z6203 u82 82),Z1324,Z1324⟩,⟨Z2314,Z7071,Z2314,Z2314⟩,(R u63 Z3238 63)⟩,⟨⟨Z512,(R Z5092 u87 87),Z512,Z512⟩,⟨(R Z1499 u95 95),Z6572,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2530 113),(R Z7234 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3505⟩,⟨⟨Z717,Z5562,Z717,Z717⟩,⟨(R u40 Z1825 40),(R Z6760 u82 82),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2743 113),Z7585,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4354 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1093,Z6040,Z1093,Z1093⟩,⟨(R u106 Z2115 106),Z6938,(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u108 Z3111 108)⟩,⟨⟨(R u38 Z256 38),(R (R Z4823 u72 72) u120 120),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1370,Z6255,Z1370,Z1370⟩,⟨(R u38 Z2356 38),Z7115,(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R u63 Z3265 63)⟩,⟨⟨Z579,(R (R Z5317 u86 86) u87 87),Z579,Z579⟩,⟨Z1532,Z6624,Z1532,Z1532⟩,⟨(R u49 Z2549 49),(R Z7262 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3572⟩,⟨⟨(R u79 Z744 79),Z5762,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1871,Z6819,Z1871,Z1871⟩,⟨(R u63 Z2815 63),Z7641,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4510,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1265,Z6092,Z1265,Z1265⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6981,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,(R u127 Z3164 127)⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4897 u72 72),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R Z1420 u20 20) u32 32),Z6411,(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨Z2390,Z7141,Z2390,Z2390⟩,Z3325⟩,⟨⟨(R u15 Z621 15),(R Z5378 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6704,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2610 49),Z7331,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3637⟩,⟨⟨(R u79 Z788 79),Z5833,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1932 38),Z6848,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2946 113),Z7689,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4748 u72 72) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1297,Z6155,Z1297,Z1297⟩,⟨(R u108 Z2274 108),Z7032,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3214⟩,⟨⟨Z462,(R Z4950 u86 86),Z462,Z462⟩,⟨Z1452,Z6523,Z1452,Z1452⟩,⟨(R Z2504 u104 104),(R Z7192 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3437⟩,⟨⟨Z689,(R Z5452 u87 87),Z689,Z689⟩,⟨Z1788,Z6737,Z1788,Z1788⟩,⟨(R u84 Z2682 84),Z7442,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3719⟩,⟨⟨Z917,(R Z5872 u120 120),Z917,Z917⟩,⟨Z1990,(R Z6884 u82 82),Z1990,Z1990⟩,⟨(R u106 Z3003 106),Z7738,(R u106 Z3003 106),(R u106 Z3003 106)⟩,(R Z4030 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4186,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1069,Z6015,Z1069,Z1069⟩,⟨(R u40 (R u38 Z2045 38) 40),(R Z6914 u82 82),(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨Z3071,Z7852,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4795 u72 72) u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1338 u82 82),(R Z6219 u82 82),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2330,Z7096,Z2330,Z2330⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z531 15),Z5128,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1507,Z6591,Z1507,Z1507⟩,⟨(R u113 Z2535 113),(R Z7238 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3524⟩,⟨⟨Z721,(R Z5581 u120 120),Z721,Z721⟩,⟨Z1834,Z6778,Z1834,Z1834⟩,⟨(R u38 Z2761 38),Z7594,(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4402,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1098 u24 24),Z6060,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6945,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3119⟩,⟨⟨(R u38 Z267 38),(R Z4845 u72 72),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1388 u95 95),Z6272,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u38 Z2363 38),Z7119,(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R u63 Z3270 63)⟩,⟨⟨Z594,(R (R Z5326 u86 86) u87 87),Z594,Z594⟩,⟨(R u96 Z1542 96),Z6660,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2569 113),(R Z7270 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3585⟩,⟨⟨(R u79 Z750 79),Z5775,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1918 u102 102),Z6827,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2855 u87 87) u120 120),Z7648,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4706,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1285,Z6100,Z1285,Z1285⟩,⟨Z2189,Z6989,Z2189,Z2189⟩,Z3183⟩,⟨⟨(R u1 Z415 1),(R (R Z4901 u72 72) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u96 Z1426 96),Z6444,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7151,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3345⟩,⟨⟨(R u79 Z646 79),(R Z5393 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6713,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2624 113),Z7397,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3644⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5854 u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 (R u38 Z1936 38) 40),Z6854,(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R u113 Z2958 113),Z7696,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3885⟩⟩,⟨⟨⟨Z159,(R Z4755 u72 72),Z159,Z159⟩,⟨Z1301,Z6164,Z1301,Z1301⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z7040 u82 82),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,Z3221⟩,⟨⟨(R Z482 u42 42),(R Z5018 u120 120),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1471,Z6539,Z1471,Z1471⟩,⟨(R u49 Z2512 49),(R Z7199 u82 82),(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3460⟩,⟨⟨Z694,(R (R Z5496 u87 87) u120 120),Z694,Z694⟩,⟨Z1798,Z6744,Z1798,Z1798⟩,⟨(R Z2694 u120 120),Z7484,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3747⟩,⟨⟨(R Z941 u20 20),Z5955,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2024 u104 104),Z6890,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u106 Z3011 106),Z7756,(R u106 Z3011 106),(R u106 Z3011 106)⟩,(R Z4046 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4290 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1074 u86 86),Z6024,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z2049 40),Z6921,(R u40 Z2049 40),(R u40 Z2049 40)⟩,Z3093⟩,⟨⟨(R u65 Z226 65),(R (R Z4801 u72 72) u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1343,(R Z6227 u82 82),Z1343,Z1343⟩,⟨Z2343,Z7105,Z2343,Z2343⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z550 79),Z5186,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1517,Z6600,Z1517,Z1517⟩,⟨Z2541,(R Z7246 u82 82),Z2541,Z2541⟩,Z3531⟩,⟨⟨(R u15 Z731 15),Z5628,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1848,Z6792,Z1848,Z1848⟩,⟨(R u38 Z2770 38),Z7604,(R u38 Z2770 38),(R u38 Z2770 38)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4422,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1153 u24 24),Z6068,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2168 106),Z6971,(R u106 Z2168 106),(R u106 Z2168 106)⟩,(R u63 Z3137 63)⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),(R (R Z4865 u72 72) u120 120),(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨(R Z1393 u95 95),Z6311,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u106 Z2375 106),Z7125,(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨Z603,(R Z5339 u86 86),Z603,Z603⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6671,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2575 113),(R Z7290 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3594⟩,⟨⟨(R u15 Z759 15),(R Z5783 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1923,Z6833,Z1923,Z1923⟩,⟨(R Z2881 u24 24),Z7657,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4722 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1289,Z6112,Z1289,Z1289⟩,⟨(R u108 Z2217 108),Z6993,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3196⟩,⟨⟨(R u65 Z437 65),(R Z4918 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 (R u84 Z1431 84) 96),Z6472,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7170,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3359⟩,⟨⟨(R u79 Z658 79),(R Z5413 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1736 u42 42),Z6721,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2635 113),Z7423,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3661⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5860 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 (R u38 Z1940 38) 40),Z6862,(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨Z2980,Z7710,Z2980,Z2980⟩,(R Z3974 u72 72)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4764 u72 72),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1305,(R Z6176 u82 82),Z1305,Z1305⟩,⟨(R u108 Z2285 108),(R Z7050 u82 82),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3225⟩,⟨⟨Z486,(R Z5048 u120 120),Z486,Z486⟩,⟨Z1481,Z6555,Z1481,Z1481⟩,⟨(R u49 Z2517 49),(R Z7216 u82 82),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3465⟩,⟨⟨Z705,(R (R Z5506 u87 87) u120 120),Z705,Z705⟩,⟨Z1814,(R Z6748 u82 82),Z1814,Z1814⟩,⟨(R u49 Z2713 49),Z7568,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3760⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),Z5960,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2029,Z6899,Z2029,Z2029⟩,⟨(R u63 Z3024 63),Z7767,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4306 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1083,Z6031,Z1083,Z1083⟩,⟨(R Z2105 u42 42),Z6934,(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u108 Z3100 108)⟩,⟨⟨(R u65 Z237 65),(R (R Z4812 u72 72) u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1361,Z6236,Z1361,Z1361⟩,⟨Z2348,Z7109,Z2348,Z2348⟩,(R u127 Z3257 127)⟩,⟨⟨Z565,(R Z5191 u120 120),Z565,Z565⟩,⟨(R Z1522 u32 32),Z6616,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u49 Z2545 49),(R Z7253 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3540⟩,⟨⟨(R u15 Z738 15),(R Z5669 u120 120),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u108 Z1858 108),Z6814,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z7631,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4466,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1241,Z6080,Z1241,Z1241⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6976,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u15 Z308 15),(R (R Z4880 u72 72) u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1404,Z6327,Z1404,Z1404⟩,⟨(R u106 Z2381 106),Z7133,(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3317⟩,⟨⟨(R u108 Z609 108),(R Z5353 u86 86),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u96 (R u88 Z1649 88) 96),Z6696,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u49 Z2596 49),Z7295,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3613⟩,⟨⟨(R u15 Z765 15),Z5824,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u40 (R u38 Z1928 38) 40),Z6838,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u49 Z2929 49),Z7683,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4735 u72 72) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1293,Z6132,Z1293,Z1293⟩,⟨(R u108 (R u106 Z2269 106) 108),Z7000,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,Z3201⟩,⟨⟨(R u65 Z449 65),(R Z4939 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 (R u84 Z1437 84) 96),Z6495,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨Z2454,(R Z7186 u82 82),Z2454,Z2454⟩,Z3418⟩,⟨⟨Z671,(R (R Z5440 u87 87) u120 120),Z671,Z671⟩,⟨Z1770,(R Z6731 u82 82),Z1770,Z1770⟩,⟨Z2664,Z7433,Z2664,Z2664⟩,Z3703⟩,⟨⟨(R Z886 u20 20),(R Z5867 u120 120),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u38 Z1944 38),Z6880,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z2991 u42 42),Z7729,(R Z2991 u42 42),(R Z2991 u42 42)⟩,(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R (R Z4784 u72 72) u86 86) u87 87),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1315,(R Z6195 u82 82),Z1315,Z1315⟩,⟨Z2295,Z7057,Z2295,Z2295⟩,Z3229⟩,⟨⟨(R u106 Z498 106),(R Z5055 u120 120),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R Z1494 u95 95),Z6563,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2526 113),(R Z7225 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3493⟩,⟨⟨Z712,(R Z5548 u120 120),Z712,Z712⟩,⟨(R u40 Z1819 40),(R Z6753 u82 82),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2732 113),Z7576,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3765⟩,⟨⟨(R u88 (R u84 Z1014 84) 88),Z5984,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u40 (R u38 Z2034 38) 40),(R Z6904 u82 82),(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R u63 Z3037 63),Z7794,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4174,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1038,Z6000,Z1038,Z1038⟩,⟨(R u40 (R u38 Z2042 38) 40),(R Z6909 u82 82),(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨(R u127 Z3062 127),Z7842,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4791 u72 72) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1333,(R Z6204 u82 82),Z1333,Z1333⟩,⟨Z2319,Z7080,Z2319,Z2319⟩,(R u63 Z3241 63)⟩,⟨⟨(R u15 Z518 15),(R (R Z5099 u87 87) u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1500,Z6580,Z1500,Z1500⟩,⟨(R u113 Z2531 113),(R Z7235 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3506⟩,⟨⟨Z718,(R Z5563 u120 120),Z718,Z718⟩,⟨Z1828,(R Z6761 u82 82),Z1828,Z1828⟩,⟨(R u113 Z2744 113),Z7586,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3794⟩⟩,⟨⟨⟨Z35,(R (R Z4358 u87 87) u120 120),Z35,Z35⟩,⟨Z1094,Z6043,Z1094,Z1094⟩,⟨(R u106 Z2116 106),Z6942,(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u108 Z3113 108)⟩,⟨⟨Z261,(R (R Z4835 u72 72) u120 120),Z261,Z261⟩,⟨Z1381,Z6256,Z1381,Z1381⟩,⟨(R u38 Z2357 38),Z7116,(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R u63 Z3266 63)⟩,⟨⟨(R Z588 u44 44),(R (R Z5321 u86 86) u87 87),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1536,Z6627,Z1536,Z1536⟩,⟨(R u49 Z2550 49),(R Z7263 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3575⟩,⟨⟨(R u79 Z746 79),Z5764,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1897,Z6820,Z1897,Z1897⟩,⟨(R u63 Z2824 63),Z7642,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4574,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1274,Z6095,Z1274,Z1274⟩,⟨(R u106 Z2180 106),Z6982,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u40 Z366 40),(R (R Z4898 u72 72) u120 120),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u96 Z1421 96),Z6412,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u106 Z2393 106),Z7143,(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3326⟩,⟨⟨(R u15 Z622 15),(R (R Z5379 u86 86) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6707,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2621 113),Z7333,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3639⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z5834,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u38 Z1933 38),Z6850,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2947 113),Z7693,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4752 u72 72) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1298,Z6156,Z1298,Z1298⟩,⟨(R u108 Z2277 108),Z7034,(R u108 Z2277 108),(R u108 Z2277 108)⟩,Z3217⟩,⟨⟨Z471,(R Z4962 u87 87),Z471,Z471⟩,⟨Z1464,Z6532,Z1464,Z1464⟩,⟨(R u49 Z2509 49),(R Z7193 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3451⟩,⟨⟨Z690,(R Z5469 u87 87),Z690,Z690⟩,⟨Z1789,Z6738,Z1789,Z1789⟩,⟨(R u84 Z2683 84),Z7444,(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3724⟩,⟨⟨Z935,(R Z5886 u82 82),Z935,Z935⟩,⟨Z2015,Z6886,Z2015,Z2015⟩,⟨(R u106 Z3007 106),Z7739,(R u106 Z3007 106),(R u106 Z3007 106)⟩,(R Z4034 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4258 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1070 u86 86) u87 87),Z6016,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u40 (R u38 Z2046 38) 40),(R Z6915 u82 82),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,Z3080⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4796 u72 72) u86 86) u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1339 u82 82),(R Z6220 u82 82),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2338,Z7097,Z2338,Z2338⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z543 79),(R Z5154 u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1508,Z6595,Z1508,Z1508⟩,⟨(R u113 Z2536 113),(R Z7240 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3525⟩,⟨⟨Z722,Z5582,Z722,Z722⟩,⟨(R u40 Z1837 40),Z6782,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u38 Z2767 38),Z7595,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4406,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1100 u24 24),Z6063,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6959,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,Z3124⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R Z4846 u72 72) u120 120),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R Z1389 u95 95),Z6280,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2364,Z7120,Z2364,Z2364⟩,(R u63 Z3272 63)⟩,⟨⟨(R u108 Z595 108),(R Z5330 u86 86),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1551 u86 86),Z6663,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2570 113),(R Z7281 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3589⟩,⟨⟨(R u79 Z751 79),(R Z5776 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1919 u102 102),Z6828,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2870,Z7649,Z2870,Z2870⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4709 u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1286,(R Z6103 u82 82),Z1286,Z1286⟩,⟨Z2203,Z6990,Z2203,Z2203⟩,Z3189⟩,⟨⟨(R u1 Z424 1),(R (R Z4902 u72 72) u120 120),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u96 Z1427 96),Z6455,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7161,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3351⟩,⟨⟨(R u79 Z647 79),(R Z5404 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6714 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2632 113),Z7411,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3647⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5855,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 (R u38 Z1937 38) 40),Z6855,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨Z2965,Z7702,Z2965,Z2965⟩,Z3886⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4756 u72 72),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1302,Z6167,Z1302,Z1302⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z7041 u82 82),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3222⟩,⟨⟨(R Z483 u42 42),Z5032,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1478,Z6540,Z1478,Z1478⟩,⟨(R u49 Z2514 49),(R Z7200 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3462⟩,⟨⟨Z695,(R Z5501 u87 87),Z695,Z695⟩,⟨Z1808,Z6745,Z1808,Z1808⟩,⟨Z2700,Z7486,Z2700,Z2700⟩,Z3749⟩,⟨⟨(R u84 Z952 84),Z5956,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2025 u104 104),Z6891,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3013,Z7763,Z3013,Z3013⟩,(R Z4058 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4294 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1075 u87 87),Z6025,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u40 Z2050 40),Z6922,(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R Z3094 u44 44)⟩,⟨⟨(R u65 Z227 65),(R (R Z4809 u72 72) u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1344,(R Z6228 u82 82),Z1344,Z1344⟩,⟨Z2344,Z7106,Z2344,Z2344⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z555 79),(R Z5187 u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1518,Z6607,Z1518,Z1518⟩,⟨(R u49 Z2542 49),(R Z7247 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3536⟩,⟨⟨(R u15 Z732 15),Z5639,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u108 Z1852 108),Z6806,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u38 Z2773 38),Z7611,(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4430,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1154 u24 24),Z6071,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2169 106),Z6972,(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u63 Z3140 63)⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4866 u72 72),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1394,Z6312,Z1394,Z1394⟩,⟨Z2377,Z7126,Z2377,Z2377⟩,(R u127 Z3296 127)⟩,⟨⟨(R u108 Z604 108),(R Z5342 u86 86),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u96 (R u88 Z1643 88) 96),Z6691,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R Z2593 u82 82),(R Z7291 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3595⟩,⟨⟨(R u15 Z760 15),Z5785,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 (R u38 Z1925 38) 40),Z6835,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨Z2912,Z7663,Z2912,Z2912⟩,Z3874⟩⟩,⟨⟨⟨Z113,(R Z4726 u120 120),Z113,Z113⟩,⟨Z1290,Z6124,Z1290,Z1290⟩,⟨(R u108 Z2223 108),Z6997,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3197⟩,⟨⟨(R u65 Z440 65),Z4920,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 Z1432 96),Z6480,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7171,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3412⟩,⟨⟨(R u79 Z659 79),(R Z5414 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u106 Z1753 106),Z6727,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2636 113),Z7424,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3663⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5863 u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1941 38),Z6871,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2983,Z7711,Z2983,Z2983⟩,(R Z3978 u72 72)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z4765 u72 72) u120 120),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1306,(R Z6184 u82 82),Z1306,Z1306⟩,⟨(R u108 Z2286 108),(R Z7051 u82 82),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3226⟩,⟨⟨(R u106 Z492 106),Z5050,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1482,Z6556,Z1482,Z1482⟩,⟨(R u49 Z2518 49),(R Z7217 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3467⟩,⟨⟨Z708,(R (R Z5507 u87 87) u120 120),Z708,Z708⟩,⟨Z1815,(R Z6749 u82 82),Z1815,Z1815⟩,⟨(R u49 Z2719 49),Z7569,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3762⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R Z5963 u82 82),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u40 (R u38 Z2031 38) 40),Z6900,(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨(R u63 Z3025 63),Z7768,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4308 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1084,Z6032,Z1084,Z1084⟩,⟨(R Z2107 u42 42),Z6935,(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u108 Z3105 108)⟩,⟨⟨(R u65 Z238 65),(R Z4816 u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1364,Z6244,Z1364,Z1364⟩,⟨(R u38 Z2350 38),Z7110,(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R u127 Z3258 127)⟩,⟨⟨Z567,Z5192,Z567,Z567⟩,⟨(R u96 Z1527 96),Z6619,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u49 Z2546 49),(R Z7254 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3542⟩,⟨⟨(R u15 Z741 15),Z5694,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u108 Z1859 108),Z6815,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z7632,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4498,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1259,Z6087,Z1259,Z1259⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6978,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u15 Z317 15),(R Z4881 u72 72),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1410,Z6336,Z1410,Z1410⟩,⟨Z2384,Z7134,Z2384,Z2384⟩,Z3318⟩,⟨⟨(R u108 Z611 108),(R Z5359 u86 86),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u96 (R u88 Z1650 88) 96),Z6699,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2597 49),Z7296,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3620⟩,⟨⟨(R u15 Z767 15),(R Z5825 u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1929 38),Z6839,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2932 49),Z7684,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4741 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1294,Z6135,Z1294,Z1294⟩,⟨(R u108 (R u106 Z2270 106) 108),Z7007,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,Z3208⟩,⟨⟨(R u65 Z450 65),(R Z4942 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 (R u84 Z1438 84) 96),Z6496,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R Z2477 u44 44),(R Z7189 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3420⟩,⟨⟨Z676,(R Z5444 u87 87),Z676,Z676⟩,⟨Z1785,Z6733,Z1785,Z1785⟩,⟨(R Z2670 u20 20),Z7434,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3704⟩,⟨⟨(R Z887 u20 20),Z5868,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1977,Z6881,Z1977,Z1977⟩,⟨Z2992,Z7730,Z2992,Z2992⟩,(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4785 u72 72) u86 86),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1317,(R Z6196 u82 82),Z1317,Z1317⟩,⟨Z2300,Z7067,Z2300,Z2300⟩,(R u63 Z3232 63)⟩,⟨⟨(R u106 Z501 106),(R Z5078 u86 86),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R Z1495 u95 95),Z6564,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2527 113),(R Z7226 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3495⟩,⟨⟨Z714,Z5549,Z714,Z714⟩,⟨Z1821,(R Z6754 u82 82),Z1821,Z1821⟩,⟨(R u113 Z2733 113),Z7577,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3767⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),Z5991,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u40 Z2035 40),(R Z6905 u82 82),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u127 Z3051 127),Z7795,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4126 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22158 ok22158)
