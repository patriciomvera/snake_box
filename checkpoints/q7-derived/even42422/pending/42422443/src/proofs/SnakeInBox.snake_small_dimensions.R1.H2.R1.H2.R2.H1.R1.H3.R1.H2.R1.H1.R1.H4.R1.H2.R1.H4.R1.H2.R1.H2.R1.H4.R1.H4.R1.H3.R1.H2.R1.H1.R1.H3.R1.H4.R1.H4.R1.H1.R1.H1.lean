import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def s36258 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 57349) (lf 57349)) (node (lf 4362346521) (lf 7084387477402337886232) (lf 4362346521) (lf 4362346521)) (node (lf 1053962173196812426) (lf 122608700948488) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 111225898279995991999184976) (lf 8560226090190170095654) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 11476787339) (lf 3482023) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122137102) (lf 9298239962830412316700) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 120410953375891) (lf 1044936275599810616) (lf 120410953375891) (lf 120410953375891)) (node (lf 9150697582724241866934) (lf 1062964968028782640) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013723795) (lf 878307492130979886) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 8855274920576303972398) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407855771) (lf 8560036922513145774088) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445872513900345131228) (lf 990900782826750022) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698127515) (lf 1134986279256391696) (lf 14698127515) (lf 14698127515)) (node (lf 16980091037) (lf 1080969471201968192) (lf 16980091037) (lf 16980091037)) (node (lf 57731273269289) (lf 8117414146134136815628) (lf 57731273269289) (lf 57731273269289)) (lf 3244301))) (node (node (node (lf 1409359877) (lf 3293515) (lf 1409359877) (lf 1409359877)) (node (lf 100617059360903) (lf 9150539907251877609496) (lf 100617059360903) (lf 100617059360903)) (node (lf 100949364644900102929465358) (lf 1004413777510744084) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1153054011731804368) (lf 936856486041747498) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1140973579) (lf 3219847) (lf 1140973579) (lf 1140973579)) (node (lf 62125695639569) (lf 963870381587218472) (lf 62125695639569) (lf 62125695639569)) (node (lf 14295916693) (lf 122609104093258) (lf 14295916693) (lf 14295916693)) (node (lf 17249018101) (lf 1098986073164251186) (lf 17249018101) (lf 17249018101))) (node (node (lf 10537312403) (lf 113262784528456) (lf 10537312403) (lf 10537312403)) (node (lf 11511308769138242404392) (lf 136351119769646) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 12839492372788973043740) (lf 1098953083654111240) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2105595) (lf 1098993770953605202) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736280076) (lf 7822284257551779889168) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788228421268019740704) (lf 9298276011418640646208) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1925227) (lf 107762072027156) (lf 1925227) (lf 1925227)) (lf 3490077))) (node (node (node (lf 7305658333200028598407) (lf 3359063) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728186064937) (lf 1134992876326158364) (lf 57728186064937) (lf 57728186064937)) (node (lf 1712209) (lf 990896932791222314) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 107764488011824) (lf 2007157) (lf 2007157))) (node (node (lf 26939175837705) (lf 878301992559493136) (lf 26939175837705) (lf 26939175837705)) (node (lf 1089973376620322962) (lf 1080969471201902632) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1761367) (lf 134153573490804) (lf 1761367) (lf 1761367)) (node (lf 16846315739) (lf 1044942878038360120) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642899) (lf 14362894422) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 12214403126) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827023) (lf 909834885995773960) (lf 1827023) (lf 1827023)) (lf 8658067577)) (node (node (lf 8117414157133615939724) (lf 9298239956233342550032) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 47834058006599) (lf 138552290541646) (lf 47834058006599) (lf 47834058006599)) (node (lf 8389501035) (lf 1062957274131955732) (lf 8389501035) (lf 8389501035)) (lf 3260715))) (node (node (node (lf 83572548509830) (lf 3309923) (lf 83572548509830) (lf 83572548509830)) (node (lf 1053944579064422538) (lf 105563585773596) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 131955422773392) (lf 134153237332016) (lf 131955422773392) (lf 131955422773392)) (node (lf 16712114389) (lf 1098981670956531760) (lf 16712114389) (lf 16712114389))) (node (node (lf 114909770817673) (lf 878301993364799516) (lf 114909770817673) (lf 114909770817673)) (node (lf 2007189) (lf 1117010363385823272) (lf 2007189) (lf 2007189)) (node (lf 14363033752) (lf 6789032397843495747592) (lf 14363033752) (lf 14363033752)) (node (lf 114852675792889672121417788) (lf 909834889485434940) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 88520954912905) (lf 702640709391581200) (lf 88520954912905) (lf 88520954912905)) (node (lf 1423205656265465884) (lf 9150449853951027707962) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7047274567) (lf 8559955859918876213260) (lf 7047274567) (lf 7047274567)) (lf 3219847)) (node (node (lf 1826977) (lf 1080947480969150488) (lf 1826977) (lf 1826977)) (node (lf 44535120453641) (lf 9298276025712291807322) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194347) (lf 7674674288259443916838) (lf 16175194347) (lf 16175194347)) (lf 3424567)))) (node (node (node (node (lf 155655) (lf 3211591) (lf 155655) (lf 155655)) (node (lf 12953329821) (lf 7822284261949826400280) (lf 12953329821) (lf 12953329821)) (node (lf 5436432397) (lf 1004406080392364044) (lf 5436432397) (lf 5436432397)) (node (lf 111225898279994892218925104) (lf 107763548422186) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 13624500363) (lf 3228021) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664260774) (lf 864786790262095912) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8043744303020015894674) (lf 122608701374524) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 66528306077753) (lf 1098999263142838320) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161436819) (lf 878307492667850806) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 105564793733166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 882798994580127752) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9335178535360133824700) (lf 936859786321461322) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14698111115) (lf 9150368766067990708240) (lf 14698111115) (lf 14698111115)) (node (lf 516151) (lf 8855365002464456196160) (lf 516151) (lf 516151)) (node (lf 62129453998121) (lf 909834886264209420) (lf 62129453998121) (lf 62129453998121)) (lf 3522833))) (node (node (node (lf 4764803079) (lf 3408207) (lf 4764803079) (lf 4764803079)) (node (lf 100067236438150) (lf 136349643374616) (lf 100067236438150) (lf 100067236438150)) (node (lf 114912858300559) (lf 107764958674982) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852679219) (lf 1062957275608350762) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956875) (lf 3441021) (lf 9731956875) (lf 9731956875)) (node (lf 11216124835161333628944) (lf 1135007169977434152) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 117112149942421) (lf 122609506746448) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303956185273) (lf 8707854092572713254962) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14295441557) (lf 131954482479176) (lf 14295441557) (lf 14295441557)) (node (lf 136901614297241) (lf 7084387493895012302902) (lf 136901614297241) (lf 136901614297241)) (node (lf 139103053717661) (lf 6936804508817045258248) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105535) (lf 1062977068562481256) (lf 2105535) (lf 2105535))) (node (node (lf 121506572230797) (lf 9298023783451228373008) (lf 121506572230797) (lf 121506572230797)) (node (lf 1153027620231151776) (lf 1080980466318344264) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7181262891) (lf 882803393432010772) (lf 7181262891) (lf 7181262891)) (lf 3490079))) (node (node (node (lf 22541666164743) (lf 3539287) (lf 22541666164743) (lf 22541666164743)) (node (lf 89464347826477860678582280) (lf 95667980976156) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 62127843434569) (lf 105015306240048) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727329300565) (lf 945857082320945200) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 44533509398537) (lf 13087408144) (lf 44533509398537) (lf 44533509398537)) (node (lf 1548467) (lf 589864) (lf 1548467) (lf 1548467)) (node (lf 16577650899) (lf 1062960575552520266) (lf 16577650899) (lf 16577650899)) (node (lf 16846119099) (lf 8560181064089500958776) (lf 16846119099) (lf 16846119099))) (node (node (lf 7896026202252887867526) (lf 1135026965952036954) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 138001260044443) (lf 116560447045686) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925351) (lf 1044942874817134600) (lf 1925351) (lf 1925351)) (lf 8658034753)) (node (node (lf 270351) (lf 702645109585575960) (lf 270351) (lf 270351)) (node (lf 98531217821732469624815622) (lf 131955623329876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104396091627) (lf 8560280123490093989908) (lf 139104396091627) (lf 139104396091627)) (lf 3440943))) (node (node (node (lf 10201727113) (lf 3260777) (lf 10201727113) (lf 10201727113)) (node (lf 12684976269) (lf 927827290380369948) (lf 12684976269) (lf 12684976269)) (node (lf 102158438020456222141603906) (lf 107764958773298) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147479) (lf 115461874925616) (lf 8121147479) (lf 8121147479))) (node (node (lf 936836693155233932) (lf 13087506460) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 31339772796951) (lf 16912449576) (lf 31339772796951) (lf 31339772796951)) (node (lf 1794139) (lf 8559919828922833928200) (lf 1794139) (lf 1794139)) (node (lf 139105067245789) (lf 1044942878306795580) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10805780617) (lf 702640711539064848) (lf 10805780617) (lf 10805780617)) (node (lf 16980091067) (lf 1135009369000837178) (lf 16980091067) (lf 16980091067)) (node (lf 16040927463) (lf 846753699786522636) (lf 16040927463) (lf 16040927463)) (lf 3293443)) (node (node (lf 1826971) (lf 7822203197156533583896) (lf 1826971) (lf 1826971)) (node (lf 1477224663142154248) (lf 105014769737770) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16040943823) (lf 7674692302657953431590) (lf 16040943823) (lf 16040943823)) (lf 3359035)))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 1138823) (lf 1138823)) (node (lf 864779649611399312) (lf 9298023787849274884120) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 7315628113) (lf 122608700981260) (lf 7315628113) (lf 7315628113)) (node (lf 141303419347177) (lf 1098971775351783466) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1946263557) (lf 3375481) (lf 1946263557) (lf 1946263557)) (node (lf 35737416622121) (lf 11677319208) (lf 35737416622121) (lf 35737416622121)) (node (lf 1744981) (lf 1004423675799896124) (lf 1744981) (lf 1744981)) (node (lf 13872496543863466164280) (lf 8707709977384637136946) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10182728842672787832836) (lf 13087719478) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524816023607) (lf 113261375242286) (lf 66524816023607) (lf 66524816023607)) (node (lf 6241869909) (lf 107761266720776) (lf 6241869909) (lf 6241869909)) (node (lf 1056879) (lf 1098989372907094090) (lf 1056879) (lf 1056879))) (node (node (lf 33537051025429) (lf 8855256889685120040976) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564855) (lf 117660629778496) (lf 1564855) (lf 1564855)) (node (lf 108807456308923179341512744) (lf 1044942875085570060) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3277077))) (node (node (node (lf 10134560903) (lf 3178833) (lf 10134560903) (lf 10134560903)) (node (lf 1035927981531652230) (lf 783712100156768284) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 113813078204559) (lf 1044926379995160614) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662547) (lf 8707854088174666743850) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222795) (lf 3383707) (lf 11745222795) (lf 11745222795)) (node (lf 11289920815357025861650) (lf 1080966172666970152) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14832803989) (lf 122610312052828) (lf 14832803989) (lf 14832803989)) (node (lf 2056315) (lf 8560136028093227171896) (lf 2056315) (lf 2056315))) (node (node (lf 3691192343) (lf 13826023502) (lf 3691192343) (lf 3691192343)) (node (lf 136902151184537) (lf 864791188845625398) (lf 136902151184537) (lf 136902151184537)) (node (lf 138553297944732) (lf 8117396129536604045320) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056383) (lf 8560280153176907939914) (lf 2056383) (lf 2056383))) (node (node (lf 121506840682637) (lf 116557896908816) (lf 121506840682637) (lf 121506840682637)) (node (lf 680003) (lf 16107044936) (lf 680003) (lf 680003)) (node (lf 15906726059) (lf 8117414150532183326740) (lf 15906726059) (lf 15906726059)) (lf 3227943))) (node (node (node (lf 40133852274697) (lf 3293533) (lf 40133852274697) (lf 40133852274697)) (node (lf 10994736874783047434250) (lf 100066027552796) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7583965201) (lf 13154115632) (lf 7583965201) (lf 7583965201)) (node (lf 13724936103172250566740) (lf 1098979471933243440) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 82209907429036952849072136) (lf 878301993096364056) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16443138197) (lf 13825065000) (lf 16443138197) (lf 16443138197)) (node (lf 135804116164807) (lf 1062963868517261392) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732084797) (lf 8707800052675719594040) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 31337759285257) (lf 16913031292) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150619963546) (lf 131953610063926) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925315) (lf 8117504215927661133832) (lf 1925315) (lf 1925315)) (lf 17249050817)) (node (node (lf 778267) (lf 819738698689347608) (lf 778267) (lf 778267)) (node (lf 127007486173319) (lf 119861129461846) (lf 127007486173319) (lf 127007486173319)) (node (lf 138554573168874) (lf 846767993437683750) (lf 138554573168874) (lf 138554573168874)) (lf 3260721))) (node (node (node (lf 5033287691) (lf 3244397) (lf 5033287691) (lf 5033287691)) (node (lf 1941645) (lf 113260167282716) (lf 1941645) (lf 1941645)) (node (lf 102158438020456222074355730) (lf 860290895269298232) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130791) (lf 134153572876336) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812111379) (lf 107214597963816) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 6863008546213539004462) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439179) (lf 7674512142180183867400) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719085) (lf 8560226102284798001212) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1269787) (lf 819734300642836496) (lf 1269787) (lf 1269787)) (node (lf 1581245) (lf 119859250413626) (lf 1581245) (lf 1581245)) (node (lf 16040911047) (lf 882803392895139852) (lf 16040911047) (lf 16040911047)) (lf 3178761)) (node (node (lf 1564815) (lf 6863008534118911098904) (lf 1564815) (lf 1564815)) (node (lf 6107521035) (lf 13154902111) (lf 6107521035) (lf 6107521035)) (node (lf 16040714415) (lf 909834888009039910) (lf 16040714415) (lf 16040714415)) (lf 3244349)))) (node (node (node (node (lf 1597579) (lf 3490121) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 1116976278525247512) (lf 1368103) (lf 1368103)) (node (lf 1495245659191197708) (lf 1099000914021089292) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 9445818464107210014928) (lf 7453331375972059414570) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10537246859) (lf 3473785) (lf 10537246859) (lf 10537246859)) (node (lf 62126769446959) (lf 864791188308672552) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327672045589) (lf 108864805265478) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130805) (lf 945863685833375794) (lf 16712130805) (lf 16712130805))) (node (node (lf 10182981046451145187332) (lf 13087752250) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 35737953443865) (lf 9150539919346505515054) (lf 35737953443865) (lf 35737953443865)) (node (lf 8389369941) (lf 945830694041813000) (lf 8389369941) (lf 8389369941)) (node (lf 1007711) (lf 1098992671441977424) (lf 1007711) (lf 1007711))) (node (node (lf 51129237020685) (lf 102264245534736) (lf 51129237020685) (lf 51129237020685)) (node (lf 96716463925156082222497824) (lf 136352327729216) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 136355549880550) (lf 8560280119092047478796) (lf 136355549880550) (lf 136355549880550)) (lf 3424537))) (node (node (node (lf 13355835527) (lf 3195219) (lf 13355835527) (lf 13355835527)) (node (lf 31338833174537) (lf 85766739132444) (lf 31338833174537) (lf 31338833174537)) (node (lf 8191291231262545068174) (lf 860290894329774122) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846315731) (lf 936846584397054000) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892968591) (lf 3539327) (lf 13892968591) (lf 13892968591)) (node (lf 12550824083) (lf 954868679756480552) (lf 12550824083) (lf 12550824083)) (node (lf 134705007206597) (lf 129755526299711) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980599027) (lf 909834889216999480) (lf 16980599027) (lf 16980599027))) (node (node (lf 10268893319) (lf 14227767331) (lf 10268893319) (lf 10268893319)) (node (lf 33539064487963) (lf 105565330604086) (lf 33539064487963) (lf 33539064487963)) (node (lf 778327) (lf 8117414143935113560072) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 8707908152260916215888) (lf 1958111) (lf 1958111))) (node (node (lf 121508719730829) (lf 131951059927056) (lf 121508719730829) (lf 121508719730829)) (node (lf 1728707) (lf 117661569302606) (lf 1728707) (lf 1728707)) (node (lf 16846250155) (lf 936856484565352468) (lf 16846250155) (lf 16846250155)) (lf 3522857))) (node (node (node (lf 79791760533807327459983364) (lf 3162467) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15772016811) (lf 8855274910680699322396) (lf 15772016811) (lf 15772016811)) (node (lf 16107839694) (lf 120959097602096) (lf 16107839694) (lf 16107839694)) (node (lf 16980549875) (lf 945859281344233520) (lf 16980549875) (lf 16980549875))) (node (node (lf 114908697059465) (lf 963877532842246168) (lf 114908697059465) (lf 114908697059465)) (node (lf 2007225) (lf 1080980466318344232) (lf 2007225) (lf 2007225)) (node (lf 14430150809) (lf 1099000919389798492) (lf 14430150809) (lf 14430150809)) (node (lf 68727329235005) (lf 8707908139066776682552) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 84122774184073) (lf 83572547584016) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723570860061) (lf 9298276005921082507318) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852597349) (lf 9003056017858387312648) (lf 7852597349) (lf 7852597349)) (lf 1157563659344281792)) (node (node (lf 1319067) (lf 927825091356852248) (lf 1319067) (lf 1319067)) (node (lf 1035941177349128326) (lf 131956025983066) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211023) (lf 1044926379994775590) (lf 7584211023) (lf 7584211023)) (lf 3277107))) (node (node (node (lf 9597722763) (lf 3375473) (lf 9597722763) (lf 9597722763)) (node (lf 26941189349415) (lf 119857237147676) (lf 26941189349415) (lf 26941189349415)) (node (lf 133605361361107) (lf 1004413779926663224) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880247) (lf 1044949469739221040) (lf 16577880247) (lf 16577880247))) (node (node (lf 10134659219) (lf 117660831105064) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 7084387489496965791790) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733373595) (lf 6789149491433807593480) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104664527069) (lf 8707908141265799938108) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6107389979) (lf 954842291477217296) (lf 6107389979) (lf 6107389979)) (node (lf 16980123837) (lf 9298239979323086733370) (lf 16980123837) (lf 16980123837)) (node (lf 15503777959) (lf 8560117989505461846028) (lf 15503777959) (lf 15503777959)) (lf 3293449)) (node (node (lf 2214830105) (lf 100065759117336) (lf 2214830105) (lf 2214830105)) (node (lf 120410416439435) (lf 105012487651336) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129722695761) (lf 1044942876830400550) (lf 62129722695761) (lf 62129722695761)) (lf 3375425))))) (node (node (node (node (node (lf 90117) (lf 3522881) (lf 90117) (lf 90117)) (node (lf 4362346513) (lf 837753098406936600) (lf 4362346513) (lf 4362346513)) (node (lf 8634058124478159274122) (lf 1004384090159480844) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 111225344864161882050265136) (lf 8707854085975643488294) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 13624270987) (lf 3506545) (lf 13624270987) (lf 13624270987)) (node (lf 96218744414351) (lf 9298275991627431346204) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605092909203) (lf 1098983324787834936) (lf 133605092909203) (lf 133605092909203)) (node (lf 2039929) (lf 1098993765584617520) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 107214061240366) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 9297996778346138517550) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407790235) (lf 8707610875103090622472) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445872513900345131196) (lf 1044943978355294278) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12550627475) (lf 783705504831881232) (lf 12550627475) (lf 12550627475)) (node (lf 16980091037) (lf 1116998268757803072) (lf 16980091037) (lf 16980091037)) (node (lf 57731139051561) (lf 8560136003903971360780) (lf 57731139051561) (lf 57731139051561)) (lf 3260685))) (node (node (node (lf 1409392645) (lf 3342667) (lf 1409392645) (lf 1409392645)) (node (lf 127005875364007) (lf 117657945423896) (lf 127005875364007) (lf 127005875364007)) (node (lf 100949364644900102929432590) (lf 990873288258060308) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1153054011597586640) (lf 945863685296504874) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 3154255887) (lf 3375485) (lf 3154255887) (lf 3154255887)) (node (lf 62126769446929) (lf 12214255656) (lf 62126769446929) (lf 62126769446929)) (node (lf 134705007206611) (lf 114362363281471) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712114409) (lf 8560235103986494619698) (lf 16712114409) (lf 16712114409))) (node (node (lf 14295408787) (lf 589859) (lf 14295408787) (lf 14295408787)) (node (lf 12953526455) (lf 138550143057966) (lf 12953526455) (lf 12953526455)) (node (lf 139103053766869) (lf 882803392626704392) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105591) (lf 1044956072983199836) (lf 2105591) (lf 2105591))) (node (node (lf 86322065875085) (lf 105562780467216) (lf 86322065875085) (lf 86322065875085)) (node (lf 869299194305118368) (lf 13825065032) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7449976939) (lf 909808493555744788) (lf 7449976939) (lf 7449976939)) (lf 3522845))) (node (node (node (lf 1122313) (lf 3424599) (lf 1122313) (lf 1122313)) (node (lf 57727649128457) (lf 6862972507520915324956) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436465225) (lf 1004423674591936554) (lf 5436465225) (lf 5436465225)) (node (lf 66528306159701) (lf 891813885987192880) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 44531361882121) (lf 107212047974416) (lf 44531361882121) (lf 44531361882121)) (node (lf 1515699) (lf 1116998268757737512) (lf 1515699) (lf 1515699)) (node (lf 12618104422856248672278) (lf 134153572876383) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846315707) (lf 1062957276547874872) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159239) (lf 1135024766928781398) (lf 12282159239) (lf 12282159239)) (node (lf 102816351084699) (lf 1080963973643829302) (lf 102816351084699) (lf 102816351084699)) (node (lf 876647) (lf 936856483760046088) (lf 876647) (lf 876647)) (lf 8658067569)) (node (node (lf 8117414155484147122316) (lf 702645107438092312) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217821735768226848834) (lf 117661971955796) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8389533805) (lf 1098986071150985236) (lf 8389533805) (lf 8389533805)) (lf 3309867))) (node (node (node (lf 83572548509830) (lf 3342691) (lf 83572548509830) (lf 83572548509830)) (node (lf 1548459) (lf 8855301932278463594524) (lf 1548459) (lf 1548459)) (node (lf 16107839632) (lf 860288695843356722) (lf 16107839632) (lf 16107839632)) (node (lf 16980549845) (lf 108864805060656) (lf 16980549845) (lf 16980549845))) (node (node (lf 720655664502898824) (lf 107212853280796) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1098981675520901268) (lf 14630469672) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 136353804877976) (lf 6936606350433440595976) (lf 136353804877976) (lf 136353804877976)) (node (lf 114852565098911132447113276) (lf 936856487249707068) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10805780629) (lf 6420169578360718196752) (lf 10805780629) (lf 10805780629)) (node (lf 12953559227) (lf 9298023806540972556346) (lf 12953559227) (lf 12953559227)) (node (lf 7047274535) (lf 882796795825274892) (lf 7047274535) (lf 7047274535)) (lf 3227907)) (node (node (lf 1269911) (lf 1116976278524985368) (lf 1269911) (lf 1269911)) (node (lf 57729259986953) (lf 136355548954736) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194343) (lf 8560118003799113007142) (lf 16175194343) (lf 16175194343)) (lf 3506487)))) (node (node (node (node (lf 155659) (lf 3227975) (lf 155659) (lf 155659)) (node (lf 10805780625) (lf 105563317338136) (lf 10805780625) (lf 10805780625)) (node (lf 7315628107) (lf 107761535279116) (lf 7315628107) (lf 7315628107)) (node (lf 132507192107241) (lf 936842186350526506) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7453250302387237781643) (lf 3277173) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664260750) (lf 95662343831592) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929188018558074372242) (lf 1004413780195098684) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13872528070710259515496) (lf 1099008059235991600) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 7748434236364146507923) (lf 107214598111286) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 9298023799943902789678) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 801715503818473480) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872510601273245884) (lf 990902981850005578) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14698373275) (lf 9297942718657935556624) (lf 14698373275) (lf 14698373275)) (node (lf 516143) (lf 116561118134336) (lf 516143) (lf 516143)) (node (lf 66527500509225) (lf 936856484028481548) (lf 66527500509225) (lf 66527500509225)) (lf 3178773))) (node (node (node (lf 4764852231) (lf 3440975) (lf 4764852231) (lf 4764852231)) (node (lf 126456052433063) (lf 138548666662936) (lf 126456052433063) (lf 126456052433063)) (node (lf 131405666967751) (lf 107763280371750) (lf 131405666967751) (lf 131405666967751)) (node (lf 7718199347) (lf 1098986072627380266) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956871) (lf 3506557) (lf 9731956871) (lf 9731956871)) (node (lf 1466419) (lf 864793387331960872) (lf 1466419) (lf 1466419)) (node (lf 134704470319253) (lf 115461875032146) (lf 134704470319253) (lf 134704470319253)) (node (lf 17249018041) (lf 8707908135768241799218) (lf 17249018041) (lf 17249018041))) (node (node (lf 14295474325) (lf 954876383787122766) (lf 14295474325) (lf 14295474325)) (node (lf 12953526425) (lf 102266795671606) (lf 12953526425) (lf 12953526425)) (node (lf 138553297944788) (lf 882806691161636872) (lf 138553297944788) (lf 138553297944788)) (node (lf 2056439) (lf 1099005865581510760) (lf 2056439) (lf 2056439))) (node (node (lf 88521223348365) (lf 9664266256) (lf 88521223348365) (lf 88521223348365)) (node (lf 1153027620231119008) (lf 1117009263874179144) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040960235) (lf 7674647256766074994708) (lf 16040960235) (lf 16040960235)) (lf 3522847))) (node (node (node (lf 40133852209159) (lf 3391835) (lf 40133852209159) (lf 40133852209159)) (node (lf 1400875) (lf 8855220867485170778140) (lf 1400875) (lf 1400875)) (node (lf 62127843434513) (lf 105015708942384) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936103172250681444) (lf 990893079265738800) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 82209907356971112272592904) (lf 878287699444989976) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16443220147) (lf 131948912115752) (lf 16443220147) (lf 16443220147)) (node (lf 14430134423) (lf 1062972121162809418) (lf 14430134423) (lf 14430134423)) (node (lf 9298289549712696230074) (lf 9002902921859335503928) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1253401) (lf 16107044899) (lf 1253401) (lf 1253401)) (node (lf 7010609527555859234970) (lf 9150539923744552026166) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990887) (lf 1062957273326649352) (lf 1990887) (lf 1990887)) (lf 8657969217)) (node (node (lf 778273) (lf 85772107743256) (lf 778273) (lf 778273)) (node (lf 98531217821735768159698950) (lf 136353669906516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177963) (lf 882798996593393702) (lf 16175177963) (lf 16175177963)) (lf 3506479))) (node (node (node (lf 1138699) (lf 3309929) (lf 1138699) (lf 1138699)) (node (lf 15906201741) (lf 10469572636) (lf 15906201741) (lf 15906201741)) (node (lf 102157552558725185994768402) (lf 107764085678130) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147447) (lf 120959433146416) (lf 8121147447) (lf 8121147447))) (node (node (lf 936836693155233928) (lf 1080971123422527516) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 65424767508531) (lf 1117024657037197352) (lf 65424767508531) (lf 65424767508531)) (node (lf 51133398278219) (lf 6124985639985762959368) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067180253) (lf 1062957276816310332) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12416458905) (lf 85771570872336) (lf 12416458905) (lf 12416458905)) (node (lf 12685107357) (lf 113262180548666) (lf 12685107357) (lf 12685107357)) (node (lf 16577798375) (lf 107761535156236) (lf 16577798375) (lf 16577798375)) (lf 3318163)) (node (node (lf 1237135) (lf 95667712540696) (lf 1237135) (lf 1237135)) (node (lf 12101532530700077023240) (lf 105015306608690) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16040943791) (lf 8117414160427787976742) (lf 16040943791) (lf 16040943791)) (lf 3391803)))) (node (node (node (node (lf 1204359) (lf 3375433) (lf 1204359) (lf 1204359)) (node (lf 319523) (lf 981868287690866712) (lf 319523) (lf 319523)) (node (lf 6241787917) (lf 1004418175020449804) (lf 6241787917) (lf 6241787917)) (node (lf 132507057856721) (lf 882803394908405802) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9887580933094851559428) (lf 3408249) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 26941189333009) (lf 1080959575597105192) (lf 26941189333009) (lf 26941189333009)) (node (lf 64327672045651) (lf 1062972120223285308) (lf 64327672045651) (lf 64327672045651)) (node (lf 13872528070710259417144) (lf 891820490304831538) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10182981046451145187346) (lf 1080971125167358006) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 31339772715033) (lf 8855364992568851546158) (lf 31339772715033) (lf 31339772715033)) (node (lf 8389369947) (lf 891787497708060680) (lf 8389369947) (lf 8389369947)) (node (lf 1056863) (lf 990906280384888912) (lf 1056863) (lf 1056863))) (node (node (lf 51131384569883) (lf 9150404794865009737744) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564847) (lf 119859653066816) (lf 1564847) (lf 1564847)) (node (lf 108807751456828358694338600) (lf 1062957273595084812) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3293461))) (node (node (node (lf 11208302727) (lf 3211601) (lf 11208302727) (lf 11208302727)) (node (lf 31339370061863) (lf 819740897712603164) (lf 31339370061863) (lf 31339370061863)) (node (lf 131405532717199) (lf 105014769352746) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662515) (lf 828760191729549360) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706443) (lf 3408255) (lf 13892706443) (lf 13892706443)) (node (lf 12550856883) (lf 1135009369000722472) (lf 12550856883) (lf 12550856883)) (node (lf 16443416773) (lf 127556503724136) (lf 16443416773) (lf 16443416773)) (node (lf 8389615707) (lf 8707709980683172020280) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838675991) (lf 1080977173353726030) (lf 5838675991) (lf 5838675991)) (node (lf 1116998273120780440) (lf 7600923349557583544374) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 138553297895580) (lf 8560117987306438590472) (lf 138553297895580) (lf 138553297895580)) (node (lf 2023663) (lf 8117513262709334491216) (lf 2023663) (lf 2023663))) (node (node (lf 121508719763613) (lf 8855391997673941401616) (lf 121508719763613) (lf 121508719763613)) (node (lf 1614019) (lf 16643981384) (lf 1614019) (lf 1614019)) (node (lf 16040943819) (lf 8560136008302017871892) (lf 16040943819) (lf 16040943819)) (lf 3309863))) (node (node (node (lf 40134926016521) (lf 3342685) (lf 40134926016521) (lf 40134926016521)) (node (lf 10994736881380117200906) (lf 9150404801462079504412) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62127843385361) (lf 14966882352) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104933028083) (lf 107764756480048) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 82209907429036952849055752) (lf 878307490654584856) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1548473) (lf 1080977167783411752) (lf 1548473) (lf 1548473)) (node (lf 118211661586583) (lf 1062972121699680338) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926889558077) (lf 8560280143281303289912) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10330320810210796666888) (lf 684626310882066448) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1548349) (lf 136351656640566) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 8560226073697495678984) (lf 1990851) (lf 1990851)) (lf 17249018097)) (node (node (lf 188431) (lf 837753097467265048) (lf 188431) (lf 188431)) (node (lf 127008023044231) (lf 131955757547606) (lf 127008023044231) (lf 127008023044231)) (node (lf 1957999) (lf 107763279986726) (lf 1957999) (lf 1957999)) (lf 3162419))) (node (node (node (lf 2885902347) (lf 3260781) (lf 2885902347) (lf 2885902347)) (node (lf 15906349197) (lf 8855364982673246896156) (lf 15906349197) (lf 15906349197)) (node (lf 120410953392339) (lf 107764958822456) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130775) (lf 936857579513495600) (lf 16712130775) (lf 16712130775))) (node (node (lf 3422724115) (lf 107215269134376) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 7084369475098456277038) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139091) (lf 8117233999950018412552) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224719069) (lf 8707800054874742849596) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3959660571) (lf 837748699420753936) (lf 3959660571) (lf 3959660571)) (node (lf 12953559197) (lf 131953878499386) (lf 12953559197) (lf 12953559197)) (node (lf 16040911015) (lf 6936804511016068513804) (lf 16040911015) (lf 16040911015)) (lf 3211529)) (node (node (lf 1826959) (lf 7084369463003828371480) (lf 1826959) (lf 1826959)) (node (lf 58829174300683) (lf 120959097626716) (lf 58829174300683) (lf 58829174300683)) (node (lf 8855513644349823500462) (lf 936856485773312038) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3277117)))) (node (node (node (node (lf 1597587) (lf 3539273) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 1134990677303164952) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 107764958527508) (lf 1695823) (lf 1695823)) (node (lf 1153054011731837160) (lf 8117414162626811232298) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10537279629) (lf 3506553) (lf 10537279629) (lf 10537279629)) (node (lf 62125695688721) (lf 100060390408232) (lf 62125695688721) (lf 62125695688721)) (node (lf 14832804051) (lf 122608835657798) (lf 14832804051) (lf 14832804051)) (node (lf 16712130793) (lf 990899682107162674) (lf 16712130793) (lf 16712130793))) (node (node (lf 86321931657363) (lf 1135014320964337722) (lf 86321931657363) (lf 86321931657363)) (node (lf 66524816023593) (lf 119858445107246) (lf 66524816023593) (lf 66524816023593)) (node (lf 6241820701) (lf 990866690986606600) (lf 6241820701) (lf 6241820701)) (node (lf 974959) (lf 990907379896516690) (lf 974959) (lf 974959))) (node (node (lf 51131384569877) (lf 8855274904083629555728) (lf 51131384569877) (lf 51131384569877)) (node (lf 96718788228421268288241712) (lf 138551351017536) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16108036326) (lf 882796796362145812) (lf 16108036326) (lf 16108036326)) (lf 3490073))) (node (node (node (lf 11208417415) (lf 3277139) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999399) (lf 10469310492) (lf 57728185999399) (lf 57728185999399)) (node (lf 8781650092566125297806) (lf 107764958707754) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846315699) (lf 990889780730806320) (lf 16846315699) (lf 16846315699))) (node (node (lf 7600842263877932630150) (lf 878285499884830736) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16308986035) (lf 963875879145439272) (lf 16308986035) (lf 16308986035)) (node (lf 121510330671253) (lf 129755526979692) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980599019) (lf 936856486981271608) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282175639) (lf 14228676692) (lf 12282175639) (lf 12282175639)) (node (lf 67624059232307) (lf 9150449851752004452406) (lf 67624059232307) (lf 67624059232307)) (node (lf 778319) (lf 8560136001704948105224) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 8707908158857985982556) (lf 1958079) (lf 1958079))) (node (node (lf 6936696433977169445004) (lf 136349106503696) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1614018) (lf 119860592590926) (lf 1614018) (lf 1614018)) (node (lf 15772246187) (lf 945863683820109844) (lf 15772246187) (lf 15772246187)) (lf 3162411))) (node (node (node (lf 79791760605864921497911300) (lf 3195235) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12550758539) (lf 9150422815860589019164) (lf 12550758539) (lf 12550758539)) (node (lf 14027440272) (lf 122610311200816) (lf 14027440272) (lf 14027440272)) (node (lf 16443662549) (lf 990895278289027120) (lf 16443662549) (lf 16443662549))) (node (node (lf 88520417976457) (lf 13087473688) (lf 88520417976457) (lf 88520417976457)) (node (lf 1548437) (lf 1117009263874179112) (lf 1548437) (lf 1548437)) (node (lf 16711868569) (lf 1099008066416705644) (lf 16711868569) (lf 16711868569)) (node (lf 68726792364093) (lf 9003056044246666379320) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10268893333) (lf 8855121781696298680336) (lf 10268893333) (lf 10268893333)) (node (lf 68723839311901) (lf 864793387868880954) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852630117) (lf 666609713886167052) (lf 7852630117) (lf 7852630117)) (lf 3162371)) (node (node (lf 1319063) (lf 954846689523728408) (lf 1319063) (lf 1319063)) (node (lf 1035945575395639430) (lf 136354072559706) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584210991) (lf 882803394639970342) (lf 7584210991) (lf 7584210991)) (lf 3309875))) (node (node (node (lf 10403029131) (lf 3408241) (lf 10403029131) (lf 10403029131)) (node (lf 26941189349391) (lf 131951865233436) (lf 26941189349391) (lf 26941189349391)) (node (lf 120410819158163) (lf 990896933730746424) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577781975) (lf 1062963868517138480) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094675) (lf 1597480) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 837765193034842158) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139035) (lf 6936723444023752441864) (lf 138003542139035) (lf 138003542139035)) (node (lf 139104664527037) (lf 909835989533933638) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10537361555) (lf 9664004112) (lf 10537361555) (lf 10537361555)) (node (lf 139101174472861) (lf 9298276008120105762874) (lf 139101174472861) (lf 139101174472861)) (node (lf 9076870068535266164902) (lf 9002839847275296391180) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326217)) (node (node (lf 2214830097) (lf 8855256894083166552088) (lf 2214830097) (lf 2214830097)) (node (lf 1053962173398212802) (lf 74773166424072) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129722695729) (lf 1062957275339915302) (lf 62129722695729) (lf 62129722695729)) (lf 3408193))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 155653) (lf 155653)) (node (lf 10805813401) (lf 9297996766251510611992) (lf 10805813401) (lf 10805813401)) (node (lf 6241787979) (lf 122604942131212) (lf 6241787979) (lf 6241787979)) (node (lf 111225898279995991998988336) (lf 9003056034351061729318) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 11476885643) (lf 3539313) (lf 11476885643) (lf 11476885643)) (node (lf 131403384971431) (lf 819750793317302312) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361344659) (lf 107764958855228) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528440393833) (lf 1044956066809086000) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12013756563) (lf 13087653934) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 864786790799114286) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 9002758780282980319240) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513900345000124) (lf 1062958376864809030) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14698111123) (lf 7822203192758487072784) (lf 14698111123) (lf 14698111123)) (node (lf 532543) (lf 1135012667535720512) (lf 532543) (lf 532543)) (node (lf 66528037642313) (lf 8707709956493916209164) (lf 66528037642313) (lf 66528037642313)) (lf 3375377))) (node (node (node (lf 1105927) (lf 3539277) (lf 1105927) (lf 1105927)) (node (lf 127005338427527) (lf 119856968712216) (lf 127005338427527) (lf 127005338427527)) (node (lf 114912858300615) (lf 1004423673115541524) (lf 114912858300615) (lf 114912858300615)) (node (lf 1990771) (lf 990899681570291754) (lf 1990771) (lf 1990771))) (node (node (lf 5301739535) (lf 3391869) (lf 5301739535) (lf 5301739535)) (node (lf 11215908654132681310224) (lf 1080963973643681832) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 121510330785941) (lf 114362364190800) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114361) (lf 8707809056576439468082) (lf 16712114361) (lf 16712114361))) (node (node (lf 10537345173) (lf 589891) (lf 10537345173) (lf 10537345173)) (node (lf 12416639129) (lf 9150666020136072118318) (lf 12416639129) (lf 12416639129)) (node (lf 121510733455517) (lf 8560090965708674318344) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105583) (lf 1062970471492714588) (lf 2105583) (lf 2105583))) (node (node (lf 121506572230805) (lf 8855301925681393827856) (lf 121506572230805) (lf 121506572230805)) (node (lf 1153027620231151800) (lf 981901273039798344) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315742795) (lf 990873288056373268) (lf 7315742795) (lf 7315742795)) (lf 3359007))) (node (node (node (lf 22541129293831) (lf 3473751) (lf 22541129293831) (lf 22541129293831)) (node (lf 57728185999369) (lf 7084333436405832597532) (lf 57728185999369) (lf 57728185999369)) (node (lf 7583965263) (lf 1098983323848310826) (lf 7583965263) (lf 7583965263)) (node (lf 68727329415253) (lf 909828284765110320) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 44533509398541) (lf 927848735286345744) (lf 44533509398541) (lf 44533509398541)) (node (lf 12416606357) (lf 1135012667535654952) (lf 12416606357) (lf 12416606357)) (node (lf 12618104422856248573974) (lf 134155385471092) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846250203) (lf 1098986073566904376) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642887) (lf 14630469667) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109995) (lf 1116992771199664182) (lf 138001260109995) (lf 138001260109995)) (node (lf 942183) (lf 945863683014803464) (lf 942183) (lf 942183)) (lf 8658067521)) (node (node (lf 8117414157133615890572) (lf 6862891440528599253016) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 98530627489893313900199942) (lf 119860995244116) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8389501029) (lf 7748542319452104507412) (lf 8389501029) (lf 8389501029)) (lf 3326251))) (node (node (node (lf 9664798854) (lf 3178857) (lf 9664798854) (lf 9664798854)) (node (lf 1400973) (lf 9150449837458353291292) (lf 1400973) (lf 1400973)) (node (lf 1728595) (lf 1004403883919212594) (lf 1728595) (lf 1728595)) (node (lf 1135043461982863572) (lf 111063828348976) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 7674566190327676371080) (lf 927848736091652124) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1499191) (lf 16107044904) (lf 1499191) (lf 1499191)) (node (lf 16644751512) (lf 882782501905465352) (lf 16644751512) (lf 16644751512)) (node (lf 114852675792886373586534460) (lf 945863686504464444) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10268876937) (lf 6862891436130552741904) (lf 10268876937) (lf 10268876937)) (node (lf 1548475) (lf 12482838586) (lf 1548475) (lf 1548475)) (node (lf 7986798663) (lf 882798994848563212) (lf 7986798663) (lf 7986798663)) (lf 3260675)) (node (node (lf 1269903) (lf 1134990677302902808) (lf 1269903) (lf 1269903)) (node (lf 57729796874249) (lf 138554572243056) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175194319) (lf 882808892198191142) (lf 16175194319) (lf 16175194319)) (lf 3522871)))) (node (node (node (node (lf 548875) (lf 3260743) (lf 548875) (lf 548875)) (node (lf 12953329817) (lf 8855301930079440338968) (lf 12953329817) (lf 12953329817)) (node (lf 6241738765) (lf 107764958461964) (lf 6241738765) (lf 6241738765)) (node (lf 132507192107217) (lf 990885382684278826) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1155085) (lf 3309941) (lf 1155085) (lf 1155085)) (node (lf 1071961176664227982) (lf 954858784151683112) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929206032956583854226) (lf 990896933999181884) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 113643749955258445950943288) (lf 882806693980209202) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1220629) (lf 927848737836482614) (lf 1220629) (lf 1220629)) (node (lf 35737953558569) (lf 954858784151896110) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956382669815962) (lf 828737101985349640) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056891) (lf 1044946177378549834) (lf 1056891) (lf 1056891))) (node (node (lf 8043618171440365453450) (lf 7084369458605781860368) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581247) (lf 8855392024062220468288) (lf 1581247) (lf 1581247)) (node (lf 108807751488355205487820872) (lf 945863683283238924) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3195157))) (node (node (node (lf 4765048839) (lf 3490127) (lf 4765048839) (lf 4765048839)) (node (lf 126455515504774) (lf 9150666008041444212760) (lf 126455515504774) (lf 126455515504774)) (node (lf 114912858267791) (lf 122608701194278) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577896691) (lf 8560226092389193351210) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745239183) (lf 3539325) (lf 11745239183) (lf 11745239183)) (node (lf 11289920815357227327522) (lf 102259413696552) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 14832804037) (lf 122609640964178) (lf 14832804037) (lf 14832804037)) (node (lf 16712016057) (lf 882808893406150712) (lf 16712016057) (lf 16712016057))) (node (node (lf 954848893111279762) (lf 963883583041880142) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16711688377) (lf 9150422830154240180278) (lf 16711688377) (lf 16711688377)) (node (lf 121510666338460) (lf 7305739390291907379208) (lf 121510666338460) (lf 121510666338460)) (node (lf 2056431) (lf 1099008064604766316) (lf 2056431) (lf 2056431))) (node (node (lf 121506840682645) (lf 1134986279256653840) (lf 121506840682645) (lf 121506840682645)) (node (lf 581699) (lf 14362001480) (lf 581699) (lf 581699)) (node (lf 16846266603) (lf 882806691966943252) (lf 16846266603) (lf 16846266603)) (lf 3162407))) (node (node (node (lf 22541129293829) (lf 3490139) (lf 22541129293829) (lf 22541129293829)) (node (lf 10994520702000933650442) (lf 9297942725255005323292) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7583965257) (lf 105015977410608) (lf 7583965257) (lf 7583965257)) (node (lf 13724918087124272316500) (lf 1044936275599491120) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 82209907429028706310520840) (lf 107212584583192) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 1466517) (lf 136347495497768) (lf 1466517) (lf 1466517)) (node (lf 16577650887) (lf 1099000918181838922) (lf 16577650887) (lf 16577650887)) (node (lf 2072701) (lf 8117504242315940200504) (lf 2072701) (lf 2072701))) (node (node (lf 13745439023113) (lf 16107724912) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150620029098) (lf 117659958689846) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892547) (lf 1098986070345678856) (lf 1892547) (lf 1892547)) (lf 17249050873)) (node (node (lf 221207) (lf 9297861658262689251352) (lf 221207) (lf 221207)) (node (lf 127008023109831) (lf 138552693194836) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980484331) (lf 9002776811174164250662) (lf 16980484331) (lf 16980484331)) (lf 3211569))) (node (node (node (lf 2885787659) (lf 3178861) (lf 2885787659) (lf 2885787659)) (node (lf 1548429) (lf 1080949679992668188) (lf 1548429) (lf 1548429)) (node (lf 102158438002440724053245970) (lf 122608701292594) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986667575) (lf 127556503011376) (lf 7986667575) (lf 7986667575))) (node (node (lf 936836693155217544) (lf 1135014318951071772) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 65424633258023) (lf 1135039055815114792) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357961242) (lf 6936642379230459625480) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067180221) (lf 1098986073835339836) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12416393353) (lf 8855139796094808195088) (lf 12416393353) (lf 12416393353)) (node (lf 16980091067) (lf 116560715481146) (lf 16980091067) (lf 16980091067)) (node (lf 15638257863) (lf 990868890009862156) (lf 15638257863) (lf 15638257863)) (lf 3326211)) (node (node (lf 1564823) (lf 8855220865286147522584) (lf 1564823) (lf 1564823)) (node (lf 1477237857751474184) (lf 105015709261880) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 16040911055) (lf 8560136018197622521894) (lf 16040911055) (lf 16040911055)) (lf 3506491)))) (node (node (node (node (lf 1597575) (lf 3424585) (lf 1597575) (lf 1597575)) (node (lf 352291) (lf 10201137176) (lf 352291) (lf 352291)) (node (lf 7315529741) (lf 1004423672578670604) (lf 7315529741) (lf 7315529741)) (node (lf 141303419347153) (lf 882806693443338282) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 86321394720907) (lf 3424633) (lf 86321394720907) (lf 86321394720907)) (node (lf 62125695688745) (lf 1116988373152940072) (lf 62125695688745) (lf 62125695688745)) (node (lf 51132995624981) (lf 1099000917242314812) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872528070710125199416) (lf 909834888814346290) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10182981044251920580612) (lf 1116999922186387510) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524279136297) (lf 116559910174766) (lf 66524279136297) (lf 66524279136297)) (node (lf 6241869853) (lf 909801896485978120) (lf 6241869853) (lf 6241869853)) (node (lf 1007735) (lf 1044949475913433168) (lf 1007735) (lf 1007735))) (node (node (lf 33537319477269) (lf 7084387473004291375120) (lf 33537319477269) (lf 33537319477269)) (node (lf 1581121) (lf 9298140903429819285568) (lf 1581121) (lf 1581121)) (node (lf 136905372803303) (lf 1098986070614114316) (lf 136905372803303) (lf 136905372803303)) (lf 3326229))) (node (node (node (lf 13355786375) (lf 3244369) (lf 13355786375) (lf 13355786375)) (node (lf 26940786663433) (lf 837755296490520604) (lf 26940786663433) (lf 26940786663433)) (node (lf 131405532684431) (lf 860285396771553322) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880275) (lf 846774590507466800) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222791) (lf 3473791) (lf 11745222791) (lf 11745222791)) (node (lf 12282388627) (lf 105557948629032) (lf 12282388627) (lf 12282388627)) (node (lf 14295802005) (lf 127556503011423) (lf 14295802005) (lf 14295802005)) (node (lf 8389615675) (lf 9002857885863061717048) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838921751) (lf 1117005970372755534) (lf 5838921751) (lf 5838921751)) (node (lf 1531963) (lf 7822284278442500816950) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 882808890184925192) (lf 1826911) (lf 1826911)) (node (lf 2023647) (lf 8560280156475442823248) (lf 2023647) (lf 2023647))) (node (node (lf 121506572181645) (lf 117657408552976) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630403) (lf 16912449608) (lf 1630403) (lf 1630403)) (node (lf 16040943787) (lf 891820488291565588) (lf 16040943787) (lf 16040943787)) (lf 3326247))) (node (node (node (lf 40134926082057) (lf 3318163) (lf 40134926082057) (lf 40134926082057)) (node (lf 12550791339) (lf 837755297430192156) (lf 12550791339) (lf 12550791339)) (node (lf 12396716465226540187664) (lf 122609103093808) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16712114419) (lf 891816085010481200) (lf 16712114419) (lf 16712114419))) (node (node (lf 79724190736521) (lf 107212584845336) (lf 79724190736521) (lf 79724190736521)) (node (lf 16443220153) (lf 1117005965339246632) (lf 16443220153) (lf 16443220153)) (node (lf 9076798001593970114710) (lf 1062970465587028060) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366109) (lf 8707854095871248138296) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10330428900450345598996) (lf 6420151563962208682000) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35738222026781) (lf 138550679928886) (lf 35738222026781) (lf 35738222026781)) (node (lf 133056612319426) (lf 8560280116893024223240) (lf 133056612319426) (lf 133056612319426)) (lf 17249018049)) (node (node (lf 778263) (lf 864774695634141208) (lf 778263) (lf 778263)) (node (lf 1035945575865442498) (lf 136353804124246) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584211051) (lf 891803990382477350) (lf 7584211051) (lf 7584211051)) (lf 3195187))) (node (node (node (lf 5033385995) (lf 3342701) (lf 5033385995) (lf 5033385995)) (node (lf 129754989936780) (lf 116558702215196) (lf 129754989936780) (lf 129754989936780)) (node (lf 133605092925651) (lf 107764488331320) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712130743) (lf 990902974870536240) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570207763) (lf 13086818344) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 7822239238048180518958) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439131) (lf 8559955857719852957704) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224653533) (lf 8560280145480326545468) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6107144219) (lf 864770297587630096) (lf 6107144219) (lf 6107144219)) (node (lf 16980123837) (lf 136351925076026) (lf 16980123837) (lf 16980123837)) (node (lf 16577781959) (lf 882806691430072332) (lf 16577781959) (lf 16577781959)) (lf 3227913)) (node (node (lf 8191210140627507527822) (lf 819738699897421848) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99740291233317385788735498) (lf 747672311309844488) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 945863685028069414) (lf 1974385) (lf 1974385)) (lf 3326269)))) (node (node (node (node (lf 106662426919046) (lf 3162443) (lf 106662426919046) (lf 106662426919046)) (node (lf 88859811084653856798556166) (lf 113259898847256) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535523139655) (lf 107762072412180) (lf 44535523139655) (lf 44535523139655)) (node (lf 1085498367919587536) (lf 891820489767960618) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 85771571798154) (lf 3539321) (lf 85771571798154) (lf 85771571798154)) (node (lf 35737416572945) (lf 927841584031383592) (lf 35737416572945) (lf 35737416572945)) (node (lf 14295916741) (lf 111063829307466) (lf 14295916741) (lf 14295916741)) (node (lf 136905775456441) (lf 1044942877635706930) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10268876947) (lf 13087801408) (lf 10268876947) (lf 10268876947)) (node (lf 66524816023577) (lf 9298140893534214635566) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718556701) (lf 1044909887320358920) (lf 68725718556701) (lf 68725718556701)) (node (lf 974943) (lf 1044950575425060946) (lf 974943) (lf 974943))) (node (node (lf 51131384569869) (lf 9297996761853464100880) (lf 51131384569869) (lf 51131384569869)) (node (lf 96718788228421268288241696) (lf 9150666030031676768320) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16644907238) (lf 882798995385434132) (lf 16644907238) (lf 16644907238)) (lf 3522841))) (node (node (node (lf 13355901063) (lf 3293523) (lf 13355901063) (lf 13355901063)) (node (lf 57727112241161) (lf 1080949679992406044) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092566125265038) (lf 107763548807210) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16309182643) (lf 1098976173398310960) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187857) (lf 107212047712272) (lf 1187857) (lf 1187857)) (node (lf 16308920467) (lf 981890277923356712) (lf 16308920467) (lf 16308920467)) (node (lf 134705007206549) (lf 129755526299743) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980599003) (lf 945863686236028984) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429659287) (lf 1135023667417153620) (lf 14429659287) (lf 14429659287)) (node (lf 32439015923739) (lf 9298023804341949300790) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827035) (lf 9002857859474782650376) (lf 1827035) (lf 1827035)) (node (lf 9445859000902036996286) (lf 9003056064037875679324) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8117288054694580748428) (lf 138548129792016) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14228693186) (lf 131955220676686) (lf 14228693186) (lf 14228693186)) (node (lf 9224444023324234301610) (lf 990899680093896724) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195179))) (node (node (node (lf 79791760605869319544422404) (lf 3228003) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15772115115) (lf 864776895194464284) (lf 15772115115) (lf 15772115115)) (node (lf 131955422773392) (lf 127556167467056) (lf 131955422773392) (lf 131955422773392)) (node (lf 139104933028053) (lf 1044938474622779440) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 114908697043081) (lf 1080971123154092056) (lf 114908697043081) (lf 114908697043081)) (node (lf 2007229) (lf 14362001448) (lf 2007229) (lf 2007229)) (node (lf 16711852185) (lf 5460866824533992112136) (lf 16711852185) (lf 16711852185)) (node (lf 114852675792889672658419772) (lf 9003074058645175894072) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10268893321) (lf 9150269686876188377104) (lf 10268893321) (lf 10268893321)) (node (lf 1423205656265465914) (lf 105565599039546) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1892455) (lf 882786900220477452) (lf 1892455) (lf 1892455)) (lf 3187075)) (node (node (lf 1319055) (lf 963853888912687128) (lf 1319055) (lf 1319055)) (node (lf 8486466157489704943750) (lf 138553095848026) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960495) (lf 6936804525309719674918) (lf 7449960495) (lf 7449960495)) (lf 3326259))) (node (node (node (lf 11476770955) (lf 3441009) (lf 11476770955) (lf 11476770955)) (node (lf 61026184060971) (lf 136349911810076) (lf 61026184060971) (lf 61026184060971)) (node (lf 133604958691475) (lf 990893079467360312) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577781943) (lf 1098992666072973360) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 131954482479144) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 7822257252446690033710) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855819) (lf 882796795556839432) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104664395965) (lf 936857587298205766) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10537361547) (lf 1080943082922639376) (lf 10537361547) (lf 10537361547)) (node (lf 1548445) (lf 954868679756546112) (lf 1548445) (lf 1548445)) (node (lf 1908841) (lf 882808890453360652) (lf 1908841) (lf 1908841)) (lf 3178765)) (node (node (lf 4362346525) (lf 9150404799263056248856) (lf 4362346525) (lf 4362346525)) (node (lf 981897982089117834) (lf 107764958429192) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129722499121) (lf 1098986072358944806) (lf 62129722499121) (lf 62129722499121)) (lf 3440961))))) (node (node (node (node (node (lf 90119) (lf 3162439) (lf 90119) (lf 90119)) (node (lf 10805813393) (lf 864774696171208728) (lf 10805813393) (lf 10805813393)) (node (lf 7315529803) (lf 1004403881369075724) (lf 7315529803) (lf 7315529803)) (node (lf 111225898279995991730552880) (lf 828755793683021866) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 13624369291) (lf 3178869) (lf 13624369291) (lf 13624369291)) (node (lf 855780147877691534) (lf 837765192095219752) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206034056162730178) (lf 107764756766780) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 66528440393785) (lf 1062970465587003440) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14161240211) (lf 1080971124630487086) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 7822284274044454305838) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191345281055680184474) (lf 765686706665242632) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513899808129212) (lf 1098987173883838534) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12550627467) (lf 95667175669776) (lf 12550627467) (lf 12550627467)) (node (lf 516155) (lf 113262583201856) (lf 516155) (lf 516155)) (node (lf 66528037642281) (lf 891820487754694668) (lf 66528037642281) (lf 66528037642281)) (lf 3490065))) (node (node (node (lf 2617319431) (lf 3359055) (lf 2617319431) (lf 2617319431)) (node (lf 127005875298439) (lf 131951596797976) (lf 127005875298439) (lf 127005875298439)) (node (lf 131405666967755) (lf 1062972117538930708) (lf 131405666967755) (lf 131405666967755)) (node (lf 7852679251) (lf 1044942877098836010) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301985295) (lf 3416479) (lf 5301985295) (lf 5301985295)) (node (lf 11216124826914795094032) (lf 1116992771199516712) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 134704470319301) (lf 114362363404368) (lf 134704470319301) (lf 134704470319301)) (node (lf 17249018089) (lf 8560280139982768406578) (lf 17249018089) (lf 17249018089))) (node (node (lf 117108525703317) (lf 1597512) (lf 117108525703317) (lf 117108525703317)) (node (lf 16711622839) (lf 9298239972726016966702) (lf 16711622839) (lf 16711622839)) (node (lf 139103053766813) (lf 8707664918298619166728) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105567) (lf 1098999268511744092) (lf 2105567) (lf 2105567))) (node (node (lf 103914386186381) (lf 9150449830861283524624) (lf 103914386186381) (lf 103914386186381)) (node (lf 9445602264933595545760) (lf 14227767368) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315742763) (lf 1062930883168043028) (lf 7315742763) (lf 7315742763)) (lf 3440927))) (node (node (node (lf 40133315338247) (lf 3490135) (lf 40133315338247) (lf 40133315338247)) (node (lf 10920940892388331929608) (lf 7822203199355556839452) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 5436465169) (lf 1098971775352168490) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867093) (lf 936849882931986480) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 26940249612297) (lf 963877532305375248) (lf 26940249612297) (lf 26940249612297)) (node (lf 16443187379) (lf 116553870278696) (lf 16443187379) (lf 16443187379)) (node (lf 14430134471) (lf 1004423676739420234) (lf 14430134471) (lf 14430134471)) (node (lf 16846250171) (lf 7674737348549831868472) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429905047) (lf 14631329882) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109979) (lf 113261912113206) (lf 138001260109979) (lf 138001260109979)) (node (lf 106994141370981130044981282) (lf 990899679288590344) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 8658034801)) (node (node (lf 270359) (lf 7084252369413516525592) (lf 270359) (lf 270359)) (node (lf 98531217785703672605851654) (lf 9150566961834990714964) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429788193594314408036) (lf 8117504222524730900500) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3359023))) (node (node (node (lf 10201669766) (lf 3211625) (lf 10201669766) (lf 10201669766)) (node (lf 1941675) (lf 9298023790048298139676) (lf 1941675) (lf 1941675)) (node (lf 50033618231379) (lf 860290894866645042) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023543) (lf 114362363281456) (lf 2023543) (lf 2023543))) (node (node (lf 936828446616682632) (lf 981891931620196380) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339772796967) (lf 16643981352) (lf 31339772796967) (lf 31339772796967)) (node (lf 16644735128) (lf 8117197971152999383048) (lf 16644735128) (lf 16644735128)) (node (lf 139105067245805) (lf 990899682778251324) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12416393365) (lf 7084252365015470014480) (lf 12416393365) (lf 12416393365)) (node (lf 12685107357) (lf 1080966172667084858) (lf 12685107357) (lf 12685107357)) (node (lf 6912794663) (lf 828739301008605196) (lf 6912794663) (lf 6912794663)) (lf 3285391)) (node (node (lf 1564827) (lf 7084333434206809341976) (lf 1564827) (lf 1564827)) (node (lf 1477237857751474246) (lf 138555109113976) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 16175194287) (lf 7305757421183091310630) (lf 16175194287) (lf 16175194287)) (lf 3326265)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953329809) (lf 9150449835259330035736) (lf 12953329809) (lf 12953329809)) (node (lf 7315480589) (lf 107761535541260) (lf 7315480589) (lf 7315480589)) (node (lf 132507192074449) (lf 1062942977795948586) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1946296333) (lf 3252619) (lf 1946296333) (lf 1946296333)) (node (lf 8781505959233624260750) (lf 963865983540641832) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206034056095482002) (lf 990895278490615868) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259515448) (lf 882808893003497522) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 46731190542357) (lf 981891933365026870) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953558553) (lf 11677532206) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 846751500763267080) (lf 1810525) (lf 1810525)) (node (lf 1056887) (lf 1062960575888064586) (lf 1056887) (lf 1056887))) (node (node (lf 1286173) (lf 100065222246416) (lf 1286173) (lf 1286173)) (node (lf 1564859) (lf 9150539929242110165056) (lf 1564859) (lf 1564859)) (node (lf 108807751488355205487820840) (lf 990899679557025804) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3227925))) (node (node (node (lf 9597689991) (lf 3539279) (lf 9597689991) (lf 9597689991)) (node (lf 126456052375686) (lf 9298239960631389061144) (lf 126456052375686) (lf 126456052375686)) (node (lf 131405532717255) (lf 990883183862710310) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846332147) (lf 8707800044979138199594) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892722831) (lf 3359103) (lf 13892722831) (lf 13892722831)) (node (lf 11289920813158002606098) (lf 12482723880) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16443482325) (lf 120959433171036) (lf 16443482325) (lf 16443482325)) (node (lf 9445854497302812360888) (lf 8117414170323392626744) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1237015) (lf 981897981551394894) (lf 1237015) (lf 1237015)) (node (lf 16711622809) (lf 9297996782744185028662) (lf 16711622809) (lf 16711622809)) (node (lf 1135028616763703452) (lf 7674674271766769500168) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2056415) (lf 7674755370644922777670) (lf 2056415) (lf 2056415))) (node (node (lf 103914654638221) (lf 113259361976336) (lf 103914654638221) (lf 103914654638221)) (node (lf 614467) (lf 14630469704) (lf 614467) (lf 614467)) (node (lf 15906726091) (lf 882808890990231572) (lf 15906726091) (lf 15906726091)) (lf 3211559))) (node (node (node (lf 22541666230281) (lf 3178845) (lf 22541666230281) (lf 22541666230281)) (node (lf 10994736881380318601250) (lf 7084369465202851627036) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 5436416017) (lf 13154902064) (lf 5436416017) (lf 5436416017)) (node (lf 13724936101522781798484) (lf 1062950674377408560) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 82209907429036952849072140) (lf 878297595049787416) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 2007219) (lf 138546787188776) (lf 2007219) (lf 2007219)) (node (lf 14430036119) (lf 990906273606893648) (lf 14430036119) (lf 14430036119)) (node (lf 68727732084845) (lf 8560226100085774745656) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 18143619751945) (lf 16644595832) (lf 18143619751945) (lf 18143619751945)) (node (lf 9224227824150620029082) (lf 119858981978166) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990891) (lf 8560181037701221892104) (lf 1990891) (lf 1990891)) (lf 17249050865)) (node (node (lf 221199) (lf 783709901133512728) (lf 221199) (lf 221199)) (node (lf 118211393151111) (lf 9150666041026793046100) (lf 118211393151111) (lf 118211393151111)) (node (lf 16980517101) (lf 828753594659766310) (lf 16980517101) (lf 16980517101)) (lf 3244337))) (node (node (node (lf 5033271307) (lf 3195245) (lf 5033271307) (lf 5033271307)) (node (lf 1941693) (lf 1134992876326420508) (lf 1941693) (lf 1941693)) (node (lf 102158438020455122562727954) (lf 1044932977064927282) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130803) (lf 129755526299696) (lf 16712130803) (lf 16712130803))) (node (node (lf 1204243) (lf 107214061027368) (lf 1204243) (lf 1204243)) (node (lf 93694038668630720082395158) (lf 1135043453861691432) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104576584825608357357895706) (lf 882786899952041992) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067049149) (lf 8117459208518689669180) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6789122479188201341064) (lf 9297861653864642740240) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 139100906021021) (lf 117660227125306) (lf 139100906021021) (lf 139100906021021)) (node (lf 15638257831) (lf 1062926485121531916) (lf 15638257831) (lf 15638257831)) (lf 3350935)) (node (node (lf 1826967) (lf 9297942723055982067736) (lf 1826967) (lf 1826967)) (node (lf 6107553867) (lf 105015977697340) (lf 6107553867) (lf 6107553867)) (node (lf 16040911023) (lf 891820489499525158) (lf 16040911023) (lf 16040911023)) (lf 3178813)))) (node (node (node (node (lf 1204363) (lf 3457353) (lf 1204363) (lf 1204363)) (node (lf 417827) (lf 1080947480969412632) (lf 417827) (lf 417827)) (node (lf 7315628045) (lf 1062972117002059788) (lf 7315628045) (lf 7315628045)) (node (lf 141303419314385) (lf 882808892466626602) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 9731940491) (lf 3449251) (lf 9731940491) (lf 9731940491)) (node (lf 35737416622097) (lf 1135002771930857512) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327135158293) (lf 108864806051910) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554793) (lf 936856486578618418) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10182981046450943836164) (lf 1135014320695902262) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524279136281) (lf 8855392014166615818286) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605853) (lf 936823494652854280) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007727) (lf 1062963874422947920) (lf 1007727) (lf 1007727))) (node (node (lf 33537050976269) (lf 837748700360425488) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222010417) (lf 131954281152576) (lf 35738222010417) (lf 35738222010417)) (node (lf 136355549880550) (lf 8707800028486463782924) (lf 136355549880550) (lf 136355549880550)) (lf 3375385))) (node (node (node (lf 11208351879) (lf 3162451) (lf 11208351879) (lf 11208351879)) (node (lf 57727649128487) (lf 864776894657396764) (lf 57727649128487) (lf 57727649128487)) (node (lf 8781650092566125297862) (lf 860288695306485802) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577880243) (lf 107764085309488) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706439) (lf 3506559) (lf 13892706439) (lf 13892706439)) (node (lf 16308953267) (lf 927847081589604392) (lf 16308953267) (lf 16308953267)) (node (lf 16443416725) (lf 127558315704424) (lf 16443416725) (lf 16443416725)) (node (lf 8255135803) (lf 891820490707484728) (lf 8255135803) (lf 8255135803))) (node (node (lf 10268893331) (lf 963886881576763476) (lf 10268893331) (lf 10268893331)) (node (lf 33539064487979) (lf 7896071254737473241142) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 7674692286165279014920) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 9003002014245277368400) (lf 2023615) (lf 2023615))) (node (node (lf 121508719730837) (lf 119856431841296) (lf 121508719730837) (lf 121508719730837)) (node (lf 1663171) (lf 116562057658446) (lf 1663171) (lf 1663171)) (node (lf 16846250187) (lf 909834886801080340) (lf 16846250187) (lf 16846250187)) (lf 3424553))) (node (node (node (lf 79790579942186610048679940) (lf 3514795) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11745452171) (lf 102265050841116) (lf 11745452171) (lf 11745452171)) (node (lf 132505178595473) (lf 114355585286192) (lf 132505178595473) (lf 132505178595473)) (node (lf 139104664576213) (lf 936852081955274800) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 114908697059469) (lf 927848735823216664) (lf 114908697059469) (lf 114908697059469)) (node (lf 1515669) (lf 14227767336) (lf 1515669) (lf 1515669)) (node (lf 16711868629) (lf 1062972122370768988) (lf 16711868629) (lf 16711868629)) (node (lf 68727329366077) (lf 9003002001051137835064) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10330428900450345598984) (lf 7084234350616960499728) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723839311931) (lf 9150666024534118629430) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315726437) (lf 8707854069482969071624) (lf 7315726437) (lf 7315726437)) (lf 17248952513)) (node (node (lf 86441664369572614215221262) (lf 83567715876888) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 963883583311200390) (lf 138552827412566) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584211047) (lf 936839987327270950) (lf 7584211047) (lf 7584211047)) (lf 3227955))) (node (node (node (lf 5033517067) (lf 3285391) (lf 5033517067) (lf 5033517067)) (node (lf 1433647) (lf 117658213859356) (lf 1433647) (lf 1433647)) (node (lf 118211795902611) (lf 122608701341752) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880279) (lf 1098989367538040880) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570453523) (lf 113262784528424) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957911) (lf 100067235512366) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139083) (lf 747672308155727880) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224522429) (lf 8707854098070271393852) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3959644179) (lf 79169669365776) (lf 3959644179) (lf 3959644179)) (node (lf 12953559197) (lf 138550948364346) (lf 12953559197) (lf 12953559197)) (node (lf 16577781927) (lf 7674674273965792755724) (lf 16577781927) (lf 16577781927)) (lf 3260681)) (node (node (lf 1318945) (lf 7822239225953552613400) (lf 1318945) (lf 1318945)) (node (lf 129207314800843) (lf 765686709819359240) (lf 129207314800843) (lf 129207314800843)) (node (lf 70926084186217) (lf 990899681301856294) (lf 70926084186217) (lf 70926084186217)) (lf 3350935)))) (node (node (node (node (lf 872488965) (lf 3244363) (lf 872488965) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 116558433779736) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535523106831) (lf 122608701046804) (lf 44535523106831) (lf 44535523106831)) (node (lf 1153054011731837136) (lf 909834888277475370) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (node (lf 62126769446953) (lf 954863182198259752) (lf 62126769446953) (lf 62126769446953)) (node (lf 16443416787) (lf 111063828521034) (lf 16443416787) (lf 16443416787)) (node (lf 16712130745) (lf 1062957276145221682) (lf 16712130745) (lf 16712130745))) (node (node (lf 117108257235091) (lf 1080971125838446656) (lf 117108257235091) (lf 117108257235091)) (node (lf 66524279021593) (lf 131953073193006) (lf 66524279021593) (lf 66524279021593)) (node (lf 8389369885) (lf 1062924286098276360) (lf 8389369885) (lf 8389369885)) (node (lf 115457138689183988937637950) (lf 1062964973934575698) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663781805736280084) (lf 864770298124697616) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96718788228421268288176160) (lf 9298239982621621616704) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16644964585) (lf 846758097833033748) (lf 16644964585) (lf 16644964585)) (lf 3375389))) (node (node (node (lf 13356032135) (lf 3342675) (lf 13356032135) (lf 13356032135)) (node (lf 31339370061833) (lf 1116978477548240924) (lf 31339370061833) (lf 31339370061833)) (node (lf 8781650092016033906830) (lf 122608701227050) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 846777889042399280) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 26939175854089) (lf 878297594512916496) (lf 26939175854089) (lf 26939175854089)) (node (lf 133602945163411) (lf 12885426216) (lf 133602945163411) (lf 133602945163411)) (node (lf 9003002017000365523092) (lf 129757338959980) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980598971) (lf 990899682509815864) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159251) (lf 981902379597906006) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 954863182198407222) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827031) (lf 891820487486259208) (lf 1827031) (lf 1827031)) (node (lf 2105473) (lf 9003074078436385194076) (lf 2105473) (lf 2105473))) (node (node (lf 8117414157133615939732) (lf 9150666003643397701648) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630279) (lf 136353267253326) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 1044942875622440980) (lf 1941613) (lf 1941613)) (lf 3244331))) (node (node (node (lf 84122371432583) (lf 3260771) (lf 84122371432583) (lf 84122371432583)) (node (lf 129204361715851) (lf 8043645193033766928412) (lf 129204361715851) (lf 129204361715851)) (node (lf 131955422773392) (lf 129757338239024) (lf 131955422773392) (lf 131955422773392)) (node (lf 16980582645) (lf 1062952873400696880) (lf 16980582645) (lf 16980582645))) (node (node (lf 114909770817677) (lf 107212853018652) (lf 114909770817677) (lf 114909770817677)) (node (lf 16443220117) (lf 1080981565829988392) (lf 16443220117) (lf 16443220117)) (node (lf 16644751572) (lf 6124949611188743929864) (lf 16644751572) (lf 16644751572)) (node (lf 114852675792889672658288700) (lf 891820490975920188) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12416393367) (lf 9297843639466133225488) (lf 12416393367) (lf 12416393367)) (node (lf 1423205656064114716) (lf 8855301948771138011194) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7986815079) (lf 7674512144379207122956) (lf 7986815079) (lf 7986815079)) (lf 3195139)) (node (node (lf 1564833) (lf 10200875032) (lf 1564833) (lf 1564833)) (node (lf 57729796874311) (lf 9298239996915272777818) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449731119) (lf 882806693174902822) (lf 7449731119) (lf 7449731119)) (lf 3359031))) (node (node (node (lf 13624254603) (lf 3457393) (lf 13624254603) (lf 13624254603)) (node (lf 61026184060967) (lf 138548935098396) (lf 61026184060967) (lf 61026184060967)) (node (lf 133605361377491) (lf 1044940129259290680) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577650871) (lf 1044950569250865200) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161191059) (lf 878301994572759086) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418983) (lf 102266258800686) (lf 135801968418983) (lf 135801968418983)) (node (lf 120410684874907) (lf 8117315064743311228936) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104127525053) (lf 945864786552963142) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12550643867) (lf 1116971880478474256) (lf 12550643867) (lf 12550643867)) (node (lf 2072765) (lf 12885491776) (lf 2072765) (lf 2072765)) (node (lf 66528037642343) (lf 7674692288364302270476) (lf 66528037642343) (lf 66528037642343)) (lf 3195149)) (node (node (lf 2214797329) (lf 9297978751853001097240) (lf 2214797329) (lf 2214797329)) (node (lf 1053955576127045770) (lf 107761267105800) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129454063665) (lf 8560181054193896308774) (lf 62129454063665) (lf 62129454063665)) (lf 3473729))))))
set_option maxRecDepth 524288 in
private def p36258 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dfe1c78f7e9ebf149c7af428987260a22147c393051d10fe2a0843e8a0b14f42824403876e100a1fec3b707f90fee1db83fa8873150421c44378a8210da21ec54108790c0e1c88302860f0e44183430987220c22243c3b9090d0d361c7834c86970e3c1a5448f8772123a244c3b909110f6e1da83da89ab14fc26a430187220c02182c39106090f661da83d887ab0ed41ea43d7876a0f5a1ffc3b707fd10061db8400891b0ee424643a5871a0e921d3c38d074d0e8e1c683a28a1b14f428645098a7a1422283c53d0a0d142e29e850a9eab0edc7aa43dd876a0f726d2c3291b4940961dc90249fd708247f54f9f87223e7a833c0f3055e3f8408b506581d600dc1164799912e1e62145c229045e15cc1455063850e02d405680608f6f225c3db484790ae211a3f0c8970fc1418672786d71ca1417e2f3861aa0bb013c686505b841603aa82cc04f1a1d37d66fa8dfca0af08241d45055841a0ea2829c7931119414601b904b0459413e2bb856f0d5d17262e48554a09b06247c543dd807e15e41ee504b816a02c400e50498a9a00541164da5872219d409d83049adb369472d81971ad9405e824901713ae0c3c54d50178632405a824ca0716620c4c55a448b8772122a6facdf5092e366a823c393015a3e32822c4971e35410e24b8f1ca083062405481f48f4720143d1503f841605ba81ec6bf069940ee29f84dea07315bc2ce4cf58bc617842aa49f3872204ec1804895912e22524e8c9f319ea275418889d099eb0c7418b8a9893e70c7c18a831b13e533ce04d81c299cf34ec674819719e92cee59d8ce70336067466e4ce799e6065c6734ced8ade166259dcced19c6066469c448b8c7a122a4fecb3b13f940de0be8099037540d63a785cf0e05122e084848aa067153400a822e869f0e3c1a7503183b2078c0b74ceb806601823e2c7f70f892cee59d8319061e2a9a59dcac306262cea66fccfb19d6065c66f4a0f83c207bc0b749fd93fa278c1868a0ea05f03fc246502d802a0182815d023204d40a629f84e2a04f00cc11750258a7a14fc24350238aee15cc39e502184aa0d32157c217055d407e102816ea03b1afc1a74fb58e9e3ed280dc751074d40661dc848aa02f27d41868a06a02b17342aa50138ac200a42c9805d202321ac3bcc8550ef1403e0b28066a01b0c1c09d814300cd402e1da856d07b140262b7822aa00f0e341068375074d0d461c78350a00b0e3c35f8350a007081c04d80e8851b0e4c1465001871a08241d14fff842a01b41264ffd85123fee2f785eb0aa93fe610a806d04a53fde6c78d93081636226b3c41308123c2a670cce11a1a030c6b34ce1818a03246704ff5881a3c927f9c21500ee094a3c9c8550f251e563fb87949fe315242a586ca9ebb15e47ae4fef8ea21c1a7f6c0ad01d13fae1bd8fe98ea20ea27f3c74507393f9610783a88e17026c04c870b006e00727f1cd6b04da394a7f0c0ed0f153f7e7e8874d0e791a7634e86a90e791f4e03b825081db227c3e940e781da07740734fdd841602bc0724fdb8aaa194c2e84fd98212123a178c38905e13f5e00f8d8a857f00747b182bf06093f5603f83fc9fa706040be83fc8f8f22c43e34fd18d761ae42aa4fcf815a03aa7e6c07f07fd3f1678b8fc51e113f2e2db83fb0d8215521d5c38d07553f2635e85270e0d3f1e0ba84ee9f8b103c6c5443b8a8202e421d4fc380fe10027e0c5271f7f0e0c3844fbd8b6e15527ddcf17082e362a7dcc0ad01cd3ede1c786c71f6b178439e4fb38a7a0e3c364873c9f63197438241c5815a083c07141c3838607640e24faf810a15342a482611f5b060c00e477391421dca7d5c0dd00c93ea62f3861e9f4f1afc39e4fa58e9e1c027d1c6d50932193a438c88f10e13e8636b864e8ecf1d9c445864e9f3f19fc0a383049f3b17d422e43bb80320eea7cdc16102b207d27ccc6110c161cf27cbc49701ea045a3c8c8770f213e5609986691f27055c3498f918f36215c44d4f8f8bca187a7c6c5e705193e2e35e85089f13165c7c3c69b1f0b1a9c39e4f81876e3e027c1c56f05f2188e01d822e8c3b187439286229f0316ec04483fe9ef73dec6b54f7f8d8e0d327bec0fb01f207d27bdc2711cdd10ee2f8843a9ef30e4c2f8828c9eef0e4c1454f418a8217c421f470b834606ac04c81f501f23d02384c7090e421c2a7a0c09d003a068c0d58f409eeb04ec192816e9ee7150421d47b5827207d23b7c76f0f6920763d9880f90aa203a403c89f10391d763ae88068f77227c3dd4f71881639aa7b7c13d03e91f9e3b787e690cf169c2d28e1e90771d9c41d48218ac20f1a3b0c76110cd1f663b387d890131d8440447af91421eba143c393050d1dae3b588209edb12d41dec3b307791eb644f87ac9ed70ecc1dd4f698fae1efe44787be9ecf158c2c94f658282051400e4f63828604fc00e4f618a7a02bc055801d08f6142428385b707fd04e609c813700390ea61c683a89ebf1af40c085089ebb00fc1174f5b8fd222c4451439f870a0e7a76cc5ff0bfa3b627acc1db03c607027abcebf081a3ae27aac17d030210027a9ceb9081e3b0a7a8c3b707663b842078eea9e9f07740f281c09e9b1ca4390817f069d3be677c85fd0bf2397277cce5f0bfe3be27a5cf4717623d262278443135d3d1e226844517453d1639487271e8700dc7a0c03b03e9) (ReplayFast.packedGroup 6 0xeaa84dc359213545ee1b89106a27f0d6489f51798d261c6c30051779ec6007415a8304a2bb1c948ae41c584ca07128bac49f09a945ce18b81310cd60bca8b8c371074545be2c28ae4a2db05cc1ac86b52295457e0a384d4838b07148af80ad0e4a0a34019820f06e20e8c1958066a2d705ec0dd51699fee227c7854103820e040c0fa516788f614c28b2c47309c9458e21f8458a2c304ac0dd515f841e45761b883a8a2b700440334fe986ea3fa28acc17f06ce06ea8abc38f02fe07d28aac17f06a1454e36186c70aa945460289100a29f17c405c843ca29b0d043f5c7eb0ff543ee1b790faa2971fa41a0510582fe44128a4c0b504420a3208fc11f0039451e013821ea26f17c489b5145a0d211728a1c05102ad450635986e0a25744ac0cf513f8b86426a457c51f14f91f963f288aea27b412c146513b87720edc28351398ba6182289bc0b9051944d60bf81bea187430c415482f8f4e20ba899c18503e944c63908725225f142c896c1e51ee51e8e3d181a0a2571e843f6509b82e61ad484d81a0a2531e643d25127804e158c7f351258f461b7a891c2571eed44860f2850aa23f1d8442d50d586c64352834c0b920d144763b487c2a237079407551198b9e187a88bc0a901d1445610281c0a2270e7c888c1a1221f1e84400510d8b863eea885c74f0b9e3ea286ad0d904aa0ea40ec81dd21a9442639690a0a20f1d5c7f2510584aa4012868c17321a1440e0bd817d003943461ac90d0a20304c40ab4fe9841e3fa287fc84b105143f62c480531f6943ee0bf9004a1f31c8c3958706a1ef1d141ab90a8a1eb19dc39e50f387de43c62ef8420a1df18dc39e50ed841243ae3ab83a8a1d31c9414650d782fe435a873c03500c54396735840d1cc9438e2dc82609f77028c2ed8fbaa1c305cc1aa81a0a1bf0d6c3a2839ea1bb20541f550db81460a5c06750d984aa1c84392835103ca428286bc25521ab4284869c72d06a1434635a83409edf14fc7b750cf8e8a432a866c7570c41432e1cf90c98dc2431e44587faa18b046c00e50c390861312860c05101a1182604f81cf0c11427e3a5909ea17f07ac0b744ef8d6e0fbc27750bd84b216f285dc39d20e6055a85ccf63060d42de0538422a16b1b2428650b3812e0072858c135098942be10580e2a15b04ec18250ab852e028c854c39f20fa033a853c0ab01d542962ed8299213d428e05690a184aa3dda84fd081213b41d4302509b8dc21e8e3d188aca13305e42775097815a400a84ac13b060d424e019822ca12315bc116508f82da01a2846c5e5015e1884809843ca117060428550898af20f6a843c1750a2e1acc2775085840a049c0de508383161b242854711821e067a304c34104963dda301c6090e22180a840c1fd20ff1d2c1cf507d8f0e200283dc0ad1eed41e6056906aa0ef21fc303507590062212839c79b100141c61e083eaa0df3fd4032506d815a0954835c5e71eed41a62f88f76a083177c14050218ade409a809c56d0b393ed60688fb50c0d40363e287aa9ffb08241d54ff5805e00c40fa4fe78ed21ea27e5c20d07553f1e0eb88609f77033c3028fb58f1222127d8c5e50879018600880609f471acc42a4f618bca18824fec28d1f1a17bc2cc48b98bce0a2245bc0a91ec10afe1c882be916b0e4480648b387263ff2458c3e32025229e2ad8fa2914b3eec78948a18a7a410244fc40f1fe9225e35d8fb4911f0e4c810488193a227f242bc3851fcd1f4e2d487d290ab14dc7e34821875a2082426c3b71f9520163a68fb087430e141d0424f842a093a129c21504a5094610a825087eb0ebc1fa43c3875a0f0a1e4c3ad07910bce1c482f2843f084c10f421d84260872140c38b05010bbe1c482ee849b085412642b1842e0ac2156c21705590e761c2839c87370e141cd4399870a0e62236c3b108d90f161d683c4878f0eb41e343cb875a0f2a234c3b108d111c61d8847088d70ec423544ef8a6e13ba210c53b08411e9e40287a69007201440147e5900a1f923dcc8050f711e76402879c8f1320143c441d790ae075a3d0c8570f4120b642b882c9033215c426478790ae1e1a3fbc85710311e6e42b879a801f1fdc00747f58fee1fd23bdc7f70ef51f763fb87dc8ed321543b4485190aa214241ec855107921fe440887e902f220440b4843912e210a40ac8971029222e45388a49097229c42547eb914e1faa42fc8b110bd1db6458876c908322c442048279162209a3f4c8b10fd11f7e45887de90ef21dc44547f390ee1fca41ac88f1069207e447881e8fe3223c3f847cf911e1f3a3c0c88f0f0120ce45088328f9b22843e64859913e21623adc89f0eb520de44f88368e3f22d438f48af91721c7a431c8b30e3d218645b871e90bf22bc38f454790be151a42ec85d0a8d216e42d854690b321642a347ab90c6151a3d4c8610a8d075e3d481d68f4f1eac0eb47a58f4e075a3b6c7a503ad003e3b6800e8ed31da400747658eca003a3b1c763001d1d7e3af800e8eb71d6c00744bb89760ef219fc387067d0d061c3834089db14dc27644c38a72130a262c5390989108e29d842288df0ec4237504d8a7a413281ec38f20793e2e29e8f8aa0370e3480d501d871e4072817c3b9205d401e19590069fe716a47f94fd3876e3f4a7eac3b71fa93f6631e8fd89f870edc7e14fcd876e3f327c6c3931f19)) (q (ReplayFast.packedGroup 6 0x12f64178bc7097a1904258929ca5671bfc298527981ee0ac225ec82f178e49e425e92b2992b0b6c64a44bd897612f466252b385c2336a93cd279081e0ef465052a9831e14b293cc82f09622f1a938c4a524f144a629f816d09c92f1e4178c21011a07840f48bc70376307c2569271081e309a5e3cc1f0a7a12b4296482fa5664adc41784b5253920be95492b7178d1086417842082a744a40a94c65859a0b5c6324bc7996e14fc6508cc5178e1a0c34492bb18ed4a8e29f85410ac615841eecc2d07ba326a5e3ccc5254632b424984eb0e4e1cd45e382d70d5d2f1e29f853d178e04a427252bd8066019a954d2a9096a32c295dc16709c94ae605e8f9ca5530ef4658529d8e4e1cd494e92a8a56f0b8495952b58a7e059427052b3984a103461052b18a7a15047ea52af805a159c1e352ad8c4e414c7cb52ab81ba116a950c4ad25414aa629f84e0805700ac3ad52a790861e92952c31f1f294a8e2509278a5431cbc393853d0a5614b494fc1b90e054a760b386af20754a6e24e83bca53314fc2a0926ea52f18842e8527d8a7a49f225ec6f90a7a12f4295529583c207a429e852d24e206ea949c4a924f12c7614c8b1ca5230b6c383528f85c21c0a946c53d0a8202242dd8402a51700943ad528987021c0a943c8950d254a1629f853d24ed4a0e29f84e4a5030454829d0530c9d32de7b58cb6a0ef0e8483b87fea4ff09e410e527d8df214aa93cc53f0a7a49e293dc631204949e607f8488a4ef0ee47ec52758a7a1504939c5af07f549c629e86ff0a5549be01a83d6a4db1b240c58350a4d70d6c1ac8a00a1971d1435990caa1cb43946b55269841a0cc41d55089807e4222933c36920393e9e3a78fa69fc33f8415851e78486479a932c02d0439498e2cd859d0bca1a72930c6ad0b39497e0cb8f96a4bb1af4282525b8b5e0ffa92cc5490459495e2dd8400a4ab17d4231525389ce491c928c7530e79493e0b5815f03e9493629581810a65492e295853324930604286524789ce19cc27052458fca0bca921c57f0c9549062b083e300520f1a91fcfa1032e22343c98f96a47b1afc381523b8ede1eaa91cc67f22bd48de00883fe84b7096c0c3834aa46b087415387cf0f6148ce278902ea4630d64327522f90be2244349522d802e0982889c1fd2225477e8ef88608017002c158522b90062272914c87710e5489e15887dd0f55489607687eea447200c1d052218e920e8290fc54f0cc943de10190f6a43b1d6c3c552118466484290dc2c318e60b246068c8504ca30ec627920d872e164c1198393071a483290cc0170139485e2868530a42b0d645945213804e054402b4fa1892e189c7d0521184f20e5c152520f8d121932906c2791511482e212845ca40b1584902520980b640442c8520587be17fc2c851ef8d122bba8dac337236947862b08590985300cc8fc459398520e441c990090b25403630984628b273dac61491a117fa0e3c1c9839104561524114801104c2157401291e10b2632cc90291db192e31cc6348c3b075a0f8c16b82d905a6085c60d8cc1190a03cc314833713a20ac464e91ef0fb5332640787a88ecf1d9c40649d18b5240347f94593996646845fe824523b6325c1f180290ac248141c78391072608a411591e1002215246348261042e30ec90489d10b2622c44328021003e306c60682e104e233043148cc893a30c2c0f681df07220e3434489d119820b840b7520986161ca41c88737071a052c0a8888118360b843575207872e25d2902ccb3234207b41c781df03ce0e441c985570ab232ec6608bfd045208ac17091e104e200442a482d905ba306c0b78c69181a06ec1308c73190a05440cb8c3b066e2712901c7e10f4948062a485d0a3ff0dfc2e851fd8cca47ee2a785d0a3f305940314b4b861a2d2a8fbc6f90cc947d61cb8360895718c407f84ab203147ce060806d012547be40791ef07fd47861c78391072608a4115801323c147c6014815100b947be20d83c6a3db037423151eb871e0e4c8f4c5bb011209828f3c5fb0b2133262b083ad0eba216441085a90b4e106c1ff8cc8a3cb15241ff51e387220e4c80451e18a960b028efc53b014e075a8eec8090ebd3d267a48ba3088e26aa253c73103ce129c25c8508a3b70e441c991d98af200fc11851d78b5e3f0a8eac06323a7004404e51d18d9a14ca8e7c4251f010f0e2b083c2a39b13c47e151cb898e472601a83daa38f0eb42b088588fc71f8c3cd8154a38b12b41de51c382ce0cca8e0c6310cc946fe25c83bca37b0e3c1c891bb821218f416051b98b5e17428dbc8710b8d46d6001800504a63da415851b388ae03aa8d8c15113a946be08a90530c9930a67b58c289ff30cdc2d38ff8a35b12441de51ab87c6158401483c8a353131c8d3c56d07b511b631580f708d9469625983bca34718a432651a187220e4c8cfc0330451467622b8fb0a1531d2c10182a32151466e2a583d92333120c26a50ef8c7643ba370c6b50dc1448e00e904b2245465e04781fb0341465632b8ffaa1e3029c87851938e461ccc30d5191841a0e8a8c7c18b0d9214228c6c0a9015600728c5c17d02f6462602f801ca30f41f41d0518582e6460e35a833ea00b0db480251818cfa0c221bbc37707514576336813505e5071610780ad038a45747bb517f826619a42615171841e45c28bec32d0eaa) (q (ReplayFast.packedGroup 6 0x430e8618422a68314441f78f0aa67f14a438247f788921d1c2c286010fee41c2973c31125cd4cf628d8d8ea6770acc933533982624aaa99bc05b0ee61d7a99ac50b0a0a061480c5333878219a426253318a222e4a96dc74725b54cbe28d810f1b790bce3f082f2a65b116466b532b9efa0522994cb7f08922e1a993c10503e94c967a98d749daf1b6c36b8ed6a2cb459427353238ace0f2a990c18b030612327c8c1571f221a3a441c147060d1fde3fb8882a4cb159c932531f897e137a98ec32d25dd4c6e0fe835b10ad4c6622c80e6a62f212c3fd47a3820612320e6c1750f4645020cfc1cd033d4c56984803f0be24092989c4e709ca126c26a531195820c445524ed98e9242ea768ced91da217ec767530f863e28326f1cde31a6608dc67c4de3848608d46f1530d93c22b041878aa4a177080485d530b80621352984c03f04594c1e01e84cf07b54c162fd8f1688bb117466b5303806600c4184530188564bfe01f83d8a5fb1f848ae50dda1ba20aa97dc4cb03e94be6448889d0fbe200c17981c707394a1e1ce92870ff94bde401839ca5eb0f0426252f383d6038a978c3e31e094046808805aa5df083c1d552ed8206123a975ccd3015a17ca974c4af09cd4b9e3358692a5cb0b140dd52e3806a402a970c5f108b138160bf834e9ab3381411a8d58a5bb1d1c96e52df8856116296ec66b25b71804349889510f94b660568286a5af1ab42cf521da43a045a96ac1d903ca038a969c20703754b462138fcca59f00d41ec52cd8c5203cc15852cb840e038a964c0f318594b1e0bd810a916f079445b5271876249c2956c497255927461d789d09f770a6c7dd42bf8aa60afa907c559241d305e24a8c16a42708e4909523f8ab648fa8f3c55723cd45460ff9150a14b1d2c85250ab840642aa815d1a120554b162b490289f4f0e3c7d3525f8046497a879c0a721e5435e1b590d689df05e427750db8406436a666c67f1999466633b9198a30b0d648c2510586da441286fc1fd21bd1f4e10a87d2a33b02bc8ce50078ea2401a7afc53d1ebd38b671682791c014b0e0ec81e501d14b0603685a704a14afe2788400a57300d480752b78d4640e295ac5690ad61cf21bbc20906ed4aae33582f0a5470dac950c25524d94a4e03e80791eed4a4600b80df24f706c404e5269830214228f8c7330e5a18fc67a519b8a9a165a8afc03d07ad44ce0f181db037943860098141233540a62d58554a04b15c41ec4fd9807207d27d5c44f089a26e2781c207015607d266bcf031f560f8c66b4fab9e06350c1ef8d489e0734fc66b83e51df9336e193822a99af335c78a4cd98ac6087266bc3e507c23c0a669c541015e07d2666c49f22bd236646c855499973b9c2058ee0998f14e45ea4c958b7602242938400992717a42aa4c91810e13e42004c8b841622848c48c798a7a44ca632c75524d1317e10483a698ab07f48704c2d8c520aba458c2a101a11dde2a092aa87bb46942be8b1d1162043462f92a3185a0f7465680f518aa30041f1802105b231dc0a891f10eee1e4408a4c5fa54630b417091a5195a3154600824318a5316e0198faa985b3dac6164c27888a2b4260cc53f0d4a05b427148b1a35a15f44588c5b184e124429f853d185a32b424490250026152c60c4c27892204340f7853f0e6a14f46168cad07723f648128c27060a152c8134c5b916246b4248927b195922c68d68491021a0f7424a8497185a33146588c5505b222c42ab927d197d22c66008021021a283c63b9029048a054434188b098ab119439c81ef03d21cd401982d9059e0c140859033224608a2621c02123e1309e393853f0e6a283c35784e287bb3dac1ee4c25865e13821eec53f0a820f72610c16d00cd30661178325064e138a60bc19b0db24ab260ac53f09ca19842704c03821a300a609c7ad0ee1302610a82790fa5301e1cb88f297bf1dec4084b1d98062c745ef91bf183d2f7e6018bdf180e09c46134c07980616fc60f8bdf25422c72602c4b10a59300e58e8bdf036a14f429684b116392f86381853097bf2c7425e8c030976304258ec72f0e4e2f846039291180e2f8458e82e117be336c66c86db19292f7e5ef86d50db20b6c6494bdf99ae1b5c16d8c90963b301c5f084bd196e1ce4397872703c207a430d8c05163a302460a8cd704da09942fd83a91922310c1a88b9f16f20e5c19b8c64963b1ce40f9872703c214f45ef85fb182e09b413283a91eee2c745ca4c09980a2f942fd8c17256230249498cbe980b14f42a08c0518be316c2058fd518a9302666584eb19a5301e6128be1184e12f4601853d0a823f542058c2097c312f45f0827118052f865f0827118292f8617082db0e5e1c9c3828c79196e1cd429e82d70d5e09c46088c091832301c94986d90d12304c2758be098f349d416d8cb70e5e1c9c39a8cc719160b8416b8705199a1abc63c86d90d122f9a951c49f24f549c607b862b244d12f625e927524e24a8c95a84ad183d4ad61de8c1ea5474afc938841718494a76251927aa4e332dc95f84bd1eda4a749388557251a14f42a08c3f254632b410a806d0b4e12c41d892b7082a1df44368ca9256a14ac2968c010d9a063c00f85c72572024a94ecf6d25394afe6138f6d197d4aee13c9234a56f169c42c862b0c4e31b41688cc4a53b105c6584bc788b232a2417c4b12569) (ReplayFast.packedGroup 6 0x51ce7338d1107c2398aa38c70328bf198ca2f546f8e5a1c94138837f0e06197c33182d9288f0b84a23546d86fe5112a35cf6b28b551a6192813b207d519e24d9462a8cb0a544f3491f972e0a54584490795620d5451e490195ca0a6454848f391e6241c48f82951201241e14f8291120d23ce47e88ef053223caa31c33324721392a30ce671cda0f94688545f8cbe139aa2ec4d509c14e1e9c3911b01d6334c97b545b9a2239b41f18e62a8b3139c26f813d09a9515e39687250e06196467a544186aa51025b3cf4716cd4c469888aeaa8ab2afc51d8355155d514e2f48fc3279d51464948ffaa6ff2a8c573937f15c9513e35284e6a89b342471083e51c4d512e69a8ee907ca3b8aa24c029004e3752a23c4e704164e0aa1ec2c70e054fce31e93f2a73b13849ce852ca5f71cec39c873309c214b4a1e92fb26b950962038e64a833399ca128e6ca76f50649db54458e5a1c9438186591925510e5cb844d16fd29ce226844314e551060b99112a87f1cec7b784f526b94e0e9c1816ea87b078c270852d09ea135224ec4e7093a1392a1dcebb07be3adaa05c74928160e82a1cc103091150de3349286a86b1614303543384022852a18cf47176150be39d87390f4550b610081fd139150ae1e08e42a8531cb439282d305b21c12484c72d0e662422a13c74b07414f9626a84e491a74f9418e88d28c0b1d2c302533f87021cb4392933ea84b0f7c731542396a20c3c513542181fa04b2a0fc7250e66507632f86ae81cb076c0f580e4a8373b9c2028ee0a83308040fe89ca94af50641ab835b14ad50665bb835514fd505e273847709c950560bf836b06a113b635981750a2e13b2a09c0ff0c7d4f2e1bf872d0e4a1c0c91ac6591ff52dee0c293ca9507159c91a4a5b95060d5c1ad8a5a95072a0c1aa8b7a88f311e42994fc987063f22a08c9951351503e0f181eb011604e2a06c5b3084e0fea9edc73b0e7216d413093db010207d27fbc5230e01227e7fb9169113e105c787540ba4561a42a04c08f213535de6bb80c11a5d087e016821ea80f12c427354058256070a388c51d0e2126564b2896706b22652a01c5c30dc1500619b89d0a7ff2324482829712394ff628f8b9a90c71444431496586ae0d6c4b253fb840207e44b353f98b5617429fbc36506a14fd6396872504e209b438153dfa7be00729dcc72d277233d29f9c10909194fc6092901e8d9f217c367868aa21f315488793d8a7df19ac1889286a64700b49914fef86f23fba9f6c3cf008144fe3a1913ea7d74fac9f782a327d94fae9f589b8a7df2e5c14b8b1ea7db0a6c58453eb930e0a644d152798c5249e29f4c37d024206ea9aec72d0e664d729f3ca15088628729f2c8d3062223429f1c109247148d60169234a7c30d94159825aa5cb05fc972834ea7bf1cec39c8101264d4f763a5839ca7b702149e353d98e920e729c0c3b527014f5e5308b5d06b22e6a457c8af17cd4f5624f8508a7a703fc09653d18e5a1c9429186630e090bbe09882ee94ab0d5c52a4f3f8b863cfa779cef30bf63bc29e5d3cb0a194e061db9381279f02bc21c53cd8e922e5a943c749250d4f2e285847b0a654e4e055804088fb1cb4399847d27254f262b091e6a78f16d413053c599a611629e1c2070136038a9e0c57107a94bce0ed92f2a77f02ac0a18040a77b2e7c531835916bd1a5622c80e70e6602bc21580e303b6135434a93bb8772324a9dcc37f0cb240d29c3c1db270d4ede50581f914c14ea65bf93a917614ed613a834f04c14ca69948b96a767191c79353b19262110c49353af8e5a1ccc2a9863f08fa00729c0c54d27014e7e39d872d0e721c949cf53ad8b660ffa9d5c0af08b14ea614c8b0ea74f14c425f53a58e5a1c9481a84af0e0d4e8e39d8739274301ec03c81f4a5ef00e41ec4849a5ee21229cfd02304614e3e09c938f00394e7623f84d4a237076488d539b88ca463a9cccb8708862dfa00dc01b01fe47c29cbc01702594e56257849b23e14e160ed9384a727195c31f52dd862e4b7234ac69509a938161b382bb1c09242632c863e91a7234c18b8908a60315c498053918ad2166a9acd3591e314e3e08e816e8e1f0c94387538d88fe18fa9c5c1fd06b6215c915937290c714ec27786b710c50556087820106b6147442b87fd10021e643d08154a67f198c99f5225a44a0d7a9c4c3050606050c116538783d603aa9c2c1eb01d14e0e09e84dea70315442f95271842e49c29bfc44d25b94df60bf8367033f0acc1a74155833e0552944c72d0e4a4a22431c84b10c54dee1648702a6f314748c2835902e644aa9bbc5690b2d324e2f68c92a6eb0aec1a753738e82191c347537182fe499a9b7c2d90e054db6396873308ea196c31f536b877218f42aa5369856e0c129b3c32521591c3e15b90ac8d2b11d427346918d2a1c3c3484e2d9c5a2a229b2c18103794d8e1ab86b50c8e1b7a9b0d3530c394d7e05d81f4a1ff13bc879d0ff21e54d7628681e309a9430e0538135078219b4861535b893614329abc4e526ae139a24ec49d09a94d6679583df1e0d4d5e2399238a0cb424c832511fa23e47829aac52721154d4e2f2845aa6a3051c184534f8a1a126c299534d86e643b29a5c32b1f954d2609a84c2a68f04c40998aa0a68b07fc4bd5343805246ac5efcbdf00b54b762c292dc8fcb0e2433687e522b9)))) (q (q (ReplayFast.packedGroup 6 0x2b4c00e8265020e135455352e188fa160c1bf85690e4a1cb43818663283e1ccca5c93ca9e071c94396837f29421c0a589d43b16253b462c180e5076a51b43124b139c823b44a2893a894d3082c092918b0375160e23e947501ca2c4ca42820b0e761ce453480d902ba07d40b2837f01ba017ca5384411ed617342e785692916116421385ed1e06160c480909f846609046fc45838ad2507c2df873321ca1be4171936b28b24cfc73694b111f6160ca2a909e9e07173c23e873328ea03945899485212a0dfc7b585bf0ad2507ca4585d3171239042f9937e97134ea47204b1394d2173c9704a69a8ea03947b585cd0b9e11f41bf8569283e017c105948b0e5a1ccc0ae826704e24b0c97594951e060d442b8830714d12a9e7009311154e2a942c283111c592b4e221844d16262e241488ad2a87750ec7604a69841603a405780ad292a29a4a5994b51202380611982411c01484e01092129f43156c7d0523f804648faa5ec1b528f54fee0ff93faa79b1d1c9e654bb8c164dda9b4c67926d14ce618b9338a16f177c85b50e18cee4382387c6790e1d38163618e04a6ab1af49aa48838cfe220a984c57926114b462d992d0a33305048cc44218a761082913c217244d498e2a09262a1fb114c87e510d88a24432534d4bb2752391c5348e3ea97741cc75d54b987720ed4a2c547586fe52e42b4c72d0e4a15a4a2394750e0552e61bf847d01ca507c39687250e66517c27384e50e0a126ca5bc067261700d498554b5a94a110c9cc8b5315a152ce3999419292a4254a5252eb8e764b0c97580e8a96308ec6e954afa8325296a5294ada95a0c5418d8b30a62b15cc98a54ad968a0c345c154a788564092a23c60b272150be18c831b1441488e2b885549f8b3f149118415080e3622a14cec31d7610546ba5401880e3ae29b7c0dd0c3911f623e936ea7a3004c033447d8b9e11f2781c73b0e724b4c781900ea5bf1014732447d88fa4dba3dbcfe90665092612487b70ff9488e6c984091e1d2d9e082818c94d3510c534835516cd189601a90248b07061c9ef4581a05e149c9e9447d81ca05b418582c328520b4c03382670e5a0d34072803325b200c401a80ab002600548e28fe922b64e442df873b0e72174c23e933f27a2126c0c689091fea324c0709447275241cc2f9922288fb1cb41a692d901ca47147f4915b272216ac2df85d30e66138426a92bf25be081c2939003285e1104312847d244617cc73685830b0238dc10b8e531c12500473252239202488a23ed3a908f94b7e8e28fe9272216fc2e992df279e511c9d490730be6529a97dc44d15c94b7e07280d901c24b7c22c842725f541ce226844317790e660ab9073073152160199484a95714545e24a73810e13fc0c64a6994e629a257ec4971b19291e57e8b0706aa291aa4acfed290951e6a3c8da0a91b104c7334c27984e2b92a38cda1093239c2a37c291053e2c5aa23d419286211f29d2c375220d0396a3780e528ce51c4a0f94330e5a0dfc9ce93a5288d51c6a3780e528664dbaa33c60f01cd50ce30680e6a73b0dfc81a477f90661dfa814c31b14512b861888a9e954f2b545538ae121862a527dcc1fd291d29b6161830894d329a42228a6c99cf52545a9c30d06362d4a072d46f01ca082c39d949e99bf02b407140e586fe1cb439280e528e111f65d88b7f2866523a072d39106fe51bc39687250e66517c38280e5283e039c97992df26250396396872506fe517c382939108fa3fa4a37830b01ca0c9ca46844108b217c42f694a91f724cfc24d84b119be23cc81482c31211337e9db85bf0ba6337ca478b7f141629842c4805519cd337e5d88b1f16a2289c53d821b00aa337a7dcc37f28be523422c85ed015e17c496f872d0e4a1c147f4946f0e663ee447992f327864e748144fb9877a4e4423e8fe91f722dfc5cb8a0b0b1201546a44fb9a91a0c2ca37873b1f720ef496f8441272216fc7f485d3276e523ca2d8bb09f73081ca4f40e58e5a1c941bf945f0e0a16ac7f4946f09ce519c1da8571262a4b7c7dc80e4a95315cc11554a18e660b3c182549184aa4fda48fcb390626282a2f9c91f05220a7c58f40e581ca17ca34aca7106aa2daa23ed46f0e7652849c8847d283e51bc272869501cd11f6a37936f25aa1ceca4f81dd04ce039c22c8427011617b42f882d706fe4b4c96f8441058640f497994290b7e3fa42e987332626524466d88f32726324c00e847d2739529e4809490a94b2ad456683111535528e55a8acd063a275aa50c20b293f039c96a92f3278924064808abea93b27844ea8299139d2a9654c8a8505322a92a47d48f284d488e55f8ae513be18143a58201244622127eec2b32079039607287330bda3f741998309056e1552a48d4552921241e4838ac0a9373434726823d1b9d4dee3968725059e4dea9b7c72d0e4a0b4c9b754998ae210ac2f9507fa91e41faa4acb99062a2ce284fc5d30e66427ca4a5497957e2a8c1888ae6a92b2bac5609311063a42544f0549380aa055aa48d09f15c92f3e2c58589179d523e83a8604a09b413492d509f9476427c55f548da8de039aa45c20f06ea406aa44c139207d521e5468ab905322b62a42c5730459520e25093d2a9033b1424b8ebca8ff33bc6a684971a8951f626a84e2a8f712949e954799ce2125c73454778c4e193aa3ac65f0b39) (ReplayFast.packedGroup 6 0x536c98948698bca14d495a873d106319dc2aa4643855a14ec29a8bb70c8619cc1de8ba7196a2fc422686a70e7a17945e446438a762edc27383bd174e04f45f8844f2a3626c222ad2b50b390f0e2db85af0b660f0c1fb8455055a14ec5db84ad09ae53fc65a44558a7614d4248845509b62e8c1de907317e2494a22accc30a762efc3238bc10a7611045d190730e9e187a1e1c5af0786471465e43c3878614dc2268bae878716bc2db8cc30a7614dc29a8bd9177610548e28bf1181e0f0c248849b19562ebc234844f106e26dc443919d2a3a133444b8530878714ac296874f253d0ab66618537088215f415685f90786190c4188407082a327c607807f106632ac22a8869174a3d241fb8baf1797113c4db4ba5899e01fc5f885351f9a3f0c21884f924f607d2434c5bf0a7218745e948358a6e14e45e84833898e126c27892bf0a9e121a22ac5f90b7e02f42be853b106a20e4419845507ca2ffc01a936f18a2019c29c816d179631d41208ade906b189c29b85392a5a11a2418d1c50c873dac32182ac87870ab41e18f6b0c87104465743c387860f7c32143c38786190e8e28c9887870ab42fc84071986156429d83ad0ac20f0c406880b0eba202443b883510ca11542c68415017a190c8e28cab193e303c03f95228c87156424d83bd193e303c27891cd27e62e942d08c6b0c86085c42d477f8b5e1552156cf6b0559163e29d853700ee16a41fa42ad997a163c156865184e2303a156c2ad183a008c29d826704de314461e8c870bfe0314036819708aa1dfc04942ad998614ec16d8c8704ce314461e85ff018a115441887bb0eba03b41e18c992a5618a4a8a8337055a30ac7ff82e504ee47622c7ccc307be0f947b58cbd19322ffc32880350ab231442ff8c2118ea1a2412088692a52163c43280ed106e54bc65591cb098e152c2bc848b203230ac63580ef185954be29b85390c4e54b624b8471183a03dca95c2cd18d554a601a855d07b6472c6558bcb00cd21a601a8c2118ea21a4655862708d220dc443920e90d314e42638bc28ca30f7c1f28f6b19322ffc01a8cc30ab21244a948cab0936472c657855d0af230ac6108c750d1208ec62885ff0b1e21a443b86510db209bc6435529892200d43138469106e221c9078c2118e9549e01a8066aa4b004c0965523aa3a02725d2c53717495486252902e985b0b9c61644698a6e14e43138468979705940b684db09b2307463a84970d122f2aa8fc0db19a554760da81b9183a3e84643551b8416334aa8cc07f0039330e7b58cc2878714ec29c83c288d7136c03343c58a6e14e407a846a82ef00a41e240738f7601cc12981770eb50abe31582aeaa2f1d441d25515866e09e47ff55138dae156c2e34281814e0a02a88c03300c9543e1c886750e7954362e58554a54b07fc02792a4a4af022492b550b827a322c82d550988ae02b47c69503807e540aa83c5950aa93d0e33986ae84633d0c11855059c3a389c1f18d08aa0715e41ec5501935a013c50d54ff8a921672a7ec22f05f61cf2a7dca39009e2722a7ccaad009e280a895c173225643427cac1ff009e3e52a7bc011016208bc7c646358c7218d439e54f58cee1cf431c84d4a9e7402c2b692f7007e3e32a78c56f045d3d6e35a90d11eb61b7aa77c6ad202553b6317862d0e7953ae090904aa9d31d4c7d454e797ae0d5c5b75041814e4102a72c7cb0e361a4a337c6710cde1552a71c3a103a61ff43cc9142a9c31d541968ffc8b931d4c2e4866f0ca61aba8c3c203230d537e197859ea9bb0ca484a54db83d610f2a6cc203009e0a748c3d18701a1535e3aa92eea28707fc8a154d5865a0e92a69c3f9087d534638d8606a99f0dec8834f9b80ce462c7cd44d389a600f41ed54cd85220d6c88954cb8bb6028c87e5451a8a22b1aa64c5750e79531e95a8596a98b422414685f1278105f608d8393209607d40be90c4a987007482580330519530679590431b7d52fe561897f05462baaa1ac20320fd0e7e101839ea1e30df409281c28f971d1ca1a42818bbe43c43e58280a973461c06754b3827605baa58c733060d502e101940aa0fb152c2cb40cb8406032c83e839ca943152c97b5471a8e239aaa4ac065005e00d421e5485889642a2a3ac3db00723dcaa36c03500c9514656d858515b150fe0ee81e501364fa48c6541f8b6e0fea62fc3730656317a9ebc5290e114f2e39687210c354e0677c8e56a6ff197c9bdc37f0e114cfe39687210c3d42762ca8fd08f9720b43e543dd87ba32da08cc74b213a0e6a089c7530c41001608c800502254bae2b6859aa41300a42fd8557048615841f19208a5c328c451e8299146d488e07a80f31d313c0e12082371bbd28d61ab8a349da3493496985329b3f06640ce8d9e96270ed49114aa786320c344fc4a81946e2b141ac8aaa94af0d5c540490194ae4f5a3d1cae315d2145c51d45838be624022b4cbb516fe0d6c535447d846609046f640e5a8ea03940ae8aa70e4a1cb41bf85830e061964331870708fa15a4a0f805f04161cec39c873304ea4dec2da8b1301b2529c0fa84df28b23244a1f87a2962703a496180ad01524ed2569c13919152a9e76880e501ba025c1bf85690b064dbc06a87250e5a1c0c33183bd0cb211f4a0f947500be082ca45873b0e72174c399815d03ea2c4c781902b294a5064970938128da)) (q (ReplayFast.packedGroup 6 0x225a841c4411ee6420c2f293f91979449628e91250e2154c62088cbcaa5f0ab429a91d1a9da19927dec441270e47447de8f73087217a41da85549f7b0edc8e884411f7a131c649843ca70f17b41e6843ca6f317942179377253f32d41ef8c98a4f70edc2aa4fbd8922474493d84e7077a2fc48e88441027a225c21e83cd099a0edc29a8fbd0e7949ee156853708821a8c5d7927b087a0f343bf86191f2549ee1db8c92a3a30ab48e88655055a18c4248853524f604f444b94ed077a2fc293dc49109cd474629b84411ee617945d785371f25472e2268f8f17b11dfe1db877ea19332f4845c5f91969420e2038c9e9fff0794218850c990343241ce4c31a13a1cf21e1c37507510ab622083c30a7614dc1568bbb175e30c463ecf73179702bc5e54c31855a14dc29d8fff177520d60f584d48b8b079428642ada1160f0c1568c3107721714a9888348b8b0f0c84582ad186217942f6873b0b8a124429c8441098e472c2708bad17a6114c4da820b270d30c629c84411ee610dc05784c709a726d42278bac855b0ab484583c30882134ca9183b5186254a2637c6bd0a1930c684583c3055a134c2209523079e0ed43968c2f8a1a252e0c481850039134e220853917ae2eb435e850d03ca11347b985e517a50ab684585c509220f0c0e585390882134c85a82ad1282137c2708bad16de0cbc4a587330e5a17b42f28c93249214345e9863f14ee078c0f28453055610e44da93792392043481f494b9ee610dc0f280b70a1a0f6c39587210ada1aba156c3c309a611048459523076a54a42e2908b08820ab41e1894b09a61cb4924849123a1134e22082ad07861714845894b0d9a12441dc84d3098e11fc649843689a714e42208bad09a610dc9e785e5136a114c5e944d38a72137c270848b1b4a2d34197908909a615b46378c8105ce30c2269c4e109be0cbc8e584d327e214ca4a5c491039614e4841894b225a0ee489084c7211215b426f84e116de472c269951d0d360cbca6e93f10a1640c45a68a77021a14749bc8c7d05ce30ba890c43708721cb4890512d8a0a141c396912ca117171424883c3055a330c29d8539177224c493d8bc10c8e2efc339929f1296422c28285072a3a078c2b684d4a117330c15685390a762ee42e2927b1782191c5df8491253e252c26d8a1d078611fc1de853b21062dac5d189312a5e29c484586c52a0e41ca94fc53b0a722ee466185c524f62f043238bbf2a6611fc2799535253d54de67a9252a53f14ec29c8bb9174619cc498853520e61d4c94f552f821e54baa9ad1ad0b8942d60c590b4aa5f0d64a9755338a76330c2e2927b1782191c5df8ba3126212441e182ad0a660ef48399249196a1654a8e527b8a7624c429c8bb90b8a0f0c156844126aa1af493d95330a1a47140f281e7030a54d4a858f48aa6b14ec5388491143a043c0968c1caa6714ec2e286bd0a722ee4264847f258b14ec49884910a6a2e8c1de90730e9e4a7e67a8bf10e7949ee29d93550d7a14e45dc871d0396420c282850b03ce49ec26d8bbf200e2e1c34a928706362b4293dc4910a7214ec5dc847f09921af44988535129645943538701258a1cf2512c441174e24eca9485e52a6517161568537253e49ec5e28baf09b2135c5128bdb0b8a2b8a93dd29f055a14ec93d8ba3176e136426b8a1d177e1714568527b88820f0c94f927b086e0ed4a94527b87864a7c15685350e4a1cb439d85e5107a135c23994c724f6141241ec5e5107954ce2268bc8aa6311fc649529f8a7211041e1853b17722eb494f8f73015e113c4da529f8a7214ec5dc85e5253d54be60e82db190d54b62028caeaa5310dc7b984c7079a0794a8e850caa474d7421b551d8d821b142aa551b8bca3dcaa8ac5c319a90f0e1e184110826536c7b582711979536e7b58c0e87873dac1e18caea4a30cdc6354f859ed632d22e2c0550b8930b6057843c92970ef465a45c5863e252a1e1c3c30b8a20d629d853917722eb4226844f17a646744da45c587860edc29d85350a72171427b84f9106a2ee45d68431085e113c4da8c2d1f0a494494fc44d17a5494629a929f0cde494294fc2ad09be49ee2568cb49f0b15b498381f5041613943378f84985b47145f848358a920fdc1ea45c5906a0f0e1db82ad0a6e14d422083c30b8a30b47e183fb0802020c7b58cb517e2303c418927b087a21a45d7844d089e10545ec89b7197a081c7cc86eb0a6149ee29b8fff8bca2ebc7c9c44d17b130b62e283c3174b021c200494b8e3a072c0ea87131f25225e399842f09a921a6267843103e920f65e4844d174d17162e2883d0b8a0ab427891c517e232d427b83c30a6a0fe41db88311eca13542b6842f1f0a165a41ec53b0c873d1c5de45c58b8a124427c84f709e20f0c1568cc3077a32d46558497183a190c5f883b70a6a179492984db02c63dbc218883128b1190e5f883b70a6a3f3460788311079171627c84f707860edc156853b0a6a190c2568cb517e217147e68ba3181e20c4839883d882a3e6465e45c589ee13e43218523095a0f0c2e28bb510d22ec42e885c3197920c62b588308b8b330c27884f709f2190c2568cab08d220f431383b1055a32d429184d7078611344348597129617445f2855d197a17142e087a890d313dc27c8643095a2fc41568cb509ae13641e183b70882179443487232026) (q (ReplayFast.packedGroup 6 0x190438c853703aa1c4c7c9874f0eae2f742698b928a3b0ab4320871d0e261a3a269c7211122224c3ef888b0dba13461a9835b06ae29e45b88f4d26fa0aac9558b4e89730ab4320871d03961c4c2fc85fd09a110be12e82ad0a6e1a845ed42d585aa14dc220825d0e461c9415686310a722f442198baf0a9e1ca429a844f089a26dc5ec80af0ea63dcc200808710d2082c25c84e685ab097439082ad0c620b549348509097207942a787290d420ef494b86f10ba21d5c2a9871d0882137c273870f2a16134c2278ba714d62ed45a08bb3085e2dfa269c71d136226ec4de896b131e10bc4d144b98cb60ab216ac2ad095e097415686f30e32072c389853905aa14cc6118bd7178619043a9875717aa2e4470294e7224a22b440193d9063a0c44511870f1699129e21b8fff1ee50b5612e82ad0c621c9439087230a6a11042198fff1ee613e437987290d420b542994433906a10f216ac869040a139a12ec2ad04ba129c21982d509a612bc51242d5855a10cc12e853709720ab421984af055a147412e883d0c5a18cc29a94ed1f660e442c991eb17d22fac5b68b49066e0b9c16a451d894e110428e8897192654a41fb85550cf63ef49c3489787720edc1da95228a3b10cc12e84d3855a14dc25cc4af178910ce253825d055a14dc2208433178a134c25c83cd175e196c3bf91ca897314dc12e8433178a0ab432d84330a6e251c2208c93097210f2269c4330a6e09745e282ad0cb610cc29b8947192610cc29b8baf088231f225ccbcb175d10ce2538441086644b426391208867129c25c81e508663ef439584c90a1112e61fb84a7055a11049c384b90c5e49ea25cc535055a129c25c8441270e0fdc93d44b98c6214240f181e7112e53b2253c25d055a14dc29a853908822f444a08bc30972134c5eb86570d7a324c89783f70aaa147421e85750e7a129c5f8451d8a7209745e182ad09a62f5c29b8bd109721af40f293d489a712e412e8539178614dc5e8851d14ee060409584d306fa06fa269c539040e134a36fd51d0aaa0fdc285451d855a12e429c853717a2147430cc2dd0a3e323a25cc25d0a722f0c29b8bd1055a148c2928bd714ee12e428ec35306b60d645c88b6f03161b241a782c7074912e6156825d0a722f0c29b8bd10a46149428e865b14ee2f5c25c850f0c821c640e881cb0e26110436f88ab0f42465c0d089b5082a10248ce8f61197a327c2b6877e8a3b14e461144ab862222a444a937285ab2fb416a8bee885f0c449c5425d84ba1a0c2178491055a14dc29c8bd10956186428e8a770cca1ed6317863124d1147629c8bd7092214d428e8bf30f6a17948e847b58a722f5c5e991fd2a29186615684910956097434186650a6649341de85370a7210bc5e882ad0c6218bc92483f90956250412e8683092214d45f8952f0bca10cc5e98451136a081c3da84e2895714dc29c842f17a209743418491055a14d422086bd26f212ac29386f90c32331c7b9843703e202bc7ff94ed203248641de8fc4998f14e415686f909224de44a09444984748ac5e946198a6e14e42178bd107ee1104156825d0d0612449bc84ab0df21af44a08659288a15541de85370a722f4429a844117e2422c95a85750c3210f45e980af08a226d2255c5370a722f4435e8941092214d466383f7277629dc28d8c8f0956463c5b783551722401c27144ab991e14dc29c8bd10d7a1244255848b09fe308c1a7810f16de288c1aa900717214eee35e81811ebe18c42558555192606fc0ee81df299210f29bcc2ad0dfa1bec1de9296998f4cd4318912c886b062c364834e84bb14e4217825d14ee10d45118cc7055a197c1978bd70a3a4de49dd835b172208341d353bb885e331c29c84351446097453b82ad0cbe2f5c28e9379092214cc64753798a720ab432f8bd70c821c64389835305961b7c6d288ad169a200c9bc837117214de60e587130a720e741868adc84bb10bc29c84351446331c4a082ad0cbe195409294e119262e4412e837d040a14dc29c8bd1030206fc8df8c86a45711345d64435885e331c1568539086a29dc4a086410e32072c389865f0caa53845eb8c931722097489288ad1006215c18c8adca24b146436f425d8a72250429b8bd106a60974a7344358a72250429b8bd10c821c640e881cb0e26197c32a8bd7192644941a9835916de0976936825d0cde3eca217c537086a2ebc21a842f0a6e2f2a617c3e119311a366178cb489a30e84915868c886b10d4220842f1f7a134421b83f7076e19ec0f88535055a53b42aa5083935611445d844d18e5613447ff4fbd83e207ac29a84410e7a3ef41da83cd2a393ef626a84fd086d10d6399842f03d610d426a82ad0c624eea66ad423172d30be1f28bfe885f3ef42209387055a30bc351842f0872335421e4c2f9f7a11049c38491055a0ef4273813d085e10e421e88970c6213c43bf9296885f12441de8fbd21061af41da84c7099a0f3c9bc842f185d4de635e82ad0a6a11047b9908b0e7a1be40f38508a52f54c465750c9862e3e42841cfbd08824e1c24882ad077a420c1fb90c90d321a8c66a9297211714d4a988bf10e7a13dc6574cd587f20fdc1db82ad09220ef42f2842f253e3f6c5d8953121163352864c2ad09220ef484195330bca4de49bb91fd21922ec2a99c491055a14d43328bf129d9335666a84f11eca) (ReplayFast.packedGroup 6 0x1a5c3814c319ed6103c74a84171d3631b41538d9f082a3a5ca06852b0e9a3d8474c83b124ae384c2d3806d0a5a063c10983b70e7a16dc374941f08023a8421284290022156c3138e931862159c2318859017a3e6c3be8d23003e024a7b0c6352465373e7b58dcf1d393d3627b941e9e8f13e40d2852c9b9f3dac2078e95082e3a6c63682a7082a3a5c2b78d9f0b3a166c30b860f1b9e16dc2dd950f1c0b08bc80480371eed373e30786170ade0edc337855518621cf4360852a9b3f3dac20b84b11d35333620d9240998f18c4660c4f1091932ee9cd84c2996719d4a6e4cb185663692652c13124064ce264ec1fb011e3eea64bc3552101323e0b983590341073628b81cc98631d343078c30990b0c3c88049a9935226041518ac493530a7c15089a898fb09e49604c698a9e123261dc53f21e930be2a5859c98470de48754c1b88ae3e02609d0ef0581303631380f5235d2ff67038e33066e38fa0e4c3652541034e01482350ace016c6099146819b03340e480d297f71d1c3fe87ff112a21fca6886928f4f0e2409887a697ef078c1a74bf58e8a05d428b911297e70294a424bf18cf20adc1844bef86aa42040b9914c97db0dc41d24a2186e22fb4510875529a92fb634184e697d71d5c1d24be98d864dd25e5c3792a2d2ef6107917c97771d0ca014bb98eae4bba5dbc32307452d3ea5490090c412bc62798486944b52046d649bba7e648e24d7c4130822364a157c0f7055d263e79484151e2922ae2d784008c330a4430c48a99dd23b8c1ef8ede91474cac0fa48978e561352449cd751d76102475c489186364c3a434ca2d06322e7241ec5510ba11f362a485968e3b0e4409f93270e3319d41824713856a0c0237dd10303751b7667a861a854f1bec153921b18d2303462787190dba30ec1c7839304da321419b8a868df70a9c90d8c69181a313c38c86dd18761bec65d85930e620e3c3948393046631cc1368c8505b20cdc66087030dae2c0a153c7190df6313c2c9808d04ea0a9c11982d318e50a9e38c8c3b0df632ec62786dd25821ef43e687af011a164c0f881df24ca325c38e8c9d082a3294212871317fa038c0608f9d054d1c4e38c8c3b0df632ec62786dd25821ef43d7859324ca325c38e8c9d082a329421287cd0e761ca49718cb30c3617ec38982a68e3b1bec2078cba8e330e4c1c791e9193a1bec65d8265081e303237dc6fb06a6313c0ef81e707260e34133827118761b74606871918d20b3460d81bb032e29141cb82c318e51c6660683530b260e3c0ef81e707220e4c19b8af105ce31cc16b8c1b0376065c52145918ac61642389c0bd018a482c65246fb84de321236ec59304f230ea34ac6a30b391a3e100820312b11a3619290948d17177c8614619861a086c6e745359b3e356c0cd8d688a3b187c7a544d3897e1382268cf6b196111be0609208885f14fc2a081d086d703d424b82df8c4e11ba0c2c18502150b5698480b92a050ab6103809b0381097667a862083ab50fc80141d18ada0f520e5c1d10a7214ec12e8bb9055a190438e81cb03aa1c4c2208ba32a060b5426382df095e136426b8a1d177e0dac34680431f220c2c18b8883168d0dae29d85371776463ca818ba312624b8c2b6951d0b2e1424282911b29e626bc58891e900a22fdc5fa827917f50b7e0e882ad05be0bc6351901285bf09740e882d50a762e8c34692cf0a962edc29c8bb9099a14dc5dd82ad05be199435e92c485bf074412e82d50a76540c29c8bb9055a1a9426d888318ea28745a3831315a1074612e853b0a722ee41b584d9077a14ec12e836b055a074416f85391772136426d8665200e2e1c5df8bb7174614dc5dd86410e3a072c0ea8713253e15f434588910fbe10bc94383530d2a062c80e933b05560bc45a3442f84ba14ec29b8bbb0d7a14e45dc8311168e19fc962436b84ba14ec5d1853917720ab4320871d039607543898a1d06d62efc27384b3199a30bc8648b4686d7097429d8ba30a722ee415684d70d460ef494f42df8a7614e45dc8537177618bc318862d09aa078c28484af0caa51620e8c2df0a76097429b8bbb03a2149429389310a722ee415685351e923d1c5de8bf106d6153c362866509b654da1b5c09b04ba11046078409193e400c04183fe85bf097429d85371776074429283bc83a3074416ad1a505590746156825d0a7614dc5dd87b5030224c429c8bb90e3207440e58713085e4a5c16a867b06d60b7c0e082071e910dae0e184d106d62daa268c5bf0c8206f40e19133040a08241a986fb143a2e1c5e086dd114622b43f48803067e0e74155830b061e0c145a3442f855a097429d853717761ed40c0853b04ba24c429b8bbb252e54b416a85491f9a327a16ad51d0efe142a12ec2ad04ba10bc16a87250e42110426884b3093e12bc253918f0a1249a494b83b707ee079437885d109a64e1c2aa44d384ba1d5c48082ad0a7229dc30c8bd689a30ab412e86a105aa13443a7866489a30ab412e86a105aa1344379866489a310bc12e82ad088244c41de92970de246e225cc20f074510be29b842f097213445c9831b15c5134629b868f175d12e629b8baf085e097429b84d309a22f743a8874f172612e45ec44d1885e147444e880311221f7c12e87210a6e072c0ea868f172613449ec468f84ba14dc3ab8f9289a710bc28e825d055a))))) (q (q (q (ReplayFast.packedGroup 6 0x5741ed80e90a9215c48618f6b21663dcc20082a718f148ce27e84be88d700d4235926ea457530411b8df48c4b1794312522392f60a6c548520b8b5616b439e50c3802e430a904d3a126bd480e9368530a3d7076c0f590e90751451e8a382a1053e255a5cfc9c1053a2e7a4d0c29f1341474614e8b96a3973fec2aa85b11eed46be1be81c2a29b45344f051978e4218fa8c7d41b1dc529662d585b120f5295e9de8a5714b20d6c5bc4a5786aa295a8b3d137275a459a12fc25f0bd641ea8bec1dd0e4a3dda8b3cf810511430e01a83b5003a5464861514d92b60a74506514792a6275415189e0a25f18c424645ffa25e17fc982512f9e2a17f47944ad9a97e2b64150829f134d2b664df829d173926ce4d9912f15b144c689b8f80a25f0a745c64ef385420a8c55c4cd985a609d256fcef91de52a3e56f8a8f05322aea128ca95053625fa003c2790b4e33640038250931f263c6c8512da25a08cc11b8ec105b23caa896cdf91bfa0b6478151138656444a583d46f160e0a545c6425d8ea609724c2c98505260a444d04985960e0a744c25125a2ce14ca5bdcb7b0a6144862238b86998f153c663511386e24642880c44715a143d61b99000a19302bc05483fea18701e47b94de1846e3782845c6310efd288604c9396832325d4188897081e3064407881169413288450450038e461ccc310427b84f63f1a005c3370016094a7dec6f90ba13eee056828c9f3b02bc2f284571ee53e4e3a7905e90c319ac4304f618cfe4d42746c4f127e5331e12c88b299830b641678f9e8d2f040c278849b28723304265854f0d2d1f0e16d82748f7b128c66344559ed6103c74a84151d2e1f0c0418087054e31b43de84551d191ef67b587bd1d26103c74a87c30106021c20a8e97054e31b40148e8d9a46367c0fa815d22b5367e070816900c11ef620a8f6b1d2e103c74a87c30106021c00882a718da10947c8845b07ae376c3de84cf004e07d40708d2298fb3e4474944559ed611543de8e9308de38da3dec4151ed63a5c2078e950f86022470984551f22376c3de8e36952712bc34c84de8f873dac3e18ddb08aa105474b840f1d2a38dc5498d23004e11bc3de8e93239e384a549c4551ed61f0c6ed8e37046e17ec2078e95076e105474b8c7d003a01940338137152531f67b58e371bb6103c74a84171d363e6c012802f0f7a384c2dd8e8d1f011ef611b8c7d04f21ef43d78cd8952738dc1db82a701b2322c92b83fd1ef2384c212919d04f22a4a3e1c455081e3dac74a83b7082a3a5c1538f911d2638dc2378d2300661f0ca8892bd1b3e03646454d9f82724af23e1c4011ef24962237c01f08dd1a5e64881f488ab3dac2078e95082a3a5c34b8ddb082e3a6c74e84550f8615bc6cf8011011208b47bb8dcf8c1e4e426cfcf6b1d3a103c74a84151d2e105c74d82a718da367c6e78f611f263e1c7cdc5b709ee10027c9d4ff0b3e115c1ff4d9f9ed63a7422a86971bb6103c74a84151d2e3e4420b8e9b0f8615bc1db808d045a08bc7bc84f109f2367c91c8f931f06061400e4f93876e0a9c6368f9301c23d8c0fa4f93a5e640fc38c84e49f231094a814dcf9b9e3dac34b8ddb081e3a5420b8e9b082a3a5c74e856f076e0a9c636822b1ef213dc22d842707ee118c30b873d0cde16727bcd25720d20ff26e7cf6b0d2e376c01d840f1d2a3a742b782a71b3e0ff420085b729fe498c38c4d9f9ed6103c74a84171d36105474b8e9d0d2e376c2b78c6d09ee116c21384630c2e543c2ce47c3876e07940f58037010630c4278810b00391a5e7b584551b52008c20a8e97082e3a6c2078e950426367c041842918620ffc7c084f10a92384c9118e9925ee01b41d88e93005a1da43e186969b3f3dac10c8dcf1b3e384c2078e95082e3a6c2dd925709ee3a366488f7923d20d941a74d9f882a3dac74b840f1d2a373c213841b1b3e3a4c0168567075a084c22a8da900463a741538c6d082e3a6c0368e8d0c2e38dc63e87c3101e1da41e580ef244613042788f909d1b01b420a8f6b1d2e103c74a8dcf084e106c6cf8e93005a159c1d6821308aa36a40118e9d054e31b420b8e9b1c6e31f413c87c30f7a203c3b487af079603bc9119265098213c4119848f0b3e3a3435486349f2318d42474dcf882a3dac74b8d9f1d26373c2078e951f02384c036802d075a084c22a8da900463a741538c6d082e3a6c71b8c7d04f21f0c3de859f0ed21ebc911926509e208cca06941f0d3a3a326e7cf6b081e3a547c08e1300da00b41d6821308aa36a40118e9d082a3a5c1538c6d082e3a6c3078e3718fa09e43e187bd0ed21ebc911926509e208cc1fd941f1d1a1a74a7f4d9f9ed63a7420a8e97054e31b42078e95084a15b4805884d00224eb47c3859c88ab3dac74e8dcf08a930c6041842907f91a5e63e8e3688ab3dac6ed84151d2e0a9c63684171d36103c74a869709ee3d847c38f6b082e3a6c2078e951bb61a5c27884f71b3e105474b82a718da30c422a4f618c1e109c22c4c318e46185c7c884588d2f367c20a8f6b1d2e105c74d840f1d2a1a5c61887230c2e11642128f611d3241f49194f6188ca5162618c6971ed6103c74a84171d36367c29681b70a56105474b940d054e31b47b08c310e7a507c7c8c42528b130c62df872b251d1a5e20b8f6b1d36367c29681b70a5616fc3a68c310e56) (ReplayFast.packedGroup 6 0x428a1b9c373038a24721b9c91d06f21b841b9934d11d10dce39f88c9180e1e141b988e511da23ac3a1844b11bd0dce464837329c2052c17280150a9a0ed41dc900120ae4d041858723045e47ac26a8f948f0b22b445888da8e7f0dd43a8890d07511b861bc891d11921e1439f875106ea1b84191890d074d1cfe1da83b9119648e419190dd129a301c39f88e311ca24b447b94e1254a24d2471c73f089643d446f444b83fe013c225473f8e7e1d0c7fe88ec88970a8405285d921fa112c47194e1129d243610488e8919707fc60388e1121a245c10494e106e624543a088f1009e112c87589128897029422585d90542161c7da4785923a0de43c288e111a222c61b9832b20011e1648e83790f0a22b688988ca8f0b2edc48e46e19fd623821bcc91d203623241bc93510dc225441b8814b180e22b41ac8785121a437481688f71266013c1508d0e8f0b22b40b9838703f614ec052891126ca43743b688fb129a1e14027844b116122b686a89188dc34d4486a88c906e2254448c850f180e24c41ac817302620e2417281fb002a153429d80a50f4e1db40eb88ad0f3e1fb464790d1011a092c13a85bf045e1b8445c874312994d4688988da86f324743a8837917960ea40ee93511f1a0c8c8195351831e006404e9350a6cb0ed41dc813102664d7e488923912814d464648c070766117c2239296976f08241b98bb6a037406c464525998ca22ea80dc91d24b23fac80d5341929e1d1c4a64f9591f6253c4a688db1282161c7ca501ba69a301c47d883d08be25444a682a1088e170c73d437b84120dec80d5259923a006404e9258a6731d541b894d4a6571c841d452a58b0e4a9292cd259180e0ecc99585cf08be111c94b88e8a4bb0edc1dc925ca65720f41b887570bce43541c98553002a15442a690eb17d607640ee81e122763e3436594fc888f111c498532784aa09d2982c12b097d4a5e0478d8aa1db0d643704c078be20ed41db80b9087d23be477829d052222fa477c8bd052e23ba497c93b11d243b460384e1253e049491181e51bee24ba603d305076a0ee491c932709b6301a6fbc3b5076e179421f4c0787663b9c9958d47252e1ab48198ebf1bee39ac11c8c06a6570054033532789ce0ed41dc854d027a13543918733024a070c2ce930f84e2186a8b4c3b3076e45a2982d29f258b14444a344378bca10da78dc72b28b124be1d983b9258a4c14497892d0a22119c78d530587660edc1e09341127d4b161d983b507723c0477f84951b694a7e0c0913a929314642888948a52f0ecc1da92699e46351c1f18f00a4b30ecc1db889ea457441c7f4883c9e8302e47a05223840a04940df51ef85661c628b7c54b0b2a1b72827c6750606413c9c4515782f604840df514b8c72121a896c20906e606fa86ec37106462faa858c20522ad415616a8f769f5b08149b245758fd64c6a1f4c57507d13cc67d58ac88aeb00d4a3680ad0aea44dc812828c8aeb0e4c01a806728da02b4a62820b1ede0ed4a818f5d20d215d4192808522ed3c0e39e84fd162131fe37a86eb0e792c6e19387188e2b1fe438a914a87d300d41f48064962318d42464a8f956a0a5c5454a47a0261882430ca91052e2afa42ad22315c9212e2df9408908b2b2c14d8a8a87d300d41f48066905b0acc184482988ae18722bac5750cfe4722376cf6b054e3dba312d16f15cd0fa61f491130b0513be86e90b687d313bc5479299006a010c1df83b50c4a20a422080d908ae49bc1ec85750dda21145448ab5156e42dc1f4882a8ddb152c1c6875720aa1cf441686ed0db9211601a882908ae0f642ba854924de04f47b580dd01b218941058a8f25320ed4422861b0e521d3c8588f6e908b036430a85cf105a164c1198c7e905b04f4105873d1ede322c7f892591f5920a61058a8f0c3a20a4057827101d120a654784ef261249bc31290cd02da13641de8abf27323c0c78a44ef948e0e141058a8f108a4a6401a83bf076a44b431286210c36110406c845724de0f6409e85490aea30845888a9115ce2b442e787490a7642dc2ef8ae9105220b442584ef15c63ecc6458aaf07221ad44308aa289df0fbc28986b309de2154557915714752c4609e820b05222c8458885cf0636162c63f8f6f1916440c1fd8b1b0a6229241f785151e6131fe2c9823702da31fa523ca47225b0e542c143e9902a0fa2861c0af08ae03a2523ca8f154a1d3c394820b006a0ed4523861d01b2115c93783d91ed604f47b785492163322c88183fb0a62227a523c16d148d308658782911591291e39083b504164c245478aa50c2a03a48c68c210e9e00d405783d90a9243245bd8723116a00d410580e9015e0f647b58549219249bc870938525860e5454788452612403c26c84c70cca042c15c90b124560a441378a47231d42c64498395296a2b5ca60909f23de3c6284fc5191e2530861058a8f154a185407483b5231a4b0c9f44aa584e24dba547d013108b49a4975803500ce0cbc547874d006a019c93490c301ba4c2442284db24de0f6c21285491ed6174484f9324951f00d4033928f2612308442286af0c8246948964845a4d2430c220930900860efc6598c65154a4ea426d8a8f0cda42c4422881707d14a3e2ba8673239149ee27986caa4d3430c22b846aa4b33dbc39e81871fe1430e23580af006a0ed4a9384db0416)) (q (ReplayFast.packedGroup 6 0x365244dc3b5077248e40ba84de90f3143c94f894890c714ec8ef485782ea24ea3fbc3c312a11f7e28f851b12791adea2d88f4888f332c77543c3929e111c1dc8f5f24ba143c3ef88fb0d6e0f0c3c281e503b205d42a683b501d251642ce87230e6643542e7861a8d6f023435b891d03fa0d5418d910e8fbf111c1dc8f5f11d10f0e22383b91ebe23a4223878503b21f7c1e1891c8fbf0d5400c844707723d7c04e88c90766023c1bf8d7c8e3f0ecc1db8f0a8d6f00647f4809c8bbf0a8c14f88bc888f111c4a34451813a09d2223c45102ea00542a683b5077224ec28884470bbe110435b919d126243fc48284df208e48e411746b78bbe0e54464845b180e24149ff81751276080c2ef8441129e1d2428886b707660ed41dc85cf09be48e44888311074220043c3881921b642642078e6e8bbf253c3a486e11262215c2ef910b1209111e49d851106e62474482871f0dc224c487f84471fd2232238fc373120a2474288844121fe1f7c49844518fee25344318931180e4d041c3894f128e14dc35b8f69120a3e54464871f0536114443f87cb124d1fde3fb893110c74d044a685d9128e215e1c3894f02ea3da4431893a8fef05d41da83b919d21ccca2c4505876e0ee4286924d0a0905d60ba894e8fbf37dc0ee8c228f3703947dd476d8e9e173c359c0e50c350dd622d943a82f30dd438241758fee1acc1da83b91ed2250491c84d91222236c18b890d02ea4d044a6885711d205e43cd889b0d261614493417989b2236c0fc83b5077248e448881310d660ecc0ab804301ca249c8cd8ce9265905d60ba81f9040223a4a67891c82eb0edc7ce8931062e04c443c89470a6e406c6a787df22e608648238905014e1db40ba817911d2246429488b09a9f1fe46a789191b0a215c4744d85a74a24741aa93d89a9f1afc331939c921b136446d83b5077248e44888317026221e44a388c903fe24343cb9151124d24364648c550a6e406c3ef876d121a4aac0bc82ab26e224623fbc6b310f20ed41db8d4f128e2324838909b0fee1b8449883ef1e5e0f0449347f7a136353c35985cf0e9e116c3fb8d84a137426c6a78462a137353c00a83b3076a249c8cd806519ad41c6223894d08a6249a6c2c5e50c35353e49386b310f2251c1d983b5076e0394674893107820fbc77d4ce9876a0edc82b4c5f910e51da486c8e9203623240ba8c550ed91d9e2ac8767104121e6291925c90af14a41d983b90cc64c12425c2070136337a3fbc54d0b391ace359884b09b225044a88129124e14e4474894f1ed21d0480d854d11f616742c58857129a3e5443c88c9121a010c62f8931089241c43fb8813102e22643674c5f8766301c48282951cd924361058f950b163da41d983b519ae11047ba8911062a170c96d48799f2a07ec62a885f854243f242bc92711f6162c474801907660ed442b8cd70882217c46480531a9e0f044988c6f013a33a242fc3b704163e747ba8931122240cc34590471209215e49388fb0b1600541da83b702da01947ce893107823b2418d8bb912391ace4a7884b12a224344a386b30a6e3da43a0901b10ae25347ca85c310be249c43c8585089a180242bc857123a1d5c62f4857921a251c7b489510e820edc26c8941124e426c47d858b0d26226c44e88471006215c0e38203266623247ce893090af249c1ca818f0742215c1ab8c9d013623249ff8447180e3614498509b863623ea6c2c3b5076e106c1f783c108b63cba486c525253d212e42588e90256253c6c2894d06fa23a448688db002a426c04d92d300ce4b5284dc8e9213625443a088c918aa111ca6c88fa888f11043708446a26b015447d509b86160c7448e8ffd8eae3ff27b4c3b5077219a4335935e9b0b253c4938f9512a2236c1da83b9089a170c96e84e524722442647c3672269212e425895098ab02940518f689097212c48e835b0e8a07f428f818f07660edc46d894f063a0e7440087fb0f42222c6c2891918aa43b4647808d0b7e0b4c9924d8587660edc1dc90b506ca14c44a38ccb2281212e4a7874111b607e40c783b9076e147c8b48531216a24641ac8019072a0dcc2a8826106e2426c6c291071192212c13a4d85929a20f42e18f511b09426e28f818f0032023404e909b220e170c4a65169872a0dcc482801906e245a404e9107245625342e18e87052a23ea8b4c371072a0dcc48283b3076e45a491588c921ca0a4c47d4c8f86b2323c87685bf1ea14dce15982e2a6df20fc23653518ab24ab28efc5df23bd4a967f5891c87871d441e151eb920a0a644a64c5591d2315448c492d8c5624b286ac3b5076e42de22c846320af02bc21f501b870a0e2c1b989049f6b0f0485b4fa38e960a643034f958bb2176c7b4c931180e241264ec8e912320814092915898df0ed48ce808f11912fde2288c9c976f0fbc7d147eb8fd646124a1c1e90e7924d633a830292670b9c15787d50f5e087a496c0f7122f0cdc1588f691fe523fe18688fe922b05fc1a5407186e22faa015c071005511c629c853708e1244e3aa8fe4921b4d3448e48f981ca41ea47bc353072e2474475c7550749239647c83c111ed238e159830306021cac5fb421f8ace087a46fc72b0e05232e48b9239128522c61b7817f055922b641a843e8f0b0edc1dc8c6e8e7f198c38446e1876a0edc21b444b89c2491c26a437981ca) (q (ReplayFast.packedGroup 6 0x15402888bc85970b2c194836f91fa23740ba8015076624a403380551a550ca620c82cb00320ed41dc92390aa20dbc1b69049180e0ca2303c05311750dbe0f58df7076a0ee491c8329a05a05d41da86070652233445e88f511ca0dba194c175076a0a7446388bb118a0ca4461460782ea0ecc720455188320b2c1da83b924720054033855109c200643a9867502ea0ecc1db860701ce198435786132649181e00c836d0aa641222a8c01500ce4bcc2a8855384ca41e22a8c8fb02ea0ecc720837585222412194c05506510dbe0288d2c86530f0469642cb929a249c00c8cb32092301c26e83291b4a04ec10c83b5077248e41c88175002a0ecc1b7837502d201940568551144a1a8c1ee82cb0cbe07d4926892f0fbe3afa2a8c17507660ed4495893707823ada1bac36f003232cc82484dd065204ec81f8c07003205d41d983b5077224ec51286a306e90dbe00c82cd1b4905d62a886e106de249c4a6874b1f2a05d4233c8c90406315487e88fa82eb00640ba8551129a3e54370874b09ba24ec1dc84db12820dbc493854d0892154c303871f128e119c2cd8e7e8e3f2214401887b111615444a686e106de0edc1dc90b51232325c474929f26aa143c4a883571775154e2a8894d124e162447d4551803205d426e83b906de249c1d983b50aa251cca0c81650d4651e449d45518aa2110422d8df7013e079400c817509ba0ee426d86e106de0ecc1db8941127623241018e651cd2119c4a390b522761e1428689190a1e254435890f706ae103c8674551803205d426d836f124e0ecc1da919d12822094498417586de249c00a83b30a9a0ed403381750b36516a0bac1750dc2233418688d1124e0ed41dc92390aa215342a988d9002a019c1b783b30e3e014c45d919d11ae20961e08e628e3f0ecc1b78d108dc3006448e875502ea0c2c9779259003224746328373123a412418580190eaa4bbc00a892700ca05d446788cd00a600643aa836f02ea0c2c1d58cf703b6086c1b688d086df0c2c1b784198e3e24721b7c36f053a23ea1b7c8c911f60dbc824801902ea1064659829111fd10664668291119d0dbe0ba88db06160dbc00c841920f64b64399872520661abc1678da488330dbc47d830b003223dc1d9824104c63ba21b7c0190a9a166c83c820b015a0dbca74826b01d10dbe00c854d0b3641e418588f70c26099413183b31ea235f20bac419061605d41b7891c88930ed41db844108924f3c49846b79e861382255c74d283910662558419123a0c6445e805111e9106600c84190d4e0c2c5f644198616006420c86e11239106620c80150296018c1d983b5063223bc35b44ab883200540a58063076615341da84ab0b36209448e88f306321ada412c30b0e3f0064370c75517d912ae18580190ea612ac5f6891c8957106482480150296018c1858019076a0ee4187831911de23c447a8d1324720db447281eb1bed10661b7837286f31cb43824377852e41021b7c31911f50db633a830682eb535c00cc01906da110437093b08033215c0ba836f0032215c1bb894f02ea154c1d983b707720de4332871f0a5642d448d86471e210de61b6837906fe05d41da83b91e3640d21bcc0190e3e00641bc86fd0df21ba41bb894f02ea0ecc1db83b9123242d4296818f09564dc49be8c9d058e234c75c437980320ddc0ba83b70772023420c88250f12246485a852d01364a9488288c921b6241200cc85702ea00641b7c50f258a49741bc401986ee0edc1dc8019216a246200cc36d113637dc0ee81e5013e0ed48ce8c0710f2215c1bb894f02ea2464464890511c21afc00c852d06de4dc49528749052e40d416382d126764e0c48880430622461a00cc3b5233a00641d988cb11d20274637933c91c3215c4a781750aa60ecc332852b27662542465c17f06de488a44dc94707de24c243cc17509cd0db61b6894c907b327446d44aba6e21afc3a8943d06f50de63ef851910f223b21b6c36d06ee24621b6c379129e05d41d983b7077242d41b684ab107a232c2968feb26e22474163889a919720f425583b9076e42d442b894f02ea0ecca3c852d1fd64dc448e82c511370c44720483d89560ee41db90b502ea14aa255c85707720edc85a889a86db0ee41db90b506f2215c1b684ab107a226e96283b31cd520f61d98857077251e41db90b502ea14b42608175024a138a255c3b9076e42d442b81750aa6199441e86bf0956119c487937d11ce14b428d889a89570ecc1dc8e6886db0ee41db90b506f2215c0ba83b509561afc1b6883d122248e49be893f0a2214b444dc3b3076e3a1c7b88e74907b154c0ba836910ae0ecc1db91f721ca09ac87d8fdd11c2146c735436d895620f4488836d04ce3f7241ec17512221afc1dc83b7216a0da49be852d0e1112ae1bc8857129e05d42a983b50772199441e88cb0c8e170c745437986ee0de425545058e561c121bcc91906f20dcc48e89051fd20a6c4644379854647ac1bc88c88957253c42b81750aa60edc1dc8665107a12ac85a89490a5614144a847f7a00212e404e45058c8e3cfa255c55302ea19944a7885706ee0ecc48d86470b863cb21e1c0e50c3d0dde0ba893b0fee154c0ba83c30cca253c1d986470a323c9c4a787f70a32226c255891d02ea0f0c29585330a0a1c841bb44ab9ed21d049b184ab122122c67968f11081e) (ReplayFast.packedGroup 6 0xeee29e85411faa0ff41dd8cbf082e3042779c48d0c621ae43824a5d89ee48ca52ac74f2231271e52a8a5c938b49ac4e28357138d3b664868bec8cdb19b49a44e7f82da390273ac32d291537fe32a85549bef1d3c2e7893b0c3d37561858bb91101361614b829d152135b6314855b0dae169c32788870f7603b40054c0d82a230326a7c7571f1d344e098839899f3170ca4748e1a1e6238267ac03d1fb1067e0c586c906ca067a0bcc7510cc605e243cd37d056623cc43c4ce9a3ae10042db870699a302e4a624ccf840a40c40dd4ccb816e0072664c3810302149c91147c98a4a06043e4436786ce4dca663d3090876540a004c0290192404490240018002002408a43c799920f1a653c56f0ada3276020801c992f0ed4578818c99271af4381487b94fa21ec5284c8b970e2c2459c868b17212d065a093ef17652d1e5a393ef177d31be5ea93ef169921ee3a4887b062219ac97c4c578e661c943574c558706070a611c56f0b3520762b894c884bb159c0168279079620749324015802a0972569c01515a5301e00a91ca97eb00548b74bed802a44f25ddc01524692ede00a8cc68dbf005436f4af1802a5472418c01510611b7600a86dc929700544a546fb802a1bea534c0152985274600a910293670054a1f49a1802a42722e4c0150b9119be00a866e92a30054a75417d802a05f24a7c0152171253600a950692930054a864947802a29a24a1c0152911250600a93de927f0054a2b493d802a503a49dc015277124de00a938e92630054649492f802a4e52495c015191524a600a91f0924f00548ca4921802a462248ec0152315246e00a9122923300548c64911802a45da487c0152189047e00a811e921b00547fd490b802a454a482c0152165240e00a905091ff005467a48b3802a22ca47ec01520291c2e00a870a91f700547ef48f7802a3f6a47ac0151fa123ce00a8f628273005409c48b7802a22da478c0151ec9007600a801c8aab00542aa46e386b64c6c86386e291df161c5fd48ed81e623a63149226873308041cc48e78e5a1882472c1e7128523263a188c891c3144c5db48dd8bb63e8a46dc35b17e9236635e8ff691af0c9c8f748d58c722bc2469c7571f511c4e09f87128397072c62b48d18396329a467c1cb199d23360e58cd09197005482548c985364432463d073286116062528580918b514c616471183f21c42461c36725c91f9629c87e491830f8c9a148bf863a3b6245ec21513a10afe33c82be9177146ca55489b82f64fa243dc74925cd21e6395830890af11546b8483d815e3dca413c52705591d8e4388762904b3d8427247df8302149484247c9840a049c0df4785850e1c940ee83aa8e1b0d2c0ec932b06991b9600a820b0dca017c8c490b3222d1b9600a80e720b602ac85946e38dca1c3437144238782209c42084230e364bd238fd13125b1075600a81d48dc3131c84446c7815e46ca303c6990d421cf22efc1b50b1b01fc04e45518052159c11a92ba8a9b183430a94ec8a2f2ed45358517175d119e338857a8893137429544198bca0f263a986ad0c410ee673392df1cd50ede1a586ca876b005436186c72a0d0ece29a8d6c86eb07f40fd89a286e7143428386bd0a650dbe0a3867f26250cc64d983299de626844bc42cb8e9641da0bad1472299006669a83e31dd10056194801500320a7c47d4019924e005419481750032236c1009365284e1ff43cc913502ad0066165893102ea00641da84db065e50ac4a042cb86620ca400a817519d20b2c7ca80e512a2170c7dc948f023223a41008357013620f2198c329002a177c00a83290e963e5423389268653247499c80188597249c00a845308922322024c3e31d6d00561b782cb009223ec194894d002a1534117837511820dcc1db88c3002a019422d833086eb00643a980150a9a08bc82383b306ea24721d9d31d00310dce0ba801906e6247445f8c65043640b41968cf8865325341b788fb00920054165801907660ed41948927077201941e443b9802a153411783b5233a411c4888905043624140ba8019076a0ee449890410f921e643f0915d1282136c33984d511b604bc1008156865300542a6822f00320dcc48e84191216230c48183290436019c67b4419923a0dcc00a854d045e0ecc20c88c100ca22fc10d8cfc883300643a9801507660ed4977832900ce10621e4c3c908331ab4a2d43c982ea34321b7c927002a02f403288fb00320ecc1da836f0d5a516c00c829d065a24721b7c049002a02f40328175076634aa198c17500320ecc1da8cd70d5a34aa024c8fb00920b2c198832f00310cc600a854d045e05d41d98419046a3902194c75306624bba024c2cb065201241b783c9002a153411790470c0e10660ba83b31bbd0f2600c875325de247400a854d045e411c47a890b0c32240a024c329002a0b2c2a6822f00320ed435286ad083224a447a88d51216411c024890304360f246ff82431ba90f26494904712060ed48ce89210596242c10d83b30aa237e42ac821b02ea006434185610b1a090c43290410eba1f2497e83c88aa30ecc6fe441980321ab400a82cb0a9a08bc1d983b50832411c2a8860791f60154467821b11a115466fc83e31bdd106646e805511f90b2e00c832705950ca619488cd0c0e23521dbc3b7180e3e7447743298652230c02788f48653)))) (q (q (ReplayFast.packedGroup 6 0xbfc60a8554a17f14c42998af126b50dce1b9852ca173197c859c74d0e0542c611789d111e607d284ec01314d1426e26b9088a1330794842c1dd037d41de39587210d5d41c60d881a903e905260a481f4a0df1b8476f4f6f840a3dba82ac0c912ed41468a78c26a09719bc29f50498de21eca820c20f01d140ee10580e880c30184819c15d02d207d2485c90b06a140b66ff8c56a05705740fa502393a207d280dc6d50db63982201caf1080531be6378b90968f2d1c5c350159fea0c1a808c8f109a93fee4a585089fef077c0f880e89feb1c8c399861e9fbf0db4183856b0b2d3f764c382911345216e2d0885a9fb70a7c14a8b0a9fb324a430f4fd38eae4d2a4c1c983133e0a444bb4fb9a12a32cc7dbc56b0b39325e00980110b2a325a201c5b708053ea628088e49f4f32cc2ce856b0d193e8e09482e29f330d1413a4f97872e2cf27cacaf10a150d261a482609f132bc41dd43b5871e0ed42564f87941627e44ef861913d53df616182d32769061e0c3890f830600720b0c5e5272105660ac8161105e243c04e81a30e153dce6b58e67081239927b3ce67284a39ba7b2c4571f1d3cfe09f810a9e37077485f4f03872204ec0fa4cf5823a232a662c20b015a07d265fcc2d292917161fb86c50b8a10fa0a9c3890262054a487c82f121e027265bc4ad03c2529a656c03b006e07d2654c1e51fa63d54650c5e90879326e7b58eea991315647b34c7fa62a41549844c77834607d2636cdbd1b76124c6e14c53810a07d242fc0a50bb2217a61fc18b06a20d3c7c0936b2169307e3328c1f0c5a18bc30786170959307e83e866483c3078467a481d83c220722a6c1e10a99181e0f08606983307849044c1583c2482a609c1e11e052c460f08b10982307848584c0183c231fa451c1e111452f860f08f86963b07849274a6f83c2304a34bc1e10d2d1c760f0871c941f0784a1c49dd83c253d247dc1e1298d05f60f0817c905f07849d0463583c218d23d9c1e129d908c60f082308eef0784837473d83c2543a39cc1e125691cd60f08fa68e5f0784929472783c243ba081c1e102051c2e0f08ff48d3b0784811464d83c240aa321c1e10e1515060f0869c8a7f078447d453d83c23e6228ec1e11f6d13460f08f88897b07847be44ad83c21cf20fac1e103e910761c181810a4e44521ddc1e10c6a4bb210fc1e119ea0f62109d2670cc907ce95e830683df00cc84841e984360a020f0c1e10776471426841e184260eec268872f0a7a15040f0821f03de11640f48be106fa3f620f4c1e1043e30440f78c1f0046084c66283bb09a24a5424d8cad03d222343c9925f1f2e32240c78f9483d307840f783bb09a2087c94a849103d2150422c8613196e07cc1098cc51e3619349078683225231da0f9c1e10a8211641098cc50ab2156c65b8613197d07be0f483bb105e13420f0c1e103d24a6464d8ca903e6328420e85410c8507860f98ca1195207842048c1083c312b465481e90776134439c872703c215046298621187e31dc1d59399072e07bc64444ad995207cc6508407197d07ce958927519521ce40f9872703c21504074851c885f152c2cd43dd8ace2162109cfa3042630449588ca1077613447d4927d197e087c2038ca8843f1ddc0f44213877613442578fa3043e3cfc25e80230425087e037806d14dd084e1dd84d1253a3e8c65680f503d24a6464d8f3f07ba00b460c8c77196e08ec10983b10ed21ecc10f82e7059e31b20f7c1b91f2907a60f4842f03de0eec26884ad18ed10be0f783bb09a23004256842f047e314a217cb1d0e6a07a43938c150d5e10bc0f78f65077613442568a0f0a7e15044ee89d913ae0f0464d4f6583de0eec26884b1095a30040a88c1e982b283c9414c01877613440f784ad1801283e0f781e9077613442588a0e83df0eec268853f0a7a07bc60a84e083df07a40f7853f03c205bc2704c15824a14b258ecb1d1ee632da601c31b14b52c760f4857d180607840f7816f182907a60f48fb9163a32dc16b83bb09a21cbc39391c505a60b647b28cbf19121c0c66285570dae0eec268853d0a6214ac0c7849b255a32b20f4cfb9163a0b5c1dd84d105a609c48e281e103d206ec65b8f65182232240cb83bb09a214f494a8531095e126c3668cc526a232b27dccfb905860b4c16c82d71fb609c413287270e5e1c0c1dd84d10e7207cc0f781e103d21cd429e85411faa14c429585bd206e126c31f810b1fa13f6e16981e105ae07a40dd82d903e61c9c1d480e318a62f841dd84d10e721cbc0f9853d04ce3ddc9f58fd9a73a14c25f0c3bb09a214f40f081e903761c9c3978be092cb267c4b289ac9fa3329c2aa400987c6090c0044fb987761344256853f0d5a137a60cc3bb09a212bc60c4fa9877612bc2684fa3877646fc2684f958776134429e92b29ee70eec26884af1e7d3da613782e29ecb307c0108c009ec715248494f518d5a470a61fc16d0a7e1ab42724a6f99424a3461f49c7938e29ba5a5c31b16953cfe351903a9e5f0a6483f4f0b825644b25e3c01100c90eee1dd8f0b0a823cfc2028f6b178d0eee93a83ba9e173cbc2a0853d1e160fec79fcf6b19413cbe202840b1e7e3cbc3098f6b197d3cfe20687390e4e186c7b5827118213cbe7b58ca89e173c2c2a4854f12913c6e3138629195a4a146364f0b87763dac65f840b1941) (q (ReplayFast.packedGroup 6 0x28746458201296a1a2c1ab8bc116462f5c0538bb48d172d945b58b2b15fe1a2c5b74c8b99162dfaa5ac201073252d4640c7451901287650e8a14a9b30a4459149eb93be27ac50f829128e153565248291147515d65da8a6b16fe15d453590d116c953463848c930a59533e39881f4a98f2ba451d94c7157d532656b82911629531e1ad8446a9872dfc5878ac905224392a5fcc9723ed52d6591829115d152ae578863e8dc72ed45358b7f0a3e1b8a9cfd3c700224e7aa4fcfa9097d250627d85308e771cec4a048b7815202ac00e88b70902137a5b4c35516d144ee4a5801d0a6244ea942c8ff2509522681c9046a90b0b1c130548181ba0f0aa3bcab5160a086c598546f86fe197c35989a11445515e85a889e9ddf02141304deb9cb63bbc69c8deb0aa2386a822c37d222d3c9e793904518d9514e0818904a88b137c0b3815f04161b1c9119433215e4b5466f92090586246408590e1098e19ec4a4544186fa251aa1fd17b06654d3e9a78530a87b23c42638040a8730d544e6543193664f0a461c61b2796417c13a85e111860982a15c2d719e73b446795425a2b62bc4200542385564612853d00b25c6429a541c2791505499e15b88fe969f038406c81f48d3b08642c98753169e239c80180150d3a1abc3199388987730ec25643698ea62fd2163c74f06d21afc5118707058e198c933818b0a59507e3a78706a83b18c4085541b8bce52a2a07c9a117c1502604383fca807147416053ff893612c479f53fda666227a9f4c27101cd4f7e75686d71d891e5e0c08796a7b313cc29553d5a33a549c36353cf83fa0e829dec9a10d46288a211c6bf1445029e0538422a7771cb438345c98b9243ba91ac12100391e5e0f388e502fe48d2211c13302ae108c3cb439b8e920e6a9dcc11d003920b641686caa76b10546be53b3820612329d8cf03010e24829d7c38f27194e969e8812ca74313dc29545c98b9219c4255502d8bc2178c816539b843208ac9cac5930d39457e8af930923020f52982d305140e0c6c50c4d679e26359c6c7538f9a6a08f46f2538d80ce061c8194347868e0414160538b872223cc00e81f5020a0c229c3c94b17494df600b925aa6f34c2c2704d13958a0c4c59e43999a260e625a6c3cd23390e664fc839916994dd64ef8abf061e2a8a54fcab9061e2a7a202c413080a36229b9c4bd02594dae1599366a6cb2a8c5488add15a2110c34553638a3628ea9afc74928814d6e571851514754d4628f8a3a8cf719ec2bd450b8a16143424d9018873304cc1cc4941928200740818928a69719bc1da5349856a3cfa9a1c4db27814d0651f8a33062228da99ecebb1a560f947604a6d94da0c1a999c36f09c94cae479813906654c762a58664a62b0214819915a981b00846065305863e0c645c152fd8252250a6f3c029004e379a97cc3ff1f894bd61c8855522a21c9c9c45029a052282a978d03b22b50fbe19392ec83d30fbc0f452ed8ea62fd48c9861b0d5e17846ff52e7802208a2972c67f028e0c1c1618f60a5bf103c77052dd992614ca140c3ef05014b6e09483bc95532aa4562831115dd4b4e72e8d0f047a3742962c2c905a60c1295ad2f305b60b4c81f888126494ace2b58680a563082c49b49cd938a2732511c74f0e0528764fc8a1d13d61a2c5114bbf97b62efc5ba90ff16410f0e3a783c2a5574ff45304a139436281c4e488db14254a9618f831712e14a7e393894ca53b45441825173a2a242b23f1c1310fc645ca94cc5ad0d954a567f8916509a94a368a88308a2ef1ecc8bb52858b7a1552941c1df03da05ba23cc4790a6149f681c9180a4eb2abc35a8ae8a4d702ac932c0a9126d497e3a38692a4bb083c1c6949ea31701fc21f4f899f1212b228ec38f095a14748c55253824600728a6c72b24a5025606a80db123a02548a65259a75e1382247c103091d494e2de9150a49f46ec25f5235982a1b2a919c74f0c3548ae7cf9088a44f18d480c46b38e9e1aca911c1df03e2038a473c72111cd483e524851f1645482e0f083daa41332b41145205a3ee20bc0c646f78d3a08c2377c6ef0ded47de06f80d703e947c68a884aca3df0c9c6ff86aea3d70e4c1448f77006e466a8efc037045d4276008909ca39707841eb50b58a6614c424d90b4a37f46fc4a951c38bce0e4c3a9866f095946fe1878970a3670c3c554519b8d3a08ba0fdc1fb12f546566c38d9107c633928c6c9810c8e25fa8c5c6c30aa930ee61d867b0aa91ade35b84e6a313491c25f84c909c945de31a84bea23f158488f516f95e24e328b4c10320311bde37b84aca2bb36b475f84991d890f6640e83d8a2a736fc67783e31b693b1e6978ecf07c63b1a8a8c67d0cf215528a6c13903e9451e2db84aca283135c451513d89323c9289dc103097d44d634f86ab095944c67718d3507c23b7a896c11d123133d60ee81eb19ea05ba894c8f52171448e53782e2a233077c0f880eaa057220c2724d9f9b3e40aa88bc20503754456394873b0c35414e829811687a70f4c272510f9e524bc46a5510da82e4f92882c7531bfe440e33786aea1fb056c0b181f48033006476f50e987460e940ee90e8a1ef15ec47a50f3a5aa4b4a6bfcf811f8934de69b8d7ea1df42e486dc72b0955435633a86ae9a6f03140608d36a18f07940ee8951037543163a7893f0c350bfe10c85930e4e) (ReplayFast.packedGroup 6 0x2efe23e8f5d00312d1e04888c10136029c5dc826d1ed62acc7ae8b4716df106400c8ac8968f24044a3ceb11c7e090c69448c1954a0242345c92b1fe102461ec80a71772251c048816f8d8e2202048c94725e6029c0b7868b07b2251ca188f6b014e2ee42fa80bd09ca13045a3841914763ab46ba8e411d82098c04890791a56230470a8eb716d647646ef4b6b804e158c95d4b4789ce13947b592f3232644540538bb914863d7426a9417093e45948dd84a112320b8c1319079051608ac008854908024ad24a3c68b0c3a445441483d9014e2ee406c8947110251040ae9033125614c4a048f6b113d2d067b59324928f0f6434589470c3a03640709193222a20a40538f6b16720574819892b28124c9259cd15b27a2019c272870b26162a068b2818c928f4f2c8c9911506fa251c13a915b257a019c823803500624f1c397931328091a2e1ec80a71772172c137826720f21a2ca1992d501ce488c97986151ed650c45408ab3110205be10590af225a05ba559ca43154310647564a819eba4824115820b14a3139461d872b2529290e6f1949a8d17099c83c826f07b2029c5dc8a430d16525c8cf890108fb11f46e8823b1cb921ee480918e8d173dac8cf85cb07b2029c5dc8a5108ae183406c8a710d16467c43d4a7180ce139427380350cf6252433b8475261529468cf80a717723fdc9618a51206643244494a5180ce00d4a1d8ac910f7240452646dd90f61b72526cddd1c7e08dc7584a499d9e37847234a43a33e07544a3860d00ce00d401884e509ce19eca0289490cee4c4a363c20b24d642ba20cc6c708311a2e0ae8f6b15921a2c26c93648d171a2c93986e3854e24aa345c53308d73d5c6ba43d9814e4bb413883d90c1a172c2df8753014e2ee4345846b24464bcc13782671ed619bc8819079095a190432a866105c21b2c299903f09c21b8c7ae84d509fa240400c94c28dc724047c381fd0dc62a9c1898b388dc71b8c02a8d28946b344c50849b3863250e4502492fa3662792235c3d90c1a115c2e580a704ce441483c919f08d6119a345c5cb0ea60df43379103220a26cc33093c319e6403c95c80330af50f663a980a7205a1882163c0a9262907f69ba8b6a83d3173c1e140a7814e1d3c2e78f651fd20c2c497857d0d5a50fc1bf83c308820f6404d82c704ca0b6483c87091926143c29684d919161a2c0f48355177e07f4a1b8c6e87b324bc35680a70b9e3fa4a7f837f287e082c1ec8f51215e4b548228cdf04ea02a4a42492f8eda029a43dc29106b60d5458146dd8522290c1ab8a4c8cd307f49f792870cd22a82363ca8106b60d545594419948228d451b40a7a2f61b741ec86ad014e0ccc0af8a7104ca0b0c83c90090b3a15b49c989050832060c1a544198dba029c538826520f240247b5809b120210645848abf1672086c6f24419814e29c449786dd07b21ab4199826520f216742b68f6b04161b1ca7f8fcd0136240420c84410afa0234185887b03fa2d1c5a08a4909b232043458c6f02e60f045b78e549493026c299844690f7294451d8a49043621ea7c4c51b0a3e2f3236ec0a7125e187406b93cb222a026c046830b14e2441c36e8b1d02e209947b5907911860cbc161834d1202394c7c48ae9143a2afa7c4cb6f1732162c7744b6f943a536236eca71220e029c497861d2796445404d943f0ea61a9489a92d104ca3dac161834d0dba24a44808479088d29c613680a6943b535498d81fd0a3e44424f5c2b9069510668988418925f09c405348c3976a2c3c5648b7f14d61d1428f94cc850307a41ad8b5515d22f045918bdd04360a4414041e994a228ec5388a4929aa07a453c457585760d3220ccb0f15922dfc1488e5287b305b4356943e814f029c105816d02ce42bc8618cdf25aa02a416990f307b209d47b58f81113e4d3c85a90e287b3029c0b68f6b04ce082c86190af0152496c073861302ce0b4c879910701564b5466f815f065e0b0ca22834b12321364480810b07ae006489294c287334db447f40a7a87e1d4c35688c307324b54911943f08320b4c88380a70d5a1d4c185892f0c364f2c13a82c30bc23dac7be824b069e00442ba890107b20062497c39901ce110496a9223287e10641699107014e4edc3528753061616fc2e59433226a1ac449784d71902322c50e82671ed60b5c161834b12022dbc2879177097e1b2c27e94c31afa01542068d40925f0c2c29983bd16d6099c16b82c30696240449789eb00aa34d24f5c9eb141524be5da8a15174e2dfc0aa8a6a873350fc35687530732230e83c826720bd0e668ad943f08320b4c05386ad0ea60e6430d82751ed63e04a2b93c68733467c8ad8043287e10641699107014e1a7c35286ad0ea60c2c7b5925b1186135c9378c81125e530c8b0890111520b5c22080e101b2183425f8c8b143a119c1cc8f890522483c64651618ea6458430684670a3945869618be9002924be34f86ad058624ba461d3a51da2230a20cc457083132069b28ac896df3204a5a8ae900aa2ed25b5cae913be2b5c55f8155147524be3a9892f08ce250685f894111c9230e461853313d64394a6a932f2991230e5058a61265e2e2a053d43f0d5a1d4c103837d2862456c461837d2862010c0ea8441269a081c9ea943f0d3e1d4c18585bf0c1a50ac8b084d7280a1e5c0bf88e50a1e152c3589027208e))) (q (ReplayFast.packedGroup 6 0x51ba0f4c9a103130dfc85c40918036029c04882b9012e0b1c1fd81890272250c0f480d708ef167408e8ca683130fec04882c70572025c0c480d707b30f642ce42c78036173c15c80910b2a0b1a1fdc01b0572173ca4042c784da44a215cc2b9014e1b1c04882b9058e53fc97984e507f6404c418849c87f70b1c15c809129fe519c911801b0b9e1d3c7b280a708ee12b435e83fb264911de27294ff10610b1e15c809128ce488ca07801a8573024400d85cf20423dac82381890c1e038406c82b929fe3edc39a82a7058e40cc777837f04e90b1e8ad8b3904c20e0c13a42b993421a8c9ce418983d2006a048c76d003706242a982b90122178c00d859c85730244804801b014e2ee415c82c7292e029c5dc801b1102082c0c48097012211dc06e80d70942250c09c84bd0e77329c2ce4477814e2ee400d81891102025c048861f0e523daca7f86e500264ac406a8ad31f863e74552887a858f0244804801b0312025c05382c701ba035c2ce856d07b204e402092b087b315ac2b684e709ca23c426a8477194d0b1e0c4809105720994804801b0136029c99f8f6b29fe16742b683d9233a1b947e68b7b058d0f66048801b0b3a15b4a7f81891ed63fd41329009012e026c05384e5169a23c47e69313058f0b1c9078ebe83ab04140fa401b8312026c04887530b2a006c1c990790bce411c0ea826b0c3e53c431194bf2385006e3a980a717720ae47b283d900364dd426d8c808037062400d80910c1e1cec1ec875305723d947b585950136029c5dc84a10d362f84426826d0a3a25044808446916f0c644e289b28943164c11c823317f1006e39d83d90ea60ae404880a71772187c25086a326ea416c78d86e501fa006a250c189012e1d4c15c8f650c3e4eb42f0873b07b202448048f6b0b2a029c5dc88ff1bfe22dc10584a0916f03ac85380ab123224dc8cc82bd24b11cee1ec8753057206240488097014e2ee406d80dd01aa187c351873b00be4dd40c480db012e024415c875301ba187c06a80a717723dac7b283d90d461cec02f93ad20121286250887b9ece08cc6f944a1a7320c649f343d98ea6024480481891ed6165404d80a717720f6413684a10c1e1a6c28e8aa112021a2e71f8d29046a3772250c1890122099413683d91ed6165404d80a71772446c48583b687b31d4c15c809103123dac2ca809b014e2ee406e933f0c3e178413682650aaa15d41dbc9011d590b1e70a8f6704f2377a15cc2710313024415c9489012240240c480e7057253fc309861728ce4bcc91180a70b3a15b42b5873927260f6427384e514a20edc26a82c704e90f661059265215d0ede0c492230122039c30b82b90b3a15b4a7f946725e60d9452842b99ed602440c480e708ae1654a33922317c2213430b86130d3650c44a0889e83ab096483c41898122029c5dc9021208e06240ea82751ed60ae4a7f859d0ada46747c083b71102082c02f944102ba306c44f8faf01b2533c9a743b7814e07540c482751ed60f62163c4a1068a127c17142b9812207547b59021208e06242ca82b90c1e09d43a9869b0a3a0b1c13085b9168d0d3e54f89da858f06240ea82750ea63d947c08f6b0022456c80784dd1da2227a15cc75304ea3fdc961861f11fe2fa416393c683ab06240489021014e2ee42e5860b0c2618447b593851fee4b0c345834f1102291c617859d211a075481d86e502ca15ac39c88c104ce0edca4b8aa505722d4a1dbccf309aa22dc08483b68573137c43d82b912012d4e6f482331cad2a965a9939890f70d2c17184af10f50d3e04881890b96182c309861125863dac0538bb90b2a0d3c9a581d5217e21ea345c0910c263dac30885cb014e1a2c84688c111251a2e04886131ed6029c1a7889283130624048826f1ed6029c5dc8aa511020d9410590c329fe306c30b80d902ba3dac2ce82a70d161ce260dc8c11f892a9604885950ea609bc7b5837d0d362a9444f8fc50c1e2502552c09104de1d4c7b285951ed62134552860f168d2a967b2861f0bc223024fbc319061a27da0c4c09104de3dac0538aa508ae036460d94ff031133ce299853108e61364a5b4189a64a0ffc1fd915b0312322e1538d9e983702442ca8aa50c1e115c1378f6b014e4c944268b47854e2f82552c26f014e3daca1448c1a1924bc41ff43d9a852306c992434f8b2a184c7fb85cb21920d3c81d919d284a4a3c29e434fa4b64324978428189ee49ca048c0a717720244836834f0136025c55283d9168e230430e8829279611041328f6b24da0d347ea828111020b344a142818a620a04a634b47814e4bb4460c271069f029c5a383d911824b549e58091069e09d497680e708ae3e047b592f3059a40fc6ea9324968f2304073845725e64b5404880a7177209bc1338f6b24da0d441a5927328620b3c1669077207e2204298846a850314c44a38a7105024aaa538cd311c96090c76948c181220e3c0538bb914e2230430e80d925da322c44048c1a0da467c1c780a71772099c5a388c111020364645c05f271929c604880a714e220a47b583d904ea3e049924bbf8ea61aba538d06d233e0e3c13388c101b218345a3938d00be29c25a3c2671182036413785cb071e19bc8b080352719230647392c327ed0f661b280919182024404d83d9014e2ee45a394a5292e09b47b58901177d31be5328315149d) (q (ReplayFast.packedGroup 6 0x298a43ac7f510e90c3e14c8a85061e273a54ecc570bde37fa4ecc9d9153a0c3c55b4ac7958e2b126d2c357155d2cd64e9835713c92b1e14c8a9693ef48042cd434f869e27dc59a83131411186630c8ac696b70d6c5ad4d9f8caa315a698c6990d42344e60a85d099e739046e9823b1cd9331614f89a2964f03949fc4b2583be06ea4e0c655180d26fe8dc91629313139c9899405167109464c48250931726fc14a82a1131526fe4e08293164d26264df8295054226224dfcb25052626fa128c25115d53296498843c992f24341464c8b80ce139433f930294b3296483d80e50ba132069e888f3257a52c45344c1b863a2baa606d30529452fe68a4891a97eb16242c28ac294974b841488a4a948b4b8414a8a4497d33cac24c8f2297734684019919f015a0a2a5bdc2230aa92d9e8a8894e96a723cc1804b4d803601a25a5c94f0cfb19e433e894923252cfe1b883329617076c0dd43b58ea60ed2361c497181900ae1d6802a82fb08140be4405888210122bac6c30ae917162f485c48c770e4c66243478c760d1a582c21927292be62bb84ac90c70e2c4314ae187123292039c21500e52b6e00d931895a70a8ca1a4aa58542532a54fc35922552a3624f91c0950737cc6f884091ac529464a488ff0af5287619b88ec93b73e2428c8a7e93673e2453a4983863e269a05dc0bb03e925e60ed90ea9183230475f491d96962cd418a8b8e92171d5c7e5473b930a2ae44bc8297151918665868b7d0c322cfa23ac98305260a745824457978e027217bc633283907ce55e8a8915560bdc55b416f80ce4f440c6870a8037006c0f9867502de115c04b83271281115e0f9801b08ae05bc9798b1a88af006c0f9867502de369439d41f3803607cc0b784570b9645449b34457803607cc0b7890b123907ce0f9827103e6006c4d989db08ae05bc50e847488ef183c30b88e488eb0e4404b88f323ee026c27284e708ee3d840c19503120a48e4113847504ca3dfc2aa4a1d8036276c2f391492a120ae448d49db803607cc04b88f302de0fbc30e49b383e609a483c809b02de006c485861d06ca11de06f839109ca051c7b09309057211da4a0c8f30609242e0f9809702de006c47983ee88ef4d5c902441388ee104a43dc90b15d11cee981806683e707cc39d801b10f6172c979816f064a4a720f9c87b003607cc0b7891da3264d9a43dc73b01ce115c97992d502de006c1c8887b0b9e172ca19861504de099c8a8834b061212b4a81839109ca4d5c4ee86ca90f71cec0738f6b08ae006c979816f03e6464c1849503060a0b4c43d473b8e7624742e5801b02de05b48b9491d8e76006c0f9816f232605b4856473b83e605bc00d915b00ce4af447993032302464c33c8948880b10146b341f382de006c0f992f307df49f42ce41f3803607cca4481ef1f4d07ce0b7801b03e607bc41241f383e6006c307914900cd07ce9c2816f003652240f791810b3905be00d839103e605bc33a873b123a026c04b80d701be23cc0fa8105120a0fbc3a9860f192e12b248ec73b02de07cc00d867507220fbc3a98bf50c1e12b439385550b721db616482748e7705bc3a981f30036499c30f4307a452171a0b7c1f3003605bc183876d23260acc105873b01ba0b347ba473b84161cec85780ab01520b0c49b473b82760e4439d8829a58a09d23b6c16f003640e47d3473b81b22d3c4958085123a2d9a221c4951e410c1e0b786e5056a006a17bc44321fd05be0b7919d003607cc41484571fea0bdc183930920d2095c01f89108d3b35ac73384151cdd0c1e2b683071106050c1ed42f785ea0bdc536416f8d3a006c15a8919012e23cc0f982c302de1cec3b6490ba6a22b9c51d8abf155e4d7c0b98a1c91833aec2088ec282df025c479839101ba05bc80a476d8586006c34e809711e6026c0f983910c3a464c8fb8307020a540c159876c8d3b006c161869d207240aa34ec2c303e6006c8c9869d25e60c1ca818f6b059221ee13a8f8127f92136008822c8d3b4af434e476da6ae063234ec01b03e60b0c8c9915b129d128656d8ab9063a276a1e1c92b20b507ce25083c300360e442e586b30ea607cc1359079012e23cc8a8830722061a7431980df01ae252438e822712091ace3a9860b253d128600d84a103e6006c04b88f30b9645442e78391056a0adc1598905129223fc11386b30c2215b452846b387a615ea2a9c60b0c2215bc97a416f81b60354019816f03e907ce00d81f30943082c09d85cb22a2173c1c8870f064a0ad4159894911fe425437282270c2a12b436588a112424ac20f9c01b0b9645441e184a103e60b3c5df44a18b9645441c8860b0c22184c3939385129215bc18341f38786006c2e591510b9e0e4415b82b3129223fc0f9861509424bcc183857914a1128600d92bd116907ce00d83c30b9645449c281f301cd127657c8b0b06b2291223bd02906320c7c5cc4413957e2b9c18e89de87f734e472d82431de90f0e00d82f505ee172c8a88a6c85731394a0b923882df041448240a79c2a3adc5418dde81233afc2098d748037006c2e782b90d66522400d85cf014e2ee404882b90d660f0c440816f012e037406b813908ee250a0b7c01b0b9e029c5dc809105721acc1e194ff06fe0394440816f04ea3dac02f80d91f6e167439a8faf19160982163cadb15c22ae215cc01b0b9e) (ReplayFast.packedGroup 6 0x377a508d0391f710746a3a81d08117022c49e8c9c940b44044bd49ff8dae4ab24e6cec328023aea4e2c9c5139a28441aa8a048397296c0e5492f946a27fc4974dbd8b721b2a106c20d0eae0e9a6bbc6fd0a65359e00d845a832306444bf4d61887e116a670c43d016e4242645cce11aee391a5d0c7390aa92d565aa89d6968b0c4c18f8b4496c3254c4bf831d12e92d5654d831715992d0e2b78e0493eb27d418a8a18860745441814b39a7124022147c1e5051d2cae0ea82c086870d0c0c64b0b8402509a57fccad212102460488eba94cb12bc299448f8a62123c25f48918832295c44885870397072c5b083591741285e9f0890f069526be2e190ec9333066c6b048bb9706161c5c0415382a60f6a452c8a506ae2d54574821b164522965578b2b04362bfa448c41914ae161c52d44d389a622923b3d121134517a64de83571331134e4d78f25082a363a202c4051916359a25ac8bb14e905be0b78d8f033635720e5ca5b14c905be0ce81971b79054e7f8881c81c317443ac8c1481b7078c5854025804a019e7b582a6804b038403480db00364af40b782db05ae0e8c01282651bc500960708067006201a40b782d7257a0b3418080db05b60e8c17082710e16068c9d28491021a05c401a802501ba006c021815303963dac1329391035e32fc8398b388397010c034801b01c203740338025006a036c385817102de04340d18031274a124413882db05ae0b8416683a3257a0c040a9907721de12d4a0c8265202e0d3444841538396167c4408e431c8e39447268e4f1c7e38cc1ef85f90dae18a45c08a1716861d9ca16841f02a505be7b5816e887310e461685e9192105be269806901c205bc00d92bd04da09944898de3a0c6160a269c16f01c201a406d80670e1600c401a80dd00364af413684d328321ab435186a70d364e441b682e3068e12b2269c0e1257a01a406d80670e1605bc136891304e200c406e915b16720b6434f8f671f0e100464884ff2616134a59cc36d06c7405c720416f82de01a407080db1fca01a40b780e10136036c2728de3167203841b1826505861c326f1c7230cfe2cfa0b7cf6b1c7205bc03480e10136006c2cf8067006a036c06e92bd09ca220c440943b2752378c7058733167105be03480e1013605ba71ccf6b01c2019c01a80690036167c06e9419181a026c720816f89ca0384033803500d2036c95e915b06664d5c7b082b302dd382e12a9062835f395c73e8e391c1635b473d41a7835e069c0fa4c6d8e6645325ced0f5013928364dd84e293db52745ce89ed052228320eac10103a9110e7938c6d0932110a5cec29f28c90a963e782a48f6f2e743db4ff79aba37042078db697732ee496c4fe5871a12e497790f506c61c8c59c4eb19f5e10022d9ceb11cc915062d985b70a821f327e5c26321d13ede3a686ae97d32fa46df4faf8b66451a7cec0af20813df67be94709f0f16cc2db91349efb13c4a3c4f6589e21222645cd8b081a3c22640c25525b120f693791c90bda20f260dc73d23351c7e1c88675182903867b580e082ff17ec98640e1969a05fc034871f01c2456c9e892bd1232306ca6b8582989f197c3a685cd2205306e534939118351c7e034817f01c22d3438f91710b0526fe97284e48e3f4af40bf915b00d20714640871f25b2220413393248b6b2aac14c8a8682ff03841f493d122b601a45a689bf05b20b4c16192bd123233647698fc5113e2fd466c82c305a6377422c87330e5a03942da893102fe11e431f4bf5a26e11624dfc0e100d22d344df832d04ce29642c149bf81c20fa49e88069169a24645938bf51fd226fc8204bf5a57a2096161882506652e762c58bf517391ede5fa8ac081c3456c0348b4d1eca03843db8c8b1d6239940338c4f1be24e4420082a70e16140c5f04c4f80d23d9407087b719163ac47328067169a313c3858459257a456c7ba93d1084e119c7be85bb07ee09d41b2837d03193df603492bd0e3e456c200866f1bfe1554a1284ff031618fc8f4876c9ea31c5c8674c8b80d23d943db80d922b62d34a938b2704de019c8b185af115646e4337865f0e9a1af438284f10a464de24c4c74d22051ede3db915b00d2019c95e803113123ac47208e6522e23d44440498980ce00c401a92bd0f6e01a47b280e101b2456c5a6826f04ce45c459391630b5e22ac8dc8b6724da1af44408c4b09ca26243918c3a8f6f1edc7588e6522b60b4c16192bd1da633623dbcf6522b62d347be85af24b622ac21387b7237219bc3a686bd054e12b23dbc0691efa2d341618c8b0f6e46e27bed52700d23d9406c8b4d164e458a59fc333167e3f927bac42523ca4b3a7b2c06922b63dcc34e925b169a549c5938c2c9eaf45947c54f5196ce0c042dd876c9e430e448f849ff86320c344ff4eefa29e35fa187c30f26193b4e8b38dd49d633ac47374a4b8b9a45447684a459496291414f92e09da303946004bf78e8e2fda758c40f1ad5395629381c2925f24bc51a4b7b84b22dea0c2c2c905b6061270ac37f21dd378633a89109b3f07d4141836c983729a46cf8c969123393c7238e4d1bc238fa434c86913c2306c5604869912221a26f8c5490b3537a61678940998b0a846624b07960e521a6f1d15b27a229a49d4417f85a609d47be817f1ddd37862fc8a569bbb116421f8dd5a4ae10d48f44a4b9496)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x61605381850cfa242c0e594971c16072e0c281cb003620c65218e411aea20c44bd467d8cfa4252345cc6f06360c3452943518a5e110a0e5c271014e061434581cb0e9e061449d861a8397029c818890b030a099413693cb23260d4484a81cb156524f62d385a51c311b2648580a68d17006c04e807900f6445487e42818036474c8d34185814e0614109caa1167906160c282db0502184c0538185025230bc30b82e1042640d43848c930e56548480994588427029c4858185023a296c508859d0d16029c09482cd0ada15ac6178435205e51620c2c0a71f72029c485821303090d1667394968427382ca4b41858502029c78d92832062185c109837f06ca06142ce856b0ada1ce47f8826d04c6137ca2c84fd0902022a0c2c21306ca0dfc14080a71e364a0c8188c2f29fe183c30b84d9256612b4365859d0ada0b7452e826d04c6022c49e847b0309084e14080a7250640c46178617068a16742b5856d0e721b241718213263a1ba435e8281014e3c6c7c6861329fe185c00d94591de6005c13084508d9351648dd86c927e50d160538f1b1f1a40c4485801b068a0b8c34a8663093e3904756849d04b604e40858ca6893b127420c4345814e4a0c140860f0c2e405426c92b3095a3c6c7c6861329fe35a413a83451b7935a614094ff014e4a0c26c860f0c2e405495984ad1ad23c6c00d921908b629bc21f86c91f8535a6309860f0c2e006c8d38011002602747cc8a6e9a6f23d438141e183c207d410f80b30039338e69b80c50192338a49fc74f127e187a652cd691cae030c6874281814e242c831828120b62cf400d94a51c1606449a0844f252d28d66ea82748503418c83c8267117209bc2e78c8b014e242c00d828102520b847208a350e764634762428198e618443058f1b202a25242b68739194a0a0259ec37d167941e6a149063814e242c138826d04ca37dc82d933f11721b74550868b8d16072ea4b81cb1ba3374411f823319f52a860928fa48dbb4fdc1a682cd20611a2e053890b00363904550849d8d161b74a0882930939416e84a86790ad625247fa5047a2a24252140c0910502224a601c25b069607946534b3d824a333a0e5c1cb18060c54637921516793e9604c8c538272407a040c08118a5293e1898a4e8d871a242ac86c29ed3443c8ca841724d10f561ea83d70a9248da5b0c48b1449260e4c18b6098273f344e64b298992304a1dbc6631f49029e0538753076e3da42e591030ea6006c8168dff0cc22ca43104f69876e029c76bc75300364d8430d4b2988ce2ca422d4ed5885207d2594c3cd09c1280676b8edd0db23b524f8c9f106320c4c59449f194020c344f84dbda45a29ba6d8c3451b79358621a852a8e3f36c40a88d38876f029c1db836d03d60e442ca81db03c6220c90587530cea24d400d82b7129a23fc38f8faf1ac2187a1dbc2a7208e416c1db4ed3a37e25d21dbcf69014e006c2ca83b70c1e184c5f08af10d3614fc35190470ea63b4c1be8e4105b6098c45c93251f5e253431a8a25274e1cea6b9cd731a521a2c060897a9ed309b482380a71ed20edc309869b0b2a183c29f86a320c541ce7308e5f0daa396a6e8cdd10472343a831c92f20c639bc738906d8dae394a7b4c26d1da73b4c1db44339f5e3f0a0a2c14508653b4e053860f0b2a184c34d853f0d463b0c9ef8a3515d10ede82380a70b2a006c1db82711bee172c33786b31bfe14f45788ed3202e41cc7b4812b20d941ce497834f0a56427c7058a3ea0db0844298840524e622ac00880b3010e45049cb4ed39916006c76943b7a08e0edca14905b9c164dd2812c4c727810ede053801b0ea6187c47f85e11f1e4cfc7fa90470b2a37dc13683b69a07110c1a743b78d46416c1db809907fe3d244e69017125e3d9c6a18d031dc60e5c4ba805113a90ede3518211076e24bc8129063a6ea340e11f82331a0633ec36b8d04a04b405ca399307204a4bdc9e093a3287a135c31f834f284251e282dc36504ca15d2823d339014d40ae20c9130814f01c4053902b110122b603c918a814f029c72082711aea20c44568a432083006c4bd48ad814e006c30988ad19163b4e51a897a8bd317a44d148ad84e2029a418c0c11a550f660448ed2814f006c03880a714861874720845b226e11d44bd8e0500a234aa053c3d904c620c42fa859d0ada39046ba8d2b0182029a418c26d07b3006c1ec8275115a185c30784e508b644dc99285bb24ae47a44188fb2915b0f64a144433816e4fb21ecc4330036116c456807f08520f62456c01b09ce116ca7f84e50c1e3ae424d859d106215b445644339fea4cfc038801b09ce1394a7f88c1139a126c6488fc31f9a14942f28f8f042210cc39484cf1ffe07d2053ca35014d40ee4ba896106b62602024cec1009234aa51fc44f12f528ce51f8317146540a604181f4a02b1c9c3d982e2a01f12c429945098a66142275cceb91d853f960388c0c950b00447cd4311852e0c445424f87803611d47204f278132253a75ccebf08163ae273ec82f0139390e7618ebf082e35d259ac8f527392a3e59a89d488eb11d454744a1894250bc504831f171d260e72183191305390e4ab831b12b938e62f38bf89c17382c119823f19f9382e68882391ba52a3e54789769c0b275414b89ce9bc704843214c9d807e253a52dc5e717d928d67208d2b046a) (ReplayFast.packedGroup 6 0x2fc41e988fc94db4bcc536498b84ce3bca4c0c98b152e2bb414d89809bd73d848af4a83a5ae2a0a589cdeb1e310f5ea6280b501720f5a541cb130a2e118c66b946104ce416c984827110aa46e47d58a829627145c231946104ce416c589933927d52c4e28b846319ae5184133905b27d6444c27384e528be131c2668b1305ae12fa589d3eb071a17341618b12a0b741a42308ef319ad36ce25191c099c703240628ce492b714545ee495592b60a544aa4ca599c6329228bd2d70a2d341606b9162980f23c40d24b3f83ca10fa28bcb3f06e2145a5d2c199033a36ca5c2c8cb050d28e610486fa8e6f08dc1218d0487670fec59d83b304862e1228bcb3f0a2e09c492e4517967e0cac16c8b3f065a0b5c39b91fb2402420c2318b3f064609c413391b90a2e38646038ac904562a0a28bc4e7237217448418463174a1c8c51c84bf0a2e3c4a51cc4e709ca17442d691b923f6480484184630b7e4d3c24d81e303ca13546038c7f150628e25d2c5ad071a0ea460a81d9269e462239bcb3f071a17343a883a903b62e9435284e509ce1b7439b9174974b2cfc3a883a903ba076c2e68463071a4ce419184e509ce1b7416b827104ce0b0c82d906326262e92831c5cd098e2c4c25f505b8b9a139436e8f5d05161354989801122ca22ac2024a8395063dcc11b8f149463023c5184b1f85420a4c58f4e699cd239c42498e6a849b0cdc126504d9442027281dca5904d6337a815d06924ae3d027d8ce6b092a39a27d2ced10dea1b7259fc267167d3b560d29524967f09c459f4de3a3f648043bf93f9087d21ee20c887a9b7b1b9c378865918dd144610c85931bc512d628884b4967f36f41378ed525aa0b0c1a582d721e63e949118a591f622cfc7ca85309f6343cc7d88a610b060eca7d8cb01076629aa6deced505ae09bc52c8dbc967f292c76886f50d3e2cfa6ded0f301ce11042df8dbc960329141aa8fb1120e0a445804fb1853e16d27cad201237242fc7ca4fa59f4a3b526decdbd17613e9607392f325aa488c0b593c4995b41a456d40bb995a0be405d4ed59daa2e0656489ab05420a745c04f9994ae10644d482a113293e1e11e8dd29de741a4a8188b329420a1a76ac4632106399a28bd1650a2d395e735948d1ad538660f281dd037503f614488b3050e1ccc39688cb01fa504a5adc8cb1eed2d1e041925a938f49b412d8400866b271c5a38b5b066a0d644e34deb9a9a0f947954dc9a61208a4a548037087d36f65bf8b0f214a29aa601c34b03c6300a665c0b3199536960938c5486f31c941bc4d9983aa29ba282c7230a0920c641889609ad346041994ce7a09a49ca667c3cd0cf531ce243901926fa4cd2637cb0511f930fe6488ed48233176c08c4bf78a6649345acc167222d06960d681a503e918e6375863924f52c4e6008909162528e64bb8acb14722b345fb8a8a965b15ac6004a5394a62d641ac8b2c94970e4452544099e1a10246c84ba58e0a1cb487b4b859b92065c6cc4b6997f62c2a5b0c51b0a3229025a3cb6917092cd64e2841912cb015402789648f471e8ca134afd971629d41ad8bcc95672ba46d28abe954349b49f9834d069618e499045118a22146c53c4a73820e29ca418c98106b225ca066c08f01991e8e83a86028e6f195c373881d11f91b7639587330e6e30ea364c5af1749186619280248b9322ac296840482fb088409d817d203d122610c8593036206a46568351836206a460c41e99a96105c67241859f4a333a053c0a704de0d42053c619014e084c0f4890b091206143a985c908320d442e5910309ba299456b8ee70a323e2452046198036029c10981e9121612240c2902d0ea60d942e483510b96440c3378a651f664d6c7358ee71a8e40ec13880c11b1d12768168112876b353478383e31e550d460c292ed03d306140f480a70c26173c109848909ba14cc564801b147e2b5c84f8ae883d307a40c286a3014e13742ca8213166a0d44307853309a50d460c286a30b2a2cd40538213091207a434d84dd076a2b5c1a882db023a2fb424e43518d46137426d928317c22bc48a58350893b09d429991e9113d0a0614b8a3083d306140f48489030a1a6c05384dd09b6242c2ca826504da084c24e860f05020ed420c8e530c322bc45a34619917210642fa852f0f4621846f5449d814e06144858ac904261d4c30f933f1f1e4d0c36e902a8913382c00d8489093a20c2286caf10a19122624481850ea6029c2ca86130c16173c2e5866f093a31cc25684dd15e214ac048449d84e212263648aa115fa061405385950d2a136c26e861902c6056c08e8a5b093a0b6c13a82cd0e5a17842f293db125230fc244449d8c32029c0c2811d15fa242c00d821314b60b6c2ca8695166a1a6c1da8e41093a35ca30cc0a70426029c78d8ab31f1a242c0c284dd0b2a1a54659801b06fe1864299915c9567061436480a71e36006c26e84db0b2a1a546598ab31f1a186257ec6c915fa2a860c2875315412bf605381851966006c2ca82650d2a242c13688b909b6137430c8ab302c6056c57e82a7105d2bf600d80a704260272559cb6105c5186630c8ad713621cec0298d0c9543417c0c280a70ea6186c7c385e5268601220c2c0a704260612508cfb11e9124ee6ae8afd1b2924762038ee08d171a2c9a042c7923a0b1a33ecc912a35072e51b808f12e9)) (q (ReplayFast.packedGroup 6 0x43fc73641e38416441423e81eb015202ac056811f207e036449081e3056a0c020f1c01b08fa07ac88281e3015602a408f84dd0b3e40fc05784d924de12e449080d9015a07947b5866904ce27ac37188a1059e12fc204864d294a263e2c194188c9b50ec32644098b3e148c93988c71d763dcc20494a50f6e2c0445446e39f46127c08546699afe09d2326d3a9066a38fa23ec1e3220a082c00d84d9215e05940ae847d01d219341c8892b0dc619a47b5912105c51b8e52585308c9b082c074847d215e136400d864d0cd3198c22c92012392378a326c20b08fa441485781e300be4ebc0ae81651ed60b8c34e8b27054e24ac6cc86f50a6111f6857815d03c64414105827508fa0e44495834322e609644f9447d83c609d410580e9220a45c400d84dd215e167c02f93af02ba13647b586e30cb6198c16787590cd2193423e8c9711224f6c73683e91bb919368d0919f0c9a24ac12c86ca8dc7078c13a820b01d24414857805f275e05740b28f6b0d3a263c3718530931f006c072852308b2495c21f83e90b651a7692782e286030c04182857720c9078e13790d303c6082c34e8f03123205741c88b4f1ed6134c16493fe8d3b44148b890d303c6057431d805f0452006c26e859f220a3dac89680d9015e1a744639429131e3c5c70085fb262144b686981e322573dac1539032a24b2b248618bb283c709bc0f1812925aa0b740f381e51256017c7b5837f0a621d04043889ea243228425f510789ba167a882c16d21a5440627c9408a1ff427ca2a839aa1ef364479484171e4543b636b910ea1a7082c7b1c01b21a6039a334c4190cd127ce4f98f63253919a600d83450cd10d0e1c88f0303aa02141a150e3a5f62b221cdcac915ce2afc572839b17f716145fd50d3a756038a867c5750aa919a63348ac891771edc45d509fa186427c5f150c38b16161c5d8466995ce28ec55f8ae50b0a19a285fc90525e5429e56585c3159d31761c78c4d1122317221cccd3015e10e461f843e914346f493b820b08f62284490509f8b122eca347c68f213e07fc4d14a17869607940f18f7f142e2e5402050a595ca170c5744e3b83d6042c6654e0da68a277a29ace5b1d123a1c71d8d6d1c190ece29a83b286132ac4543829b12e502ee47980bb0611427e3478a0aa11b4ed47754d219a0e343c6908d6d1a15420e714806d1b2541d683a8ee8a0f30eb488f50759e563a747138d6d1e51418e6a58d41081e3392639cc7319cd416e295924d2496131c285504b875a3bea204c4091e2940ee3998f76a053072c518c297146131be37886e70b9a45cc823863318dd37b69a88ae89b6734ec11a8dec94f336cc085495b92b629fc2898a78921f0d2c12d890e95f308aca548ff115f13eae14e8e8385262c224ccc2d71d0514d64cc853493b7276c4d9457b895a15ec5784479a2ee14c423c94aa9d0b0bfc8b94e8388862b5a321c11b0c85296652c8e609cff19bc5df496592ca271273bc52528090eee936834b03ca0eea553c5cd2095247e553891e9c9305446a94d319a6247f232bc6570dce1bc46374e458b9a1bd48814b6b846a2daa003c237000d36962948da4964f006c59348278302209a6f0c3271bc1360e8898024999f17b466746398b5a18e23a0c1d922751b3e3a086ce9a37037c90243c7875a0f1a5b5c5fb16d533a610593b0974b19d48f74a5f9cfe516a526c07f19d111f623e8a4c8baf4cc45c545d58baa175c42c4a33874a45f41d149999676090c5d289991b05270e52f8d1a8c7b28cc4e14109821218f46e44e3d81f21352708cae715460c5c4ef46c98d9240a445546798a9619e49c44dc9919634664868f769a2b45241108733129d344e7248e3f1c0e39144968e328c8708642c986428dbb1c8c36e4cdf96c226ca533cced20fa22ca4e7c9cf152a0c745444a5f848a3a124cac64715b118063a38600931b0c6c18a898c92b7147c4ad496fa82226544ce835512dd145628a8a5f14cd2eae6838d191a1624b468a4ba99ed603825cfcf5d1e8237225cac575142e089c2aa45158a2a147c5ca4a5f8a26297a541cfab210529b61de80e0935326a45cf8aec94b338f47418e11125a39da070c2ad01c126fe144828d04d63862489cccb0879145e12b8b8487a72ea42c38baa855b05b401240e1a5ae038210fccd3239503861388a8301c21aac10f869f2446344a10fca832446087c28b80e10d3e0ab2070c21f0a2e03840af8a8304e229b4a3040e184e2087c28b945b09ca13341e98a8328b6488c27284cd24ba03821e9ca832446087c28b82ada8c2516c2e6898b08b252642128c0121c9087e54193e9043e1ab42cf821f9506087c156826f12250ab61388a8304ce32b42c1421f84e22a0c92e826f04e22a0c1e9820b055a145c66f903b25aa082c91192f319a6087a425cef323b1087e900821e87a709c415683d31506145c1999431148a212c00c9195032e0b5c8a9484ba61226fa1e9c2711506212c28b92d507a624044c5801887a7428c12a90d2855b0dfc1e98a830a2e0ab41058a5904e240ee0b3915300324b545ac9195032e291252cd03b15050ab61e98a830a2e0ccc5258a5904e2006496a9195055a4cec5228b01033a1edc7914a599506099c52c43d393162a0c98483d302be09c4536c20b24464b549e243d38b9a0ccc8a88a6d012e037c06b932b2716) (q (ReplayFast.packedGroup 6 0x6920b3d09f07362b2208fc7250e5a1c0a074c0a900364eac96540d995be4e0206ac81d07b502ae17a822128a618fa054c0a908720a9a054c0d902ce082c0b880a9015a3fb407586e50e3a09945dc40a982e2136c06c801b0156017c0ae80a901aa40cc41e80e9118e0f0c46240e982e2319408f83bd01b22c9c73340a982e2319408f80ab077a05940ae805f01b2059c105801b258603a466980a9118e0c041e98df1272243245f082d51f8a1af47ca4301918e2b5c9b18e671b72362c7898a450a66065c1bf8ee285ab14b42e484d2815703640b3820b01ce03ac04b80aa82e303640b3820b02e202b47f680eb0dca05740ea8265015a03ac23e8bb8815702ac49b417182ce45c408f81670602057406c84df05aa06bc0b880d5077a18ea1a4d4a51c8d0c060b8809701b2059c10589bb01d505c60b886c702ba006c2cf80d902ce047c26f82d506023e7446383488603047c0b381710d8e057406c84df05aa06bc105801b25860c0466988c682e3006c06c8167023e082c26f813d08721b1c16a92c3035e334c46381710cf645c429988c7058e2d84789467b841603a437290e11fd2006c2cf8699294a4c44a0c85ff01ca19ec47e4699a8522d1c4494439823e0ef21e9c3491bc2467a1a4ca491c0239e411d8dd68603167c8cf8a491c020f4c73c417187d20ef473340d9823e0ef4153801b060211640b880d902ba136c1a4892b03c50d2600d830108b205c40ae820b19a6047c1de80d901ba059463284db1256283c29684b508721a6435085ed05ba195413a8931069117b63508699182a23dc69885ed0dce181a21cc443160e39aa0b8c11f077a0a9c00d845904163d8c0b8821f84ca41a20b8c01b08b202bc10581671ec6025c4a184bd02b6263c21c801b06021164057816718ca082c7b18097023e250c87e8171011a0b8416d827120ee42cc92688c30602059c632811f077a006c22c84db13e6087c8448e0a8873006c1808459015e059c632820b1ec6025c08f83bd128643f40ad84db124241a41eb85f103c63d04134826b04b2095421c850326fe2f845b7492184160c047b1801b08b202bc0b38c65012e047c1de8943097a24140ad8ac91242263e2178df11fa1248649085330c4a3852490c9f308560f444908aa71c29248656b8b610b0639aa1a1c5b515610c064c780d9060204ec1c88167023e082c26f81af1f3e24ac490834318fd27cea2d8b07148a146c934498f82ce082c18094b3023e137c1668f9e8603059c8b8811f06020ef406c82a70c7705740b3811f12560d1425a852d1d7d0c060b3801b0c76082c22c8f6304ca45c4834898f06011b1e0b386c6937702ac958463b9592047c0b3820b2706006c22c8f6322e23db426f813d0b3e263c1c9863b20d244dc2f8826904d6096412a8f5d173e10e400c8a73083243e4a2c498f84163d8c04b811f02ce4e0c7b684df003611642cf92b1079e160ca2d43018b3e52949d4898e858f167c18082c7160e3932371c4270dc5239621f86e3810e1b8c47246258df239121e9d4a51176162c2c4830d16ad059e19781668693021447285b90691059e16c81668737427c3124167823e006c536832b220a0994136811f077a057c0b3863b0036167c185820b137607d466991f71232231c78a839b07a627ac44849bb8e521cc4381858318b90f4e185900707360b0c80e83d28737160c1cd4167865605b496a82652236006c22c9069023e110413683bd02ce0c2c4dd89f3164f006c2c149f38b3e39b418083d328f215d499049bb8b06167c72e839ba13e0e6a1e9d09f28a90c061e9945085ab082c4dd80ad12320b548cf93e3060126ee8d0805f125627cc1178f5d0a9615dc4dd84d493e7468408f820b1f3e24840ea8ce9198d0f4e5e783d29377047c105892b2765263e84f8e4c924326ec7cf48a18036167a417c6f30dd223923acc4111dd51d06351859e8dc7140c20041af910632cc26f41278dba135208fc11f035e017c10581270136123e1be86fa83c70f5c81541af823e026c869411f8416078c08f8391027620bc0d7805f01aa037400e81d504ca05b423ec30520760c020d7c12928d2047e00d910703c609940d7847d091e137425c8f6b00362ee408f94a51711047e0f181af1772017c23e8097023e123c09c84d9120a12e40468f6b0e82079c90d86e28e83037406a805f0416006c0fa883d131d123e0b681ae8813348468f428b85163cac2ad8f288517155c2ac8f2c835f078c04b81af25f9087e00d80491c8233442c141af83c609947b5847d0036038410f828b041603ac05788c71f9e0b64195849127520b0c0d7428b83c609940f1801b08b2035c220821f1ed6059c26e84d908fa082c83482d906560c2c9d482c308120e3c1a5903d091d087e26e84d903c6025c09c8f6b0416006c2cf828b2232087a145c01b09ba3dac070816703c6025c23e81390416099416c88a122260b0c153801b08b241a406b81f50e823d741458b9f045652a400985490aee248421c84010eb2527a3a0c1f5003611642cf84910e82427c83a448f831615d4247474193e61d0420c939307a2292e7bf90ce93e740f4a2a48a18036167c07080bd1ca600647758f5d11412486384903d0a46346a450cee91a6a37945b58e16843f446c10f8cd6907b472441e8549270d19365398d0488fb09b40f144098b3e) (ReplayFast.packedGroup 6 0x1047e0809b1ed600b46f881ad88c63f0c7b340ef84ca010602083830a525012020c02d070603bc0e181df008218d404a81ad023e167c3a68c2321721cac35f80690696537c346912280830e0c07780db1c3200b40208205203e40dc8b586ad194e1662020c02d25d601020efc1e7164901061c180ef01b6395401681ed27e601042cc856b28f901061c18e5503da4fcc06d8e19038600b461180410df6077c04a90b90e5651720f6cf6b005a0e0c0f68ced0ade197c89482f905c507b61c181c301b63864016804114721bec0ef81ad05c607b46b4859883db1ab417141ad8de61ba432f88fa81df3dac016838305c20b5c0908125017206b4077811f0b3610bc2cf856d0b0213842e4915b1ec6118c489866881df0494016859b085e167c97580950ce216040f6945c81730dec1c18fbf1e9e0de41338f77004a4b2c23193eb1cad019637986e90f662e82016c01b005a116c2e78383127d00b644b85cf003617d41c186cd083617943838529077a230c0f281dd03e2386405c80b3016e02341328aff003a019452a80ef014e10b4452842905b20b0c2ce8a231c76157446a84c1118a00b47378e091fc6344471b8e711cca219c10a9513289218a48da83af00ee1d8a016c8e910ce23940168d3f046a37ba474cd4b046a37ea462c8c51c5239bc782825d1bf5231643388c511ca00b477d8f071dbe387474983af0ab60cdc474402d879600a40168cfc91cb204440587c510e2171c2ad8f111bfa302471548c59ce2394ca898d111cc621b4a24875d0795230e1c188970bca1c1c45285cf0e9e3f242ce94ff0ada10fc64a8fc304e922962e793bc91471a0424393488e0f17942e7874f1f920e0c3838c5511ea29342b69099087d225e17085cf07061c2451184bb13420b5c092882c907b07940bd8ca6905b006c81c882580d2029a40ec16500491fae06e877687870f0c0fa47b181f247da380d0770e011c9e3ab905e8e3b4cac8fb46f78c6a51b2372c05f08c51b8e31480f320a50e8614f831907411b1e09994928d5317642228cf88d330c745b4467b83fe01443a4831d29c6461a326c02501cd03ae02f802501d518fe2d382528c771fac86f463580be00922f4c05f003633522e4c6732021140678b8f0908163c4a242c2111145120e39293ba88f7006c9a9447980220f4e012805f00c90f4635483bb8c2e167a1d9cd6708b10ea63518c1e820f3dac15381070c262ea21a5c01300c90be62e780e0820f423c16c81068573271c59f834a820f09c408341cb9e8210fc0f281dd03d6225c37b4149897e5162083c2d71752185430685cb1ed60524192832f02d6057c0838f5d08b62e7c2148c3f0d922c7447284ff0dba4c7a083c14906563dac16b8ba90b9e116c89b82d3020e46bc15c897b10c2072a15cc3b305723eac4b542b9a5a639ac73886d914fd041e22d913702be05ac2e585cf187e041c70c8c1107a60f446888f871cd9041e89b90b5020e25ec20c81cb205235f2083c2b91202041a15cc90125a5072e6b5808f1475052616b8ba90c2a18342e58f6b0292072c2e782b9064e1a7c89a845b173e1b8c1698267058641a44e3920915f2084427b91ae85730b5c5d481490752185430685cb1ed6072c2e783331e420be42729357057227744a486cb044e4f8400e43a984ce31fa0e5c32306e20cb48758f5d09ce13940ee845b087e30ec52e902b25ce10020a4cf6b05ae2ea42e5860d0c2a173c1d4814906fa26fc8d780db08b6072c193913504ce0b0c48a8639122a0eec1e9c97b10c22acc72943bb922a0eec1e8c1071f5617a21ddd2d30776374c45294768777516c21285e900a62eaa0e5c33307a63c848a88bf11059052616b8f6b07522ea42e5860d0c2a173c0e58825064e1a7c89a82d304ce0b0c144845b0422052427089db199e252431a89990886261473541498b96183430a85cf097e45dc26b83bb12922944365842d07a211ec28081488397116c298913707a61a7c7d982d308f224046be8107039628c44bd44799ca62cd468843d38666139479083cf999e2bc21d4cba90b96183430a85cf065a4d34273845b09ca0b0c36e8ccf08f225221b7cf5d173e2ca426a40ab8156026c1be90f283c70a2c7968f0f1b823a7c71483af0b522872083cdb3048608dc67d40ab8036041c92e810705a63dac05582c300be0ccc66c8dd507a60dbc44f410785a6006c06f809703c60ea422c87230e421c941618265069a0f4c47891f7090610941e683cf0b7a155448281070381120e00d864d09a9078e04b80df01ae0b4c02f8333265647dc161826507a63d8463f9239142e040c54040ab80be071419980ab058632b496a8adb226e17c45bd8bf91e7e120c24281e2815702b406f826525b241ec17d872d01550dbe1b793091ec1081e9848dea815702ac48641c18e46465a0b8c207038204840b842a5a4fe09e415287b0891f170c70182791c6111f62db84fd1f8510e66c38efb081e3c121edc5c313dd0f4e02f84e48787132c8b4439b8db2406c74543019d0e1b5c74442f58e4e36c4256420b832e364a074c3ad00524cda054d2dd0a59017e054812500be079c05480e90136445a074c37d015102562cf8df1288e27dc3378c0080bf02a4074809501d20594074805f0416123c05440e981d202a404d80e681d303a404d80a885ab4dc46b041719232)))) (q (q (ReplayFast.packedGroup 6 0x99416b82cd014a0ba4128838f01fa0094170815904e2036417582af0606271420c89650632342c683833716c50c0e136827105c20e3c16b82cd014a09449bd81e7128212c49cb42af85d209441728e351cbe3984314855b06121244181864f26f6221ca5e80ed055e3962184c025011a288409695250e26378467682e68607398472f855b1c6a18a4248864f110e03b41578e59297a12a422342eb81f226a206cc26d04ca0b5c16680a505d209441c780fd05c2056413880d90cea25049cb82eb27d64a4c9c88c5685d71b34258840881b31b34136826505ae0b3405282e904a20e3c07e802502b221a417580d91f32106444889651a3903660ac82d7059a0294175826d04ca0e3c07e802505c209c404680d905ce45149f542eb99da1f3418142e99efe2e544714251813214445a940fd8a160e8c2a481db2539029616682d7071e0094170815904ca09c413680a521ea4ce45e5870d14660e8c1d281d90e421c9407e82511c220ba418f831513f10ba651483131326294c82c42519c7e39447278bfd0dae2dda07ec98101fa23f42ef94bd242d03f612880fd05d20c7c4aa8315054227ea174c63d06b20c2207ec02510aa23945a18dd0814b0b3416b838f004a0b840ac826504e209b407e839101f24fac0ba906904b63e644d48535014a34f411f8ed300a22e02052c0a505d234e477b823f0b864c32174c6d51eda3baa052c10d0a1e12ec747817527f6190c769930d13b20a8c3a1853b0bb2029454c8aab146e0e2417482eb0d6a3f1c19e8a9e8c8708fc69a453591fa12ec756439184e20b84136826502b20e3c16b82cd01fa0e449bd84b120990e460128391125e38fc6868e511c0e393c7198d6d092204b407d89eb16690e46012808d0722243c525834d0026300c83b888120c20b9a1c8c4090976177ca5e8a590722344c258834e872341b41c84409881212448264409804a102429a901b166a397a223c025013a16349cb8447092210644b2840881fb0b5c1c782e102b209c413681b50a2204ac7df83bd01fa190c47e834f0a320c0472d4643925e3902285c3a514660b34391938887233a042498e6f09763a1a1c7c05d024a056a173cd0f1c7e397473082450d122bac561897f1df21d2c8558bf3152a41a456a425b921e02d4447415985ae096c02e815925b6029c321815a84b7096c16b80251ed61444053425b85ae0b34132827105c2096c976858d0ea60094a418f6d1252029c5a182e72526413a12dc02504da0b5c166826504e2023404e92190b1a474c12d807900f60e3c8358beb045242442428f9f279643142098025269e142c43d895b14e10e3e7b680a6871b01740ac42e798da250202ec05d036a0b9c1bf900e85cf0174258805d036a0b843948271015109e602f84b10259017602e8265011a3db490d82e10b261cc41c7872907260b5c16d870505ce312c6418c71186e318c36c8279066e2c0a173c2650b260e3c1c8838d18c231246198c4d05ce0cdc36c8b2e871b09942c98391071a2424173877904f2311461c86d91f2d2426633920d18691de61c8839315ed01761328c4118b20b5c16d8c7b241a3232001c86510d61eec3bc82530006017247eca011d6a3abc36a8eb291ef3d7c5c946b98936139a0b8d0f325aa4bcc0b845b9815a03aa289c51315d114fe1eb914e894b3c7c79684971b810e9e3a8820f074d082e1058dc0890b0adc33c445da11a3b8a228c6d706bd0afe2dc93070a7e2bc417a929c824733144dc40fd857e4fac17080fd04aa099407c82d7004a0b6c22881211db21174521812320f911765598d7288a300947cc8d72857f4fac17080fd04aa099407c82d7059a2edc1819137004a0b6c44081231f3237442308ca51da5048e9f582e105ae04845f685ef0b36315a07cc2e105b60b5c0f6845104ce079c9f582cd11ee11745f680f902464f4c12c952504ae0afc2aa84850ada5172242c2d703da114417082db04ce1c24877940688bb114416b82e127d60b6c16688f702464e5ca92802527a60afc22e81e7122204b407d80f907263d7414184d50909114616b82e127d60b6c16688f702464e5ca92802527a60afc228845da7d60b8413383bd11fa2e0483480fd1de615bc22e42bf8d720afc0e0870304ce47aa091c2cd05b6048c5f68b5b1236099c12c82250e1234dc2aa84a5038123de486837928f62422447d109111d23964a38241047e34ea124c05504021d2c2c482490741237e32f874d29a12316308853d0e7219bc2ce4163887a3d220adc05f02c6056c73e48c3897208fc1cb91b0914b167c44bd039014d1fce0b294828f8300cc1e9476387c647823a0c6751f6d1cde7b580a68e0f095c15f8b7a8df713c492b46b7846a09e4545468d9ed63a8230cc619045119a600d8ba8810f021c03045819ce20ed42c093091de6099c13283b50b022c4c7c888b08b031cdc6ac40658d4612bc032866486bf3fe419b87c10fe60d7a22dceb1002e2c421bdc6bb21790d4604d835083e31eec3f741ed83da14a40f841ed870602e439f802d03d907c601680b903db385427340b984e2173c7b580e103da315417080b883db173c7b5802d01c217342948fbd0dea1ada08dc11f246503be2b694588083046c963402d808209c4016874101dd079e39188de81df01041c1811f013600b407781e71fd64fac611828883cf) (q (ReplayFast.packedGroup 6 0x291c19986110296445c9268491000a1e3c3c081df0a16399a0efc0431b1651848f9944c8117010c8798107122a4d3470c906b01b6077c0e1845b1cce142c66b94470c2223143568c2f087a1cac31c903907de3d343cb810b01160cca22dc04321e6041c70c8a1087330b4c1338f6b00860b0c22d80e105f2172c00d810707321ab4a778c2f0b3a0a9c898856b118a060c36587e3065643ac8b281db27c9060e0c18c028733006c02182d30586239ca25834d07321f8e20c805312dd0e66196832b219a13941cc84e688b73dac070801b020e0b4c13382711ed6010c16182f90fc6116c65289aa8fc71c3429a825b0a163dca22dc33506561f8c22d83592a022b3a3f1d4fb12d1116ea7c8996882b13c4a06845a818b3dac16b8415018a37023d8c7e31b7d03163348271055a1ec416b82d30586041c7b58ba904ce36fc473834d0fc61fbc6ce80c51b5d1fbe66e8d5f1ab6090c82a40c58fc603146d047e39b720f9467740c5818a36ac678833704862ab2062c0c5132e0cdc6d447b185ae10547b594ef0d5a0ab46e0827119de167c81c801b0c26366c3d88db91b42338c11a89768f631ec43f183e11ed633ba3f1cf6b1b691ec67b58db88b3317d496b444389e24aa220ac41505ae110c7b58d5c882b3dac16b8599082a36e22ccc2d70f6236fc2cc82ad19de368423784091b691ec62cc82d305860b5c15686ad29de33bc6da859f1b4217d481c80c11b360f642a88d9c8b33110c16b85bf1ed63fda221cf6b08860b6416b83cf0f620b4c16187e304ca16622dac6830b3916666d48d9d0b4e35b424883370c521b5c2ad85fd0fde21b4443835d2a26192c1ca85f50d06299c2cc855d117a49c46d18dc5053e2a842da47e388860b6416b83cf0f620b0c07c8da904ca18a436b855b1b6e367443383370bfa22f443688872486544a2fec7bb01da002e314800a88870b6416b83cf0f621b5c2df82d30fc60ef413288351122229c384887b08862a84a388db90bfa22dc00d8826916f2de419b8d9c914f1f8c45384f10a5a0b4c16c82d70b7e01fc2788f791f360ef404d8da10a56288c7f593ea914f099444888350fc60ef416c82d7079e1ec436b88a70b4e35b419b94791b760f3c2ad8db924f217f48db87d6914f0ef46ce489185b20b5c1e7883504ca1f8c1de87b110f60b5c16c82d30f621f8c132883511220ef41e7855b054e36742d383370812040c6da8dbb24e215742b09261298122461de83cf0dae16fc384887b08862a846ce833716ed21ee6b68d9c906b1f8c1de82d7058636a2413cdb91b3a0ab419b8cef019226723f1c7b105b20b5c1e782650fc60b5c1618f6b1b511f8e2488d6d1ed63672183c55b060e193a1eec3ad07b91ec616b82d30ef33dac6d74751864e0db21a4d46106911bf60dc86fc8e53004c1e94705866226544d444a38dc200621d0c3cb0a8a229a13cc3a1025903e6382840b01f23dac79141f181e618a494040f98e0a103c20391c51b220a9c78a80f91b7e06d405283a104f103e6382840f1b2209b477485bf04ca389c3948ec101f207c436685c3059e3a7449683371e3a128c55091c11cda23ac976839716bd07c676082651c4e39b41cb81f1066e0b3c74e41f19fe607c41ae41d58a52149c9f940f98e0a103c6c884071e2a09b47748f2b0dae07543948ec104ca16fc73683970ea235240a8823f0ef2275451980f88ef34644562811b08c503e64ea951717d6257c07c8a2e8ea339b477482651c4e3cac2d28751181254446fc47518f7621b4a8985f523d91ca616c8ee904ca389c795871d05863a7238ec0f30c52245a0eac40f1b22101c78a826d075e03746a48265012e026c713807703aa0b64736805f0e523ba20eace6d01ba352401080d701be017c77485bf03aa1c74394c8c31d811c76153871c83ab3cac7138215021a3ba415385bf29823c7483a80f51f420754443928b00391c7624d80a90a5a14cc3a886ab09ea1c72382cf6b1e191bf637e8a648dbb1b74299852d09ce491c3a686ef19251b762578a650de61ba492384ac874303ec3d89218826f08041d04041826e010230cc0330c310a16142939e8cef02cca694183830627aa326c383104d190e1d7904a8c7b08bc2a58d19045101760d5805d18ed17ae59492268bbf0e54580431186360c421c9c3931b3d164e1ca88b6862f0c5c3f145359efe271a174c54b05d107462b681d0888b1114470450b88ea006c9d44171813605c2268c5e50977006c7a443df87be3b241f08d3287bf0f7c1f28d2c85d71b7417544a980be19321d1d3eb01c20e8a246d1370af2453a081d1cd09e2153c618848d2522040a223c8f509a1102621283b287b742741e9439b804a017c1cd8d8308e90e6e6c1802500be54441a5839a879f3dac6e1439b94b62e021c8c6350dca01a21c4c5af09e24afca06801716221bd430a91b886f700a48ee91aa867b4d74924843f0e5620d2184cbb50a3e29aa182c3cf18750c0ea5d8597165a4802180c2190b26474c01b803b20e10bae33784e485d319dc8b742af9f3e0bfc441425183d60c148ef415991e2049a07ed07307360c0207cc29b07b503662f5837a814b0564132827104da0b841c782d7059a029407e825105d2036415780f91f3214d417542af81b209b413282d7059a02941748251071e03f40128e3f1a1a0c0c59a40d984da) (ReplayFast.packedGroup 6 0x1ac03f893d0c863f9a007d26100133dac27f818f0ab6001c31482ad000a031416982d905ae00242488499092e3b9c2a882a71dca169c00780a90d5614cc055874f08c5003e1698ee91afa101c0038217055a512c771876105a62472004c2d3018a0ab4003840709fe063c004855b0c5235f4774845b001e512c77185f9078e01fc04e8fe3003619a21e3c2d30b4e03142038021000e03cc10b8ee10e06331c6f2400f85a6169c2ad8409001e128c770400f8b4e0b4c774855b000e18a40628407004203cc10b87631dc20ebc03b87031bca1b84844800f1dca13049b740098ab618a410b8019001215647748edf005215841e3841b076515662d3845a8013156c0108ee91dbe3b8c0048fe289ff156c0038629018a101c01080f3042e0ab416985590b4e1cec3468f6b1afa3ba4771944b0bf213fc08b85910f16471c76f44ff9ed6169c2ad8629004203cc10b8499092e3b9c77287611dc21c0c6f284ff20dd1d8603f84f110660ff476f841b005215841e34591818a101c010800701e60ab41699067022e0b943c68f5d0ec237949c785908d1b15642d3855b0d191cee2ac85a70ab61a347b5855b0ab2169c125873b000e18a40628407004203cc10b82d31dd21d8c77083af00ee1c0c6f2800f0f56158463f8ede8ec70b4c7748407000e085c72982430bf6102483c8ede8e770ab41698f6b0d1a006425184091dc1128e1698f6b055a006477480070c520314203802101e6085c1d780770e0637942519089001e3b94260883f092e11b2381c3af00ee449a35bc4251f991a367b580070c52101c10b82d31ca61ab42ce90390aba15b46f28edf075a48ec2a245598ab603142038021000e154437186d50ab20b4c3468265238a3602346d1c51c351566169845a8aa30b4c24883bd08b735f41328e16880f0ab41698f6b1a6a15647b580c5000e0ab416c82d7080e35347b586d71a1235b419b871d09221264a3f867d1a82110c6a344078ab23dac06282ad05a60b0c16c82d70aa235342ad868d080e116c6a3468d84ca2cea2a8cf6b055a0b646a685591ed60ab400280c504ca339491f85511a8915667b582ad000a352a2a8c6fb20c5104619b867c880f001c15680c51a8e12646b682651a11008e01181970dc5001e15682c3000e3dac6914007800e0b0c2088f6b080e0f84a778e92880f3dac00382c305b21a3400280c505a63a5c1e884070922126424b8e9b054e3a6405492610e7200b49ec44078586001c7b586b70ab253bc356859f207217d471b8e931ed6101c16188571bb609942a88e128d6f3dac16982c31d1d15661618f6b1d2e38dc16182d90d1a101c36b841100a2014c1698005000e0f442ac856f0ad615b435b87090e061afc1d991370e761ab42cf931312f2381239dc05306562afc14b8053017a0ecc56b913727ae2a1c1aa82808d6f0b64169800507a215642b789e506562b1414b8a97226e0eca2acc59d1a6e0cbc4f245458052159c11a927e8823101c00382c31ed61ab42cf90391bb6215c1328e1311721adc71b4407858600147b58e9e800f0b0c00284110e7610448e282c31d3a0b0c1568d2305860b6434685450dae156c2088407018a38dc2fd85591d32215c24d85fb04860a9c13281031c26219c2e3886d10de1eec3d68761000e376c37087631d25156636b84970c4e48fc1838d710b4e0994709454588220b0c16991c51d1d104616182d308223dac747441185860b64346800508221b6436b8ea88823101c16180c5000a0ab416c868d08223dac6918f6b1d3e3dac2ac84990816215c74a82651c6e384c2fd85a72a260c1c436886f0a8a1eec3d68761000e479c6ed83e318f915667b58e9a88233a9c7558d250ab6008460b8ea325363a72203c2d905860b4c06282ad080e001434685591ed63a6c2088e968ab33aac7488d271d5215640108c171d4a4a6c74f440785860014203873ba38a3a7a203c2c3238a3a5c74e84071d2a215c2fc82c305a6471474782ad1a460b6434680c504ca384c2d3951310da21cc3ae88771f423a6439d8fd500fe106c41992411d251cee27884071d291b2e24d8f65002e20ca33ed225259919a61218aca8c730cdc03b863e89ff002472944d19dbe11bc729400f81e6085c3ee800f259200a41728f5d1dbd11d661284de88b7126415c86d50dc6105c6b844519dea3cf436b8f3a879318a483342b980460ae21ccc97926250ae60108ce4841308240dd42919e0a38742288d8685032984140896305222582140c29d0501081e6c581971dc5077e1988a5b0e75070e0bd84ff18d23d520b1c197004603cc31483371fc2045a045c71d1e1d00160028669020d00167b582710952099c00282d305860b6416b808b211e350a045c0e10952022c26883c903861d5c8758a4703ba058a0e1c0e10792172c17c81df1e9252548a782b90386240489841dfa8da3bcc52387210c220d34480944b03870cd42858d0e811703842e584a91c324d34835808b0c16077c1568cd708ea3442045c0db1c3212a41e4808b251a4c240b1408b838638642548206800b031416982c305b20b5c0218f6b073209c413380e105f2172c70c81c301b643cc9a68107011631fc946800503be0f24103c333222e19f47a441df92521794812400583be179400241df9c3241ac1038005204a24a2002ce1920d6070c0c780210792))) (q (ReplayFast.packedGroup 6 0x1c00480770dae03c40108115000a0b4c16c81631c4a011c70485fb048628f408d8a40808f045c7b580c50006125c20380070c5201dc0788e2309220a9c2ad80c7042e0ab404d8e090bf6090c02380c91c420a4408195051c3a190c433911e82c71b5c208411784ca031a08ac6d70ab612640cd86e281e33dac004800300ee031c00380c501e239b496687d710e21fc43df86d70ab609941ae8e270b4e171c14c824e81e33dac0638009000e0cdc1328e2680ef3dac00282d90516031c00380030c52085c06282d71e5204d496687db0fb203c489e84a500ee045403f8171257e3c142d08561075a151a08ac0c5080e008400380f3042e001478783af0ed2009c0148dfb0dc23c1203bc2d705b200142528003018a44f40038135259a1f6c4078407001a01dc7828561248223b42d083f3239a3c3a03bc00502e23c3c03b811481e303140018007018e04d496680ed110e1f5c3e787db0f26001479482a705b20a2c04686290012101c01080f3055a0b5c07881170c9e468c035818f06b61a0c04e8f7b017a02ac12185ff055104d60048007000a0cdc08ac2651c5103c665e8cb9011a18a401080f30f16221c08b811501e248c432791a3032a053496686d10da61a1413287d71c521efc12682530bba09ec7bd40c7800e000c3148009018a101c01080f3042e001416c8f6b0516031c6c981971e5209f409a8163022e38a43c5875d03c63c141d680290ac2490490e885908360fcc7c08f0e83c703140048197080e008400380f3022e1e343b9800307920b9400281f11eba3c5c6fd80c3004e08f402d413584fa001406380c5055a001c203800900063dac16c8d9301e6085c16982c305ae44f425281351e0a05c426381e31f8904d66c9913d094a0a1424b8f29197a32e40cb802101e6085c1d6802906f61da43af876509821f6c404879103c64b24966924102223c5c33681350672107c0a792a6850b420c03786fb1e1d078e24884a5227a0a447828f29054e065c01088d503c602ac271814b17ee0444511878b08be1d7466641e39e520a44782856100520eb41538683064e1aac34f91350152105416a8f0f03c60a140378dfb0ed221ac1e34291898e11d213ec005018e0314156840700063dac16c8f29054e364c16b910f07ca3c5c0f88491227a12941d984c70856235489a84de83e3031400481970006101c010800701e6085c00281630792045c71482e50f22473c7ae8f0f1bf60ebc03780270ec9031e00480030dae001416c8f6b0516001c06282d7018e36440cb802306be103c8218be91c4e1bec78640c78012000c36b800505b23dac1458007080e031416b80c703e2359413e8d6d066e36242488499127619f42218d8e84fb1c746b241f18dae00840798197247e008c1af84910932388c71281f1081e387a0f8c629042e13c40b8829103e213047b28487002e153c20041f18ac20eb41bd91ab00d6202442d840082e3131c36540c78012000c36b800505b23dac1458407000e0ab406282d305ae031c0cb8023054e07c492b81711ef907c67b58005018e00240628197054e101c15682d30b6605c62fd80c10486410402381711479060e436951282df030404940c78012000c00282d91ed60a2c0038629018a101c10b82d70616031c24c893b1b1e1bec6c483af0b4a05bc42e88712a2617ec6b5416f8ac2158c6c386e11ac5031e36b8629004203cc10b86e303e2193c0b7814d110e22246078c0b01da21c496492cd0676031c6c686fb1b120ebc2d2951310b217dc2ea855f0ac64912063c8370c52085c1d882df08da13a492b8d890b4a544c42c85f70baa158c3f24003800a0b640018f6b1e5901ce00d87cd26ee30b41ff40039ed6000c16c8e70801f006c96b4003801e1ab4450800f0d5a3dac001840705b240e44bd82351bf9003e00182ad05b2003c7b58b130b0201cc92a804680e7003c15682d91ed616045898009000a0b4c16b801b00e617ec15380ab065a1aac0b88ac1147a241c1ad923d15d901ce16c800f055a3dac58983b5081203e2007cf6b0006101c16c800f1e56090c2fd8047a08225f2007c2d9080e006c79582430bf62b2a001c40705b203047b58d951ed600242038007055a0b4c16182d904ca000c356800f00a2014c81c859f0b3a22e40c18e2b066e274c543832b052e2aaa007c0030d5a15f41328407017e031c004800705b20c2c0238c470b3e003c81c83391b9a22e411a850b159a0c8c19586911536275c3d3889c808f000c1328009000e0cdc007c6ad055a0b4c161859f2072167445c818315f60a4c55640039ed60b6479582651ed6002406284070042001c0798217055a0b640018047076a2c4c71584091e220ebc31c80772239000e2038243000a0b647b5828b04ca002400380c505a60b0c71583370006003c2858ef31e0d003e3868aac8007169c19b85fb048602fc06380c900420eb401491e110ca000c3dd875d00e6053431c824f24820e2c13e842080130b4c16c80091ed63bb2004c2d3080e00247b58005001e023496f845d07b23ba420484d087b300247b5800505a6003c96f82c3011a1ab481c83d904e90eee1dd80a8878f08f4644400f9ed600141698eea80133dac16980051dd60b4c06280070c5200247b5840709fe53bc0c78d7d0d5a156c01080f3042e003c81c859f0aba379c00d8265013a) (q (ReplayFast.packedGroup 6 0x1cb480b8a6f068e4c3422692190202415c8fb81f31ece0e5c7714077818643d4053809b0132023413680a504e2099462981ed00ee0b9c0e88e411102078c43c8a8e83c722044348983063a1c4c0ff8ac5170a23244e741d195d6278c57785c31c9e347c0a88da680ef026404d8c5321ea029c9f58077226e0a243998f271102117c4e6419591761edc55a418380ce2f820b8c4bb118d05ae033827882c740ac1d9415f8fd244e20a7c0672269053632c8554826b019c1029022822f005c28b411586ca223a088c36521b103ce7b580f180062292076c5e707b503a600184b881b710941ea40c39ed6030a069c34b05810326033805f02d21dda062c27523d216ca061c0c5018633ca063d4a51c81030e061802502da3dac06380c904663b02064cdf9018f08dc12080031ed6377a062c2ad0187031406382410185031e06380c51a0208cc06140c7818a08fc06140c5818a030c12282391bb1031667b8d1d0476030e0018a428157019c39e8c1b002629bc16494152405024e00182e2811717948a78ce080ef459c05393ea8097135c02540758b9e046a039c5e503a210da037c6ff2a2d016e12a825a80b311ec231404b898e102401090771f6e492a023c689079d00ae00d88248047478c57f4021895e469420483b3085610b40118a9309be138484480210d461a8435286e5014e4724819854b0e62186c37c872920b5008e1d9842b081212bc26384cd079a008401192e90056181c374850d0a5500ae257873128be492a011c4af0812131c1d9842b099a00841b9842d234a017c2318f6f0e62476c92586f90dee029ca779114804320bc926400d8dd21bcc58240098ade2ce2003c8ff0bce19e4a0d40058e964f3a001cf6b0006101c06280070012011c0108359259a1f543d78023001a001416b820b0056099400d94ef0d5a39bc7148ced1e0a15146fd40218046003400280211ed601d2010c3bf00960014011800d1ed639bc0048003008e1b6479282a7018a101c010800701e60ab416982d905ae1ab42cf859d20720ecc055856b226e016402d814b02be05ac0888281206e1e2c41e80ed16b204d4966405b8d72518a02cc32b0731012e20380290012000c02386d30da2008c00680c50042001c156800500ee012c0a7814d00b23dac78b80c90d5a01bc6fd88e901a60bb42b3805b0ee21d743d680ed255e0874966833910c501be81c800c80b33dac737404b80ee008c0018009018a101c010800701e60014088878b0f1a03b43b992cd00b20cdc0258e7b1c1e030c1328d6e8097008c20380050182032471782651b2d011e7b5804b004600340018009018a101c010800701e6085c15680051cde022c049807304ca011c2cd8c231b263c3c2b688e9018201bc0748f04812700140118e6f01160a9c00680030012001c06282d305860b5c0c7820b0056099409a8e29012e4b3438e87d71e1e1fc42a083ff0a6a0d7483485de8117012c011800d000600242038007000a031416b801b005601cc1328d93018226b401689688097008c0068003001203142038021000e03cc10b800505ae3dac96b801b005601cc13280471b263c3c1d7806f1cde0304049877d0f061d6c3c8804b022101de7b58023001a101c0028f1707c201d6a778f0480e7104471440479ed60a9c00682d30586495c0448f811baa459c2b78af124c500ae0c7820b04ca0274714807f0115008e00685990006002400380230b4e17f40c140239ed6031400384070006156c00486d700420454006857d0c5203cc185804729de00ac0cb923f081e008c33e8491070e0cec03a802900e6052c088878b0f1e1e4c3ae80ed0fe221c444692c906c2171c32587490a86168c335922f0a7214ec1e540759e023bec37d8efe80e7003435684e68057003416b82d9018a001c0048003080e156c36b826529de0a9c010811501e60c2c6c78c0f1816361c03b8029031e1b8c248893b00e636242d280c70222053c0a6802b10da171a015c3ad0c5203cc10b80ed0eb600ac42c83dd259201d43d2856505e5031e2ad91b70f1d01de00682650012000c36b855b000e18a40628407004203cc10b800505a60b0c16c94ef00ee124424d80230c9e36346c38887076200a441b875b05be13a41f892571b1101de35683bb1f8a3bbc6ea4047854e031400384070042002400181150dae156c71280471aca48fc20780231c46387c24884f10a5a01ce00686ad05a60b0c16b80db1c32070c58e820907de0cca023c0c5000e101c01080090006045471282a70dae003431480f3042e001416982d9008e124424b8e2329de1ab470e8073005a026c03b8e2107a216749ec873880ef38241f080c9135901ce70e8029075a12447048021077638841f080c900e6016c11a90391b9501ce3b887750eb621c40359513013a01cc43340478ab6193c18388870b42219c41b8162801b001c0018629001203142038021018e01dc2ad86d71ed60454078800d008e193c4438265106e389408b83070b42219c0b1cfc300fe4afc274836b1c45045e2fd8e08801b1b5c2ad8629066e169c96685fd0fae21b444387bf0b8e192c31f857f001a23b2023c0c5008e043c0c781171ed6101c001800900ee1b5c07882a7018e001416982d91c1217ec1218163013a01ec03c8b1d13c2046c4f241638036017c4f04047822e03140018f6b080e) (ReplayFast.packedGroup 6 0x8fc5ff4379998609c41f08491195e23442498cab0932307407f8c0f081a327c1f280e118ea146c133826f2372321c5e58379072e2d6c2eb8a610c9a4faa1f3c7f504de47d464343e58c1a185419940db898e036a1f0cf6b18a10d466c28e83157d021e05392ea8107020c04341cba472072a10ec1b1035208741a843df80be0094a1843dd938a164c527433d866e11520b1c52302c504f60c08205027a1bb4196842d067904d609d813487b30a1c9f5435989a60d6420243d5840652e21e3c1a9049d0cc62168035026909261be8092838b2c1c1988277078d055e2be80c2825f0f1c58683c7038a0e5400d8b0715ae017c4f48b17025e2c642c3844d0d3104be1e381c5072a006c5838ad700be27a418c8b1716161ff43cc8201161a0154124815702020864097875115e90f1e1e388f904ce02b402f802527860dfc02f88df09cd0f4614f8248878f071456b80ad00be00949e1805f07a20e5400d8bc9143e2bf414f83190a6626cc72d8365078d0f461008a1e878f1d2c9ee87fb111629d45e689af16d907160e283c7177a2e2a1e7c365264d07161e781c516290f3e341801b171a2df42c2805f14122df455c80550036167c25086350793000c69943c7971e071458c43c3a48200a45ef433f82e60cfa1e0c58310c241021ddc0511591040e0f2910119423242033c06702050ed603386dc875b019c59542bf80ce0afa1c4c06707110c16033830480c3019c03043a980ce111a181c0670605056e033815a86a3019c1a8408780ce021a1ccc0670fd5019603380648717019c462437b80ce0ea206ac06701a90dce033937286df019c1b741cb80ce072a04ac06701290d8603385ec85eb019c17a40bb80ce02ea1afc0671a610d76033857a86b3019c364434d80ce301a1a1c0671da90cee0338fa4834b019c0d2433980ce3662199c0670bd50cb60338c3e8657019c219432380ce41c20f0c06703c10c76033901482a7019c0a9430f80ce3ac20d3c067034d0c1e0338fae85e7019c76842ed80ce1aca173c06718750b7e03386ee85ab019c87e42d380ce4822161c06720910a9e0338cb6852f019c858429180ce1532145c0670c0d0a160338c188503019c60a427d80ce2c7213dc06714dd09e6033869684c3019ca8f425b80ce23ea129c0670f6508c60338230849f019c3bb424d80ce31e211ec0670e7108de033872e843b019c385421b80ce14f2105c0670979082603384ac83eb019c0fa41ff87be3b1a0f1c06707850736033874f0d7a1ce2027c01b0ea63e3c3b387531f1e1874a7481cd009e07fc012404f839a18743a9861f11fe53a499f804f04122a24029820b13ce1c3c9cd81e315e5082e54486ad1a5e0c4c2428af28413013c0e6861d0ea63e3c2be8209156e082c4ea805109de0f0455d84d7077a350a105cab70afa136c55d83c11f6a20ac40a83e6809f07343a9861f11fe53a499f850b156a345c0278a070e1e4e6ca3b8dd684130a4c0298d1683ff4b8c0f784db1966078c54c8b3715e62cc45998293078239ca0f1cb09157e0a4c10d8dd6839b006c4d1402b8d5a00aa0c4cc2f0cc90206033808104c105fe0ff90c08203080464240fd876a43b400c40ab800645c402f801b011a09b41388265012e026c31a820901fa05fc0c481010a6207347b585330cc241dc62b900f093641ec1718a450a16078c98480ab19ae006439180df076634140e889111e8a171464841cd800602340e641e383c623cc1b641cd803610bc6f88c2304162d9c0f1410182fe082404d827104da017c00d80030e9a43bc32f8c93184630140804189a4da14c435f818882ff03f410486350136025c132827104da0234001917100be006c9bf8237125e05fc2ba926d0416291428f821d039a0e5c11c930d091e2a2211cc23f046633fa10ec01b148a147c02f89ed24da18d47ae9009295208ac2a48fc320ae087438f8397047208fc1208d5484734c3454489d9088a2af210ec003059a0b8483b834c82ff18d4046805f0036000c10e82e1047205fc83d8c2318ad05fe4978a452012074428f845107f605fc77b4239a5b2078a10ec05f125e006c11c80930cc219541a7820b0a3208744f6423980060b3c8dd82391ed61a7211cc3bd1a0508de00186751bc2253c1108582843b1c7c20c8a57047e07c42e18d56842f05443bc40fd841218d404d809704da000c8b8801b042e03f433a88f31bc2235c4a7803f184651ac10e91c5066a394a10ec3350612396a07ec2170412026c132827104da000c8b8805f125e087411b80fd0cc20ef41a785191cd508de31a805f202e4714a30946b1ca631fc20480c3216a106210ec05f000645c413682710412085c4978237012e087211bc6a301f9087600d91c50b3615b4033863500be006c9c8901717c251cc7cd8d04842f082404b827104da000c07290ef03124dfc8948f6b1f3615b482b83b31ecd082600191710411082e486907a8413017c20941f384e209b4001937b21f237a20f8cfdb158d073600d805f13da07e40128dd1261a0c3c2e18743039a2af20f1c01b148a017c497851f13da07e401281d11ba24c3489f834283a324bc1ac89f108310406012826d11d6099413881ed0e9a43bc0c4937f0cbe324c39b872b0e5a1aec47a86bf1ed6143c1718fc3051215b40e88097129e382c08041d1a7d6118c7b3410180ce))))) (q (q (q (ReplayFast.packedGroup 6 0x32d40bb8bff07c6008464c417791a2019465e861300160a4400d81770e560084a888a5082ef2344306800b0522053e37c84af024f0a2c332406591a2536c083812705ce006c2df800b00ca2ffc16c951118ea30ac0a78cb504765444615800b05b231d4167834b28da31ac3de8c99126632aa0a7c01b2a22183c16782dd06962fb451a4065801623440a78cb50c1e185c12980650a921a520a7c8d107c604f62048c98824f049c1d988d0824f536c09382e711a2017c0058427095e4ba414586e92741049e23188d0820f14e45d680db00d63074a6d8107024e32bc0cc8a6a824f041c00584af001601ac06d8c1d29b629ac0cb8d77190d041e06d806b001614dc0838baf0302049c82292e8824f002c26d86a518ea53846609016820f01ac0a094db0a7632bc0838ba3084a046e2068c9e820f036c899800b0a7614dc5d78ba30f6a06047d681bd03ba1b7c4988549087e049c24f84e709fa0a2a07bc4171979037e2d791b91f7a1b9c378823d21161dfc67384270585036e170800a80ff18ac07b847080d74694005405d8042002e7b5800a801f14ec29c8176801704f4661806b001e002c6078caf0932029460e400b801e01ac09e800b198614dc6078cbd195e1b542058c9f00fe017442780da80bb04f46078cc3001632f40358caf0816327c03f86d5001e14dc02e80db8a42063c04e405d827a303c0078851111a0294661883708d232ac3ae8141001632f40358caf0816327c02e8c1d01be036c64c40df8a7614e401483a080bb003c0358141027a002c6618537181e32f46578bff0daa01742058c9f00fe3dd42c68c99031e1484427875d01af08dca888c2a80bb2ffc0358caf027a303c0078cc30932124c60e8cab23f21fcc018c031005e0172007c107001e01ac0a0813d0016010c6078cbd195e307406b80df029e046c655414f99861b542ad8469106e317a08dc05f0235037e0078141027a303c60e80d701be010c02f849127860dca08dd3c32905003e083801b001632f4628800f023632d2007c107001e02f400d8c231856484c3b8875d046e4bac64c400f820e006c0058cbd18ea314408d800f1969046e2fd824315c9041e0a0813d181e03745ff409b80fe01f4083406b9986002c65e814f00d606e464386d7028206dc60e853b0a6e14e4628809b0132046c5e08bdd17ae14944788bcd0646125c66584811955046e00585370a4e00b47f589b71726046c1518bd880d705040a781b7183a002c65e8cc30a6e01ac24d8cab06d620dc4438fa104da321a035c141029e330c0058cbd0ab614cc366806b00be027403f807d193e30f4433858f100e21b413c406b828214cc366814f1986002c65e855b0a7614dc1188c9f0b4a078c03583f5100e21b404b8279a4aa171a0f1c1410a6614b40a781b7183a330c04e80df01ae3fa46288279092e32ac27a81e308fe138213cc01b025e09dc58342318282053c00592d1076906de0da84b102b605aa0a7c13d181d05067b588d0827b04f400588cd11a2105c8e288ce827b3dac0a0813d19860a042ad85370a72327c0a78cab0762189c234883f107220ec3e288090766109464c8237185606dc92b894517a230f491c85a72582151c13b855d045506de0a08c9f19860a040a783b3084a109c214813d082e32bc00584f90b8a0fe40db85231ebe29d404789b100be0ed20dbc417195e14e40db852504622f5c53b85c3011e2f4c00d89b4846308c40ed8126846323c40fa41b7995611a441c8809193208dc615883b0c4e0ec42ad85390a6624e45e18bcd24721b5c2e08c870a8e098c0d9855d1eee08c20a7c281029e105c657414f8282327c09e853709e2126c5e24141881e0a0209ec49119860a048d6813d029e0ecc13c8cab092e307414083b304f2002c17384090852109c7a382d509c2501c92383b509aa05040db8089069906de0db8c8724720b9c29b8c3d04fa2f741fc85c884fb14dc3a6852721f609ec19e8b7084f314dc17384f11d1a1bec214852b0a5a11549b88c3d04f22dc40d98337190d08de29d85392645053e8d682e5195d04f68d682e5195e0a0436691ad092202341d9852b249a14cc18184f1081210a421384f707ee04f4270827d22562cf209ec6cd0a6614ac1d9813d2472139c9238237029e082423187550b8617a463a4303a35a0a04173c40f193d0b9620b828180163dac65e41cb847a1672083cc3d0b1e327a04accb507c62ffa005cf6b11a209bc66183e1001619440018c75190e072c6578095196a1a2413383e107660a042f285cb0c2a39fc08342818766118c83484b90b050256328800300160f84661861318ea0a0464381cb012a32ba0e5c5370db206740e588530a410a061408caf081a327c2d791fe85031bfc10ac3030ba21a6c353828083971b640ce83e6820f14dc29c83b317b62f54037c2e7060a13dc57884f30af2072a005c8d10016038400d810680170f841388379181e124463a826f190e0e5c005818f011e14cc2e6806f0a72268c19d8b908017330c1f08c7509220de41378c87072e14dc0058cab092e307410a806f11ee298210ac267187a321c299852b21ea49b45ae82cd24a1002e1338c3d042a12441378c87072e23441c48aa1193e0ebc2c785a910461dac3e287e70fba0f9c3e98c090016191c322864904ee30ac63587a92376157417283212126) (ReplayFast.packedGroup 6 0x6c3518695069606242b5856d039a44bca2c4065831a093a020c1450765000600086ce80730004570402d8002075a006c00303da0814020802d070600e41ef8feb00ca0b840c290370cb2431466493eb1ef2243453480d9113609948ab8555001a22ca032c00303da08147b5838300720f7c37c85cf04e2118c20e8f5906b10106020800303d90106036802d1ed60e0c1ef8041083a09d492b90c508c63f12020c383040a049481b806d00ea01dc02081a90e7e01b4016838300ea0494102903700ee01040d48483246606047bc8f6b1fd6070c03240418272081401c81bf03ea149c29486f31f860c3c1fe85490a9e332c16780410992228a03bc38307be0814092903700ee06fc00183c718a501de036838303521cfc036802d070606a4241923300ee152c01c826502f637249aa8205024a40dc03a8f6b1fd644bc032c00303e60194163407780ee053401c407780da0e0c13283df040a049481b81391ed615242a786bb01b24a142de8483126206a41918285016e117c7b340758cbe00e2036cf6b00720f7c37c86e70b9e02e4231806d0cba194c1b084db18e60ee2036c5cf07be2a0c01684631ed60be401c80b918de1be47f58349178e0ee466488aa80cf0a0c14b403987be0e0401c80031ed600b40f680751b4a049410290f10426445c049903722b245ac0ea801d006600d423181af19520b047e286370c4a516201cc00307be029401c838107be3fac04982711f7e4f5c94482650a4e06c41de90fb00ce0ce47bb83ad0e9e4fac2a781ac80cf09c47df81b103520f7c0f6824f1e3500e61c083df00ce07940ee81eb007201b404981bf056a14a41de8ccb119600b410e84890e8201da036c079070206d491a8505006e253a01cc06700f207740f2838107be00e40da8121058a25442828ccb017500e6193832500ce01e40ee81e50702024c0df82b50a4e14a400e80391419019e033806d026a07b2036c325017202647df88f30645019e0a1832304e23efa032cfb11b41018e21681f480bb179c33c94a9014d002e0c08f0a8003017400082f1001500060008f6b193101760338f8500ca002c16e8f6b190e2344031800119320174657819b18ea31441328271187a32f42d385570bf61b6c2e3887523e901ae030803c80cf0b64005406381b63dac60e403d81ba439c09c809d06620eca018c03d0026068c0d581e0801f00c4031400180da01ac64f8141001e037c65e800b0002127c1bd86a300ce102c65740678016127c31883b30dd21bcc04d84de801f0504032800f012a0374036806b193e035c405881f00cd01b6000800f028201b403f809580d6025203fc00b093e0dec03f805f28bd01fe005849f00ca4b4407b92190666185c231406d80ca0504000800b093e03742c680f700d614ec29c807f18a201b4615825d023501b662d8064800301ac0008caa801f0004007806b1955019e032858f0235003e0358141020e2ffc00788110ede202c40f806d197a1d74432800b093e18c429c8c51279232d41bd8067193e102c65783b30dd21bcc5d6809b926202f2033c06508fa002c24f814100d6041c5ff800f1016207c03280670eba2194408876f00da32f462893c9196a0dec04d813d22ce3fbc285413d8016050403292d1051601ac0838bff001e1d7443288110ede202c40f806d197a4f2465a813d0ade185c2cb413d8016050403292d1051601ac0838bff001e20443bd849f0c6208241998b05099203fc3408c1d05f631d411f8c4280db01ac005863100ca31441358c3d0a8a163c6158c9f23ae16bc3bf84fd00da2c12083c14100d6041c03280dd00c20274005849f0a6e14e45d38bb5175a0ecc5d78519099612046578ccb0645041e03280dd00c20274005849f0a6e14e41c18bad175e118c29384810d7a4d541f2941e81ef00b41bd406180f201ec030407f8f82030a000cf6b000203dc60e400180fe2344032853b078a20fc41c8795101208dc615813d000232d406e924117fd000611b8c2b0a7614e409e8cb5020e15840a58001079504f695b800a820f08dc615853b196a49046758bfe80ff01fc63582cf001501fe0058065092203dc0838495195e1bf464380f50c5601fc41f87dd05620cdc08dc265187903de46880652a5601fc41c8809046e30ac08d80f717fd046e005853b0a7200a48d583cb196a157434a4107877a307207bc0dd1851037e00586a30c26167a05ec4c9041101b637886150ba1019600591a5001601b465a8065195e2344a6d80bd082e32f430980de817b536c032811b195d01b60328caf11a2536c07b8107197a053c3c187d1101a103464f8c5104de099c6438c3d02ee0674036816f17fe000c63a818f017a544461582370279063e1cb800b055248442fa8c2b0cae46e20b7c01f02dd05de120800318e9053e657883b001612dc24f8c1d02ee32aa083c5bf029d03dea6d8065195e03dc0328caf11a2041ca6d818f17fe0f8c64c84090235063e005857d031e32640cc835f18a20be463a8241037236f461541b98a7614e412e826718790666468801b0c1a002c1488065195e536c2068c9f0b5e1dfc04184010b9e19947c4828b08ce13f46148cab183a46bc24a8a74831f0fa46284177892a0f120a7d4db00ca03dc65740658016019465e86f902ee47ec7de93f90b5a053a0bbc8d100ca32f4083800b0c26)) (q (ReplayFast.packedGroup 6 0x17c54140ef804a017c1a5816902ca05b4009826f04ce1f04171946d049e2e147b5805f1c8202049f5943b0b960e2c7d38346802709bc0c8815901de1f048d2827104ce030c1e984a9004a004c7988169170a0e8c0cc41598b9e00940b6806d01de12742e5801b178e01b407787c1151a51b40ac900309be196c52840ef8f8200941e98035872218340b683b3006a020e39b85af010610047b581c3071601b440e872b0d8213f45788a5d129a03ba0e1c01b00d23dac2d780830802179400d90471216070c21284290c2a0d747c6866f00fa0d1472041c38bca006ca4a40838036020c39b41bf851639fa0dec37d0f9106e67a8907e82f31af42918178836f0df4a0241b188c206c20dac171033106c67a58198835f118c0cc41ada45624d20d5c97315560a8c558416f8b763f1203fc39100e718d43a9859506962f1c034881d0d461a6c039860f03061474578807f04f61f047d3407f8492063406440738d3618d403484db178e3dac2ca875300e601fc30f85e125f101fe34d859502de086c578840308921012039c5e500fe01ca0d4c5e70bc6179442693ac8347524412a828e81bb03741b640e18036038403740eb8882006c07580af184d067638d860082b74c24a54843c8103056c2854035806a02020cccf6b1ccd0646351806d0b3d063e2489471205e39a2037c6eb0dea01bc0c486ff074e1734312818f05e501be11e806e831f017c8a888808313062402f85cd05d60bca0c4d1c5031e06245418eba831f118c0c4c6ff0df21bac81a417786ea29820b7c60b013505ae1108706820f079446582f7020d05862c28ef082b7009402f826706962e120a9c1d107ba10620a7c03b1f0607ac2b79091045e308c383906a829b15bc2ce86130286224a0a5c183039505163a688d882871a9c34d807e8283060c2ce413f8a262b8a09ec5e5292904e66e38ecd1e66354479a86c31e6d04d6574851915ad0486227850a822f28fc56440dda77e02e609f90be809f1a8c0018121004a3ee408b801b06961d4c2ca881d0d3602e409a8161009d02e63a980b9129203747ec404f8242009426e881d09b6045c00d8bc71ed61d4c001854f026a511c027848b05c609b497c41358006187c137831c809f045c00d81210696207401284dd00063ee46c18f6b288e24a402782c9026a077c6fa8a2504660e5c5028ee2826b51e47208ad7061a2d22090c11700061cda08dccf50519045e2cd856d272237c47b5811b267204849f59137022e0a24133826525f1048600184a9185a02ac1388c1282373dac001810b095202ac720410b9ed62a0c73340db8322263406d4107857a024a07bc173005a1fb41a040df93ca170c4f040dd89ba136c80c40db92fe269c186899281b311bc76e40d79ed636b203cc6ad11d5008e185800700f24bb4185800700f21d4c2e5910304e23ff4006849d205a0df4330828b004646bc7ac82d10e3202f203cc30b1ffa104a033c0792109001e7b5830b105a0374012830b1ed6029c2b7800d01ae001c06d822101b2095c03340d98ea61cf433a856f1eee094417f80d9267d036e33a80db0011001e06b830b004a3dac05388ff056e001a06ec02506163dac053800d03b6035c38c926701b719d43a9856f0e7a0bfc578933f05ea0366007837d04e9035e3a980d7061600947b580a70ade08aca0d8b4304b20df418e855481af00941858f6b014e40e4012830b1ed6029c2b787530256048448180d70456506ca788623168653dc1a1851104b219bc8e18af104ce0c3c44f40d7804a0c2c7b580a70cea048471c82cd0011035618590f5110102f648f937481770aac19f409b9342060a04ace6f1ee2399203ec3511fba25ea03dc26720f501be00d859a80d7006c9c8406380223272011c3b309c214ac362806e801f000c13892ed0766003c30788ad1ed609c41b4875303061a6c578807f205610fc0f281dd0732008c053404184e24bb201ec3650576024a018c2211bc100ae35790770cea4e6a007c01b0ea600ac7b6800f006200f40d581a3054e1cb402080a72112540c2678062808309c43a986ad0c3500f601581b70ea6006c018809b001e3db413891d302b602740b5948300fa01ec26b937f0a0e42240a980a706ca0b1448740318ce2025401891d2805700f413887530036135c26e80592112186c7b5802a807b09c400d83bd0082005c0099219007a529c3a98013012a08244e88369001a186c98386ad23522bc4053810b05ea31fa020c041077a1d4c00d94a7012a082403580bb0b2a402c35691a7260e029c1b782bf18fd02ee3a98041294e4c3a020c3bd006a00fc053832f007e00d402084e0817323fca01409b860e1ada04ac72b0ce60352040c02f087d01fe1048af1061d01e653c8092801f0e3400791d480ef14942538fff042213e40fa407592d6147c4de406d85ba1a8c8d292b700da12bc25b869500ea01dc156882d02ba05a400d94ff059e0f4c127802f00f210d47c6808100fe0e2c30982710a06101203fc3d30036474c13a407987a600bc95b8f8d0d46469403684af096e1a5403a8077055a20b4106801b0c8215f403c807f12f63f74720407f80fe0d44725940b115d01fe1a885151c9501e695b91a5055a1a8c416820d1f720d1203bc2ad105a08340b48fb90ad653fc3e48c8f037e3fc423b838b068a230203ac66300db) (q (ReplayFast.packedGroup 6 0x224c0a68f4d04ae41a2071c0a7029e15bc032801f28523d4c30783b3028213dc2db92570a620cb40d982748123007c0488ec328523d4c0788dcf07663b14231842900be4f0c1da84b10936035c75e923f1d5a0dfc6e7853109ee060c2cf4091803e062410a401f9c860244071900d0352007a071ce4108d6390c2d790c904ce006c0d48cad01c6083c2c141a98026390a00fc46b012235d4695801f1c8203041d98d2b1d82106c2128eb700920f0c1218e4083370d2c1278bc70319064e3c28288828f051c50d411d85aa04740c6418b84a23dda078c6a3234a064407841519a8605446dc416188be05820adc065184501b678d8f7680cb37dc0ad80651ed601b40c5406582b63dac00d800d0c261d3c00180a7178e0d2c034816906fe324c211806483170b64053415ba072026e307809a820708041ad810311b6103c0ad4179989e38520adc10309da13ac8654147940e18ec50141338882005201acabf006a2a4208bc133022d044e009945a820b07940ec820b020a024a02ed03920121d4c24288ff0e790056001861d00263dac30e80151fa60174053849d2006044c4a485790066051c28581b502b610f49b382cd1e35051e2bc914f044606d40b894a51d9e34bc1218ac88227187400a8fd3014e127400d811300661c3c7ae4113959209c44d58c8b0e1e52b202ec0a711fe1c3ca0d4015a00600940018147002a044c5df8633234a01720a3c147000605e409e8fe482f305e40a38003004a187400d81ff12ee09c46454179828e000c012861d0b9e006c0618f6b04e209bc0198beb181a322c4a389ad133e0d5c4498e411842265c0d48178828f3dac01281470006029a0a3d3091eba31fc8448cc704ae2dec0a38f79056e4da4174865b289d05e612a90d920d20ecc310415b845200dc0ad41619e9614020afc7c10722013c2cf41458f820294390872304da115c132915502be000c1a588b5028a30bc0c881cc82bf115c7b5826d0f821c8ca0c82ad20023c9c72084630ea60d120a2c7250ea606c42318cbe827b3dac019410383ae437a030c0110442253a019d41919ae0f4c09e8103028a335c0308b9d006600bc13882650c3a0f62081ccd702be00bc012801322563f1408184d282bf0f4c66b41458c6a335a09ec2ad19ad01de27386e100ee12fa09ac4411e6204f450241338036438a065c05f004a032c25c820f04e63d8a065c01b15ca2afc2df82671de604cc220801b25d6080409a80cb06a6028c548413584ce3bcc59340cb89724c2422081330402017c54885db0146523c20980cb0cea12ac4718ab28267017c4ef40cb8532176c2208605110a200c02f80bd1615028e2ed8f2e8017141403781e6800f00e400681350072001c287800b027d001e57481450072143c09f897b02be0584051800709ba04cc1a980cb1cee01f400781988267277c0998abf0e8a05e2099c13309ae2b720bccabf1592277c02890ba81974a8c55940078cc21d4c18584dd017a001c86a40a3807204fc05181bd0825028e5748ac902c200e409f814512f6143c06581bd01462a440e9809f15922b9c55f89df00a222fc86b8ab281972afc3a2897b036e0df404687c907aa277c03e805103922acc0654161828a045a0afcae5214a3cc44bd812b02be0584573866102f22afc151820315a6523c559830b06ce02f20bccae50bb62a440bc81c9156505e6572871b12f63cc40af816115ce19844ef8abf05461d141cf87fd1086135c56e813302f232ec557417992f62afc57282a30e8a0e7c3fc87e902563cc40db8249011a0aac85481cf2305057e0958abf12f62b9415190a51e621d1410182050fbe1f24647808d06a649d455788c921520e7c83f8a9102be1fe20b0cabf0546277c33d8ac8828b0f7c01ccded0a1e28ec28d935b15ae1af40a2897b03f605e40b089df03160d4ca2a8193100a4a8421a8ae715220aac15980a300722a8a0c5c9df157e05144bd818b15ca3cc4151908110021e1c1dd80cc83171af42e783b682c30dfc0bc8a3b0a1e4d6c28d8ad7028a1af4402818b0e7e2b9c2e78ac9022e167c231816115c9062e35e850f100a066ca2a8435056604a4331873f068a035c9ce8ba882f328ec9ad851b02f22b5a0a2c17900be277c0fc86bd028a062c1bf88048317099c2df801b15ca2afc3a5805f13be2b9c20981db031651541ce87fd0ffe225443f8ac921c616148bc41db957e3e2c80281df28aa21220a2c14503b5077e232847322fe2b720edc05f08262b9c00d8ae5157e1d2c4ef81f91592438c2c286990b0600940ed83b320d2092c12a8aaf28aa05cc1ce8715250d076e02f911b1ead075e98b9086838f0c2c0118185824a0612067c8470f0e130c0e981c7019d075628f931b06b644420e8c1e91a8d0736160809283973d7406141c3991e0f1c8ac416fa7d606c20b5c5b102dd0326064802482b30c641e841458cba051209bc20f0b7104863a581368233154c80440ef800605aa040c74d0e0100d614c811880270094889802500be0d2c3e08bc7003a00d4077802500be2f1c1a5816902ca05b4009826f04ce1f04171946d049e2e147b5815901024fac2e58b67068e0e2c73f80c326b222a406d8ae70d120e5c0908e2c82b33dac012805f02d2093ca368bc704de05940b6801305c61f04077819902b2172c5b38347071639fca574159804a) (ReplayFast.packedGroup 6 0x17c002863500360c2c05e86750102160c03080b90ea22c6c11182b51bc2097c5fc8dff024d02061ef806f1476001402b801b21be1ffc43f90a50882018c301406f80ae0f7c02f93b708820a7c03780810632272c1ad80e281030a7c220948f0f46174c2ed8589161e01ec0018e4e80df170c02b406b8bb20b2c031c57d0015001602b83df00be4edc2208413000a018c4ef8a0b14520a7c2c385c30f45018e02b8063157e2e642c3805f082618d400d859f16fe01541e4406387be015c002805f08261104031829f14762b9c98d87fd0ffe225443f8ac90182497c2e1819c80c7017c20993b70882006c03180f90595018e02f93b70826509c38b85d30bb6018c59090a320f62dd41258bef14f9018e02f84130882018c5fd8ac880c71104477400580be104c2208ae914fe2e6c5f3829f11de001202bc01b17ca2e5c1ef8a7b06b6017c51393b715ca0c6498d87f90fd2015c2f9805f0036289c5d880550006006c5d883df14f63dac31a8d2906ca2dcc868824b20f63bcc035804880af006c1ef8a7b17ca017c5138ae506324c6c3fc87e9100220643fe879902062f645d8805700aa1b1c5e9810116a2067c1938f9f28462dca02bc05f0036289c5728bb100aa0c6431a8be30b3e430c1e4400b8006015c0058fbb176e2a72005c6351ed6015c06180630016516c56440638c6a006c02b80c315ca2ef40038f6b00be01bc0018081010e018c49785c3019639ba043cbbd00de2c9a031c6750e261d4403190be8103006c5728f6b01963b0c72085c303e101be02b80c30c6a50c45de800700be3eec5db83d70e4a15c426b8ba503f9015e037930121124c2463f8f5d099e0c9c9b4805680df001c043806f000618d47b5945b014650c45de8081079e0cd456480911a1e3974122894680df18d47b5808728b650c45de800700be01bc66d822d045600ec33a938911ae0aac19a8ac914d6051c96282cd1a1e085c4a3406f800e021c00186351ed6516c0518bbd0152089c2bb8f6b076602bc03788d716360ad448292c5018902a631a8f6b28b6017c1b140a3977a017c31a9431276e110400d80a9240216fc116822b0076235c19a8b7f1762028c5874087800e021c05480dd003646e485b40dd8e4a16aca548573174902a600180ad00f6315c2f789c0810f000c005863528622ef40038f6b00be02041e7809104ea092c0778087202e0cd44a38ac881230b74131812720f5021e024950504c603bc0a980188103087c1d9406f8c6a4bcc01d80971bc2099431e400b80362ef42c14007800e000c0bc40078016006c35680e51cea02043cd8f6b010e01bc2c180071cd50206072801b010215bc1d440818e9a039432f808100063d0c1d99089015e10fc2d789888103024400180808123039402f874d0cbe491c9bd800d0121002e001800a81230b7c054400b9cea03947b586350036002c04080c30f36021c13892f31fbe024402f80bc810f4bac0c186bf0d7a1a6c3a6937f05be42dc8f4832b04e9020626b80e50cbe006c8448c230e9a00ac03d81630101002e3a680e50cbe0dfc00582090d7a006c255842f1cea3dac31a800d18464bac06e812d01c21c240c78271096a08e404340e1801a3dac02f80e1076904b67b5805f003607141a78e40824f01ac62b40f981824492032c9df00ca2b42060c5850b122b9a043cf6b012101e607c8f2880cb0804354405796f63eea021c12d27a638f427140019eda000201bc5fb15c900a67b58000804f009c11f82411aa5009e69782431d9d00267f88126800300a40008009006e44dc0138c2329d2404a01bc001005200242b694f30b3500a60048001005253bc75d40298002002437b830b2612021a013c00100121bdc6a181890332000c138826f1d76404c6c58ee3047e01e406092068013005400081990012009c4c585fe804f3c54000819907d22b941218d4280133c54000818903320fa498493eb1a8637cc06183950ac62b942ff802704e2099c6c58e2101820a92000c1990052015c0008f15002a17fc57282430482055c6a186191d7500060cc8189005200049f593390b3d000600180571fea15f478b8029031206646518ebb0012010c01281ef1fa642546f981910a163c6403283ed1026205c44c804f04662b9c06d8aa90d0e0c44000827f1511002602b80a70052424401b80111fea002480482fd0ade3aec0c482b70aaa054404e81a7038d05460b5882880af00a4001805702a2172c08c81858026029a0a8c057000600a40c4819927d62f2c4fb405780063aec014818903323c540198015048221144bb40298006453c77e818903323aec0c28d8b0362350c014823f0182015c16d82cd1dc6016c1cb897521ea2f2c4184057833206146c58d4301823f5c75d823f04ee06246dc815100ae254c3b882130f7606cc4b08e21040e4b041378f16836306148a78189033206cc0d88033073506ce133816b04ae4be20c2cebb031206641388265030a06cc12081b11e2906ce0d880150bfe2b920d8c025036207940ee824e83630a1c68c870f204106160c480a51d7609b47718199072e099451982711a86054411f89d51e3606148358f771a322b94392872d0aea17fc12d90b9083106a60019170831318d407380ab00063aea0a6c13527d60662071c51f037102466ba801f0122029c07186130c22182c2e5814b0232)))) (q (q (ReplayFast.packedGroup 6 0x3e9c034804d0036057a034c635049e03c42cf859d0036178c2b580570c2e11dc03480710d7e066a034c56b0bc603c430b847700e20d1c7f88365012501361e987c10c6a013c8e9807e80973dac69a404580062392015c673009500a686e8b7f000600ac00d8087005a00a4046402b872a0134341802b0e920114016801d005201a409d9095215a26ac10c82ab040648843fc87c70fd229ac0488ba306ee2c3c11185b51f2615a49628e3e8123080c01685e5011e0f540e781d5176a1d3c39a820916ca1ac41aa833e80d300b40148069011b2b2404689aa809b00a44d5802d009a006c0438ac9011b024450a404d808a00b402b8029009a01a40468ae701222862046c0450ea602343578ac9142a29ac18c866109562e9c0aa8bb4811b015c0148069072a00b42ca860f01360504578808d1592024618c905c811b00b44e4808f1425013685682ab176629ac016801d19622d9431d8bb501363852022c0290cea26ac5d98749011a021c1ca8675005619fc333802d040601ac910841b0ffa20045648923124a2eb426f8a6b108622543c3808f019a0f54026804503a6028409480d70d26033c26280f523ba2082043c13b010d023633a867f09c9021e00d93f08107118c0854081800a118a03dcf6b1c8101d65aa8b4513e900667c8801880df3dac774401b8f82006c5a6834b024a08140e180751f4e01bc03d4075969a081400d824f030204940e1834b1ffa030c0068a5b027e0f0403a407b81e230bc160824880eb00543e080c3169a057400e801b00d6179430d8f6b00ea0cc41be8ac9028a031203ac1691ed6006c2f2834b28da093c0cd8ccb087e13e4735407184123ea427d814880df01ac2f2806f001e1bdc65f406f80e60192035c3b300ad019600e8ed680c30fa402f4057802a03c47b5800300c2007499f8057002a01ac032826522a90196030801500ae01940358099003a3fd499f801b00de024c02e804f129e029c61780d280df005400e85e729d20f6c452406b8036474c90c83d3014e42442f3891a80cb018400d80a480af0054136805680c3005402bc01d00ae01840018f6b014e4cfc02e4063814e22948048753209d018602b801d29d203ca02bc0ed0dee3dac00e8fc5103a015c164827523d20aec47f8cbf1f01015e012801d1ed63f14269801b01e2024c124836502d2093c27c819a8073007430f402b96fe2ecc18d8ac8803b000c2e58f6b003a182c308814b00261cac05388a5023215bc176825104ce41aa00ec1330b9e015c03185e500c2007421f81eb00ca185430980030b960bac0158ccb01fe443422584b7220500ae137801d00c6000c0328f6b00ae00940538b9f04e21794030843f03ba07947a086150c2606ec01c8a6500564cca01cc27100c61794030801d087e07740f281bb00ae01940128f6b0c2a000c1d58f410c26006c035811324d201d47d5803880d700b4872405780c6000c2f28061003a10fc05b80b32772004c78d401d8026018c032861300c23dac00e81130006006c137826717d641a403e401d9ed616bc03180650c261794001802d003a06fc83b8ac904de01ac0e38a650612270a00ec06300ca000c7b580a70b5e18542f2806100d63f947e994a500ae04ec7909151253a121497a936b25320ad41138677003901ae01680031c8101960318061000610dc032808b01050196032806102790196016819880c7004c2e580610006099c7b580a700c60ecc66b860b0c22052c2b7811916861cac17f818a80c700b41d9819880c3000c03095031ed60612030c0130bca018400186110296404c2d682ed035a3d7439b406180060184984873680c3179400183d7226e0f347ae80150c2a0aba02fc033005900d626e83bc801700142548035005202b40029097003600b40468097089a018489b85f120d210ec8a7853f001600fc03d891b049609641348f7911e24e1c0748261049a07dca218a7b16e60d540b98f6b28961d640d0815b0f3e45b45f24035803606a42c1402d806a0014254805f005a142a02fc035000a017c014801b026e510c14f8bb080bf00d4002806301d2142c02f80e70f8244dc030405f84ca017a031c26300bf00d402f850b20d201860b8802880bf00d410780eb005100d6001803500e22b244d5829d16fd015e1118e84806b2b245d882a1135500a60028028805b09b404b80030fed00160018004800f1a245734005800a001c00d8f6b0b3e059c7604005800a001c02f948b0825001e0038004801717c4851400583523dac31a805f0036015c002802d157e2e6c2e1803513ee002a01aca0b16fe01546a5402d80ae00b4574803500c2017c5159137176a08640ac4061805a2ba402f8a2b0632015c14f800507be4edc220806b178100d60168ae900ae017c51581210ffe21fc00284411646018c46e402d80ae0f7c220801b00de28ec1ad8081005a429401a402d805a0f7c0378a3b01020d6c0308365000638fa030c02d0102017c03783df1476015c93a8aaf17de092c8348064805b0f7c0378a3b01024c6c3fc87e90ffa1f84400835b070a015c14c80030036160c05687a100be277c1ef8a3b000a4edc0308aa30262021c155811524ea2abc0b98711005a04bc3048661024d021e02f89df05de461410c8c81155d018600d858307be28ec00286350cea018405c88d7163649d405d8aae8103) (q (ReplayFast.packedGroup 6 0x4c7b5801f1ed601ac009800f003a015c2128f691591016605c805500e101065bf844f00d1007e007801d003e43da01cd14f04464c1c370807702fa40c426c850880474e6c54282288037003c00e8438801f003c23c809d001e000c00d400f8006008c00787530072010439685e700ba1cda020c0410047008c02c801700f501660368074804702f47b580a700ea01f426c908900d601644568022817b3dac00a807500fa029c26c810080eb3dac053903900ea005c10f806a810f516c01440759ed6029c03a826518fd01d600a844128b600a403a8e4080fb139c036838f2062021c7b580a7024e01b41c78f6b014e4c24818808700fa0054a2d8441019a00a41144087810e0814169873680db179c13280a500d9008e04e8063004501f600b85e72526027400b85e72526018c273404b99de012c6a282b900f9010e47583a50e46010a05bcf6b1a55009e8348016800302f405f80b706e2464405f80570b3e2f2c7b5804d000200940138ae501a603e479c40d380ae2b94012859f214e037c3d8933d01823922013c027017f1104076812d02e1000686e808101da0002013c027033102f686e8080803f0744122801e817716143a380bb110a2274a7240bb8f121e740bf81d3228502de0048198816b08149c140b3803a0482058c0111a2902be00480d2813f0074a744091803a186a042c01d11a5020e00e933e80fb156c4ff40658012044a031c12518a5017e09282d5010a03ec4a581870319013e07080910229013600e82671ed600cc0024045803a1c9a019c01720d20024016859f1de60134019402f8012167a00bc003005e0114149801705362b945f5807c808b011482080ea808b00bc00b829500fa2fac057403b801240e2017c03b002e00bc03e403b95222c7c059402f80062faa00bc37100f9002603180092672160a004c0030012005c32a890d05150026031800917ea3dac004804f0e5a0a340f281dd005e1c841d5828903d60e4c012802d017a4cf2004c04f002e018c01d80090966426c083400980760024031804c806f01bc0228037193500c60328ae48013005c0048365059e016a004c083002e013c018803b0c5e1cb400492ff00bd020e02780170d8a37fc2bc805fa34a017a01dc01720d20964058848d1bfd00c602790da805f018c018802e806b03a40818ae50232337c7ad8064805f013c0174017809e00d400b403189b60f5c018403580c6136c1eb802f00631b948a7402f80c600d200bc04f18ae027c00b80310222013c62b802f013e005c031802520d23dac041402f809e315c04f80172672018c0178f5d004a05e40818263008a02c401d829f053a0d5c05b40b180c6020201dd14f2652009a018cc5720ee47ac12c9102805f4ce40318119009e315c04f801702f200ec20c802e802f00c400b8bf8805f4ce40318ae500ca03fc04f80cf004a013c0bc81031eba03d40fe84d7268e02d40178f6d016102d635a83870496098c07b804b017e02aa058c04f004a315c83b806320d23ddc05a802f08b2471494d81391ff64d6a01dc09f009e315c01d90691eee02c40188f5d1ed60ecc02f403b86fa027c0319339009e05e40818257050603bc13380bb246a04ac01d8343017a23f205dc063013e03bc7ae8265009e46bc8e280ba81eb1104828409f80c64ce402781790206030c62b90770346046435a8387051a07ac1b6809f0512092c57280cf04ca098c86380f508320194551813101ed00d626d803507ae041e026805e8177020402f404f80c6308c0319137009a013a04dc287116601ce0f5810680cb02ec1518a3680c700743a9836900ae003c032809b0c1e01cc03180030d363dac0c180a715e2048a031c057001e019430780f100e6026c00e83690ea61ab434d8f6b0306018c0538af105ea402413a82fd2589048e7b580f10c1e0074097825120d6095c1318093061e227c25881230a5d04be17a876c808f011c06b412d803a353a093c0cd2121048616b8f6d02421a9c40e80a70c3e1cb42f3805c8247053c0d24121903a3db444b4101a112022c035409184060242072c10101ca4742041c02d10964cb2017d06908b200ba002c005010501de0028076823300140d54115800a05da03ec00500f90166002805882270014382410b800a0c02081c0051351029600280a48203001409140ff800a1a3a07ac0051c1903ce002858c81db001454140eb800a2152074c0051f31036e00280da81cf00144b740e5800a3312071c00525490386002837481bb001419440d3800a2b62067c00502e9033600291d28197001490c409d800a0272062c00512e102ee0028960817300144ba40b7800a266a059c005130d02be00289b8815b00144d240ab800a25ea054c00512b1028e002895c814300144b34097800a25b2048c00512d50236002899280ff00144c84071800a255a034c0051345018600289a6809b001422f402f9de6017a005c161000b000c7b58635000a039c055800b1c81004e01283d3005e18d45e3946d009a05b43e0801300c2006c7e98f8d01862d2c8208ac91ed602741e08a5f1ad6023c34540619b0601343e080c3009a01a43e0863527d644dc2308f6b00c101a631a8135035d004e1e9802f0c6a004c026816d0f82360c06192ed00d20a34231814c80d3315c32a8c97126205ba026c16902da05943e086f71ed6) (ReplayFast.packedGroup 5 0x2e1c552805d1611019600180130425016655f805300b1012e341804a8093012407180a880c7003c0cc405d801e453a02bccf50239012e2c58032804700244fe80168017002c18980228093028c189808c808f3f2c0c94011a0020042022c02d000d010e00287c28067030401d4001800200ca01ac001006900f60008bb08077000457240398002019201bc00101c900c60008194805f0004057402b8002033a014c0012799009e000859e804700045164021800202b200fc001172d006e00089fa801b000403f400b80022d5a002c00b04e20034079800500023dac00d4005801600340658017001600141328b5b124e4fd2005cf6b00020994003801720d20024005826d04e20294001809b14ce28cc08180132a0603f4016400b8016001432d826504e203cc0658dc9002e12bc25980948017001432d8661059e099413680a50016006600b80068017372468c817b03d6019a002c26504da09c40528005000e002c0068099077a0b3c00b800905b241a404d931d243e19947e6862d00e6250431e90270216018c06a8eb88017001c1328271013a03cc0058007000a005c5dd9292801700041de8533004e002a002c0010032001200dc0811ecd00660008009002e007c00d826504da0294001809314ce28cc00c8109019e02bc00e810f008e3daca60401f8002006c132826d04e2029400480170006444c049809b14ce007c9fa85ef121a00f415b80e9204e00da00fcb5b1eee04140648cf4803b0074000801f14c60a7404b401f85420a7c050401d800200c200dc00909ce02940098003016900660008bc9002e28cc06e4015800200ba008d1910085003e0008080800f0014000c0030002001c007801d1681001e0098001001e00747b580a7000e01e401d85b2800f003c000801d1ed6227c00980a70022015c220857d048a0ecc5cf802907c6006c0109089116200ac00340118002007400780131ed6418a000c01300061cdc0358011084a4c24042800101663d748448f6b086203c400180130bca41ac8858083013e00e492b401180d6000c000808b1ed610a42b780130bca0044835808900290046000806b1ed615bc00180130bca4244008801582862292000cf6b00d6179404880150eae1d4c0008003088200640168029018d006603584290e9e1d5c0018013014e01742f2800f003a01248ca910f28b6006400b906b2142071c7b486fb0832039c8078a650b0208fc047804a800301ac00a84290002098c83540019ed6000c00980a700ba007c0008015002e008c3a9804528b6031a022c441010d008e03585e5012100060018757008a0004011405d80d6109400a401f8006))) (q (ReplayFast.packedGroup 4 0x660778018803728cc00c40179de6006200ad0e9003100460148008801f012c0174009804a277c008802d001201440554009805a00240198015022e003a008c11700c5002e01d800b063e0c5400d400d801a000c0098007002e33d416a82db059a016c8c8801f006e0024094812505c2029402680430496017c12b82590162015c06d80b7002240e401f82250062155401c87091a6e13d40e04011809a005c67a9191005e007c3a4811b0046047c0618039006900360038011009a0b340018013021a010c004801704ae011c5a9801f1102003401b80b7046a02aa008c04d059a0b6c00182e1000e043410c8043002e095c12c80ef1eba003487a83a50022520c0e09253044a1552006c0ff003e00bc0158317006e031414f800c806f0a74151803a80633b2c76d80d91af500a602980550151007e00f80218012001a00fc041003e00940188027157e00a40108037007900a600f80250062009c014802d00b2003a014c01f004a00c40138abf005201845c1803780a6003a014c01f00d2104c5bf80bb1415003e0078d52803f2e645bf8065009e01a40188abf00520efc02e8325003e114c01b805307d6204c40d881510821ee43c4887d01a21f2c0e9871b098a2e444418219048d017601381cb157d00a655f8065009e01a4014801f10be) (q (ReplayFast.packedGroup 1 0x6c00480110032002c05b400f8042009c00f800f00de0e5c06b80b71af200440cb821300390006009826300020084013801728b5002e00582a10091) (ReplayFast.packedGroup 0 0x114001800d1ed6001400980210002001c0079113002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36258 : (runProg 6 (evenMask 217) (s36258,get4 s36258 0) p36258).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h34 h38 h48 h82 h86 h88 h90 h100 h102 h108 h112
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s36258 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z764 15),Z4991,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1922 u102 102),(R Z5992 u34 34),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2880,Z7380,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1154,Z5191,Z1154,Z1154⟩,⟨Z2122,Z6483,Z2122,Z2122⟩,⟨Z3068,(R Z7555 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z446 65),Z4328,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,Z5451,Z1388,Z1388⟩,⟨Z2340,Z6776,Z2340,Z2340⟩,⟨Z3224,(R Z7737 u34 34),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z648 79),(R Z4783 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1545 90),(R Z5714 u100 100),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2657,Z6988,Z2657,Z2657⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3668,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z960,Z5040,Z960,Z960⟩,⟨Z2001,Z6140,Z2001,Z2001⟩,⟨(R Z2910 u88 88),(R Z7446 u34 34),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u15 Z302 15),Z3868,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1201,(R Z5241 u84 84),Z1201,Z1201⟩,⟨(R u108 Z2166 108),(R Z6540 u34 34),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3109 108),(R Z7596 u34 34),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4560 u100 100),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R Z1416 u26 26),(R (R Z5504 u48 48) u112 112),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R Z2371 u48 48),(R Z6805 u88 88),(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R u127 Z3248 127),(R Z7758 u34 34),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z695,Z4852,Z695,Z695⟩,⟨Z1631,Z5752,Z1631,Z1631⟩,⟨Z2700,(R (R Z7085 u34 34) u88 88),Z2700,Z2700⟩,Z3456⟩⟩,⟨⟨⟨Z139,Z3716,Z139,Z139⟩,⟨Z988,(R Z5072 u84 84),Z988,Z988⟩,⟨Z2030,Z6334,Z2030,Z2030⟩,⟨Z2965,(R (R Z7502 u34 34) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z365,Z4000,Z365,Z365⟩,⟨(R Z1287 u81 81),(R Z5265 u84 84),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2189,(R Z6566 u34 34),Z2189,Z2189⟩,⟨(R u127 Z3162 127),(R Z7649 u34 34),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4680 u48 48) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1471,(R (R (R Z5613 u48 48) u100 100) u112 112),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6840 u34 34),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3265 63)⟩,⟨⟨Z721,Z4902,Z721,Z721⟩,⟨Z1770,(R (R Z5834 u48 48) u112 112),Z1770,Z1770⟩,⟨(R u38 Z2761 38),(R Z7135 u34 34),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3522⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z3773,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨(R Z1075 u81 81),(R (R Z5144 u48 48) u112 112),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z6398 u88 88),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u90 Z3007 90),(R Z7521 u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z397,Z4140,Z397,Z397⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z5301 u84 84),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),Z6719,(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨Z3201,(R Z7689 u34 34),Z3201,Z3201⟩⟩,⟨⟨Z602,(R Z4751 u84 84),Z602,Z602⟩,⟨(R (R Z1526 u22 22) u26 26),Z5661,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2597 49),Z6898,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3320⟩,⟨⟨(R u79 Z746 79),(R Z4934 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1825,Z5868,Z1825,Z1825⟩,⟨(R u127 Z2834 127),Z7336,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3644,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z787 79),Z5005,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z1928 38),Z6060,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2885,(R (R Z7401 u34 34) u88 88),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z239 65),Z3845,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1177 u88 88),(R Z5211 u84 84),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2131,(R Z6496 u34 34),Z2131,Z2131⟩,⟨Z3086,(R Z7563 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z452 65),Z4428,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1393,(R (R Z5460 u48 48) u112 112),Z1393,Z1393⟩,⟨Z2344,(R Z6783 u34 34),Z2344,Z2344⟩,⟨Z3228,(R Z7741 u34 34),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z659 79),Z4811,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5729,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2666,(R Z6993 u34 34),Z2666,Z2666⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3682,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z5052 u48 48) u112 112),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2007,(R Z6254 u34 34),Z2007,Z2007⟩,⟨(R u49 Z2921 49),(R Z7451 u34 34),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3876,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1208 u22 22),(R Z5246 u84 84),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2171,(R Z6544 u34 34),Z2171,Z2171⟩,⟨Z3115,Z7628,Z3115,Z3115⟩⟩,⟨⟨(R u90 Z501 90),(R Z4580 u100 100),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1430,Z5587,Z1430,Z1430⟩,⟨Z2393,Z6818,Z2393,Z2393⟩,⟨(R u127 Z3252 127),(R Z7766 u34 34),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z706,Z4858,Z706,Z706⟩,⟨(R Z1656 u88 88),(R Z5771 u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2719 49),(R Z7097 u34 34),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3465⟩⟩,⟨⟨⟨Z149,Z3724,Z149,Z149⟩,⟨Z995,(R (R Z5098 u48 48) u112 112),Z995,Z995⟩,⟨Z2036,(R Z6350 u88 88),Z2036,Z2036⟩,⟨Z2982,(R Z7506 u88 88),Z2982,Z2982⟩⟩,⟨⟨Z372,(R (R Z4036 u48 48) u112 112),Z372,Z372⟩,⟨(R u90 (R u82 Z1319 82) 90),(R (R (R (R Z5273 u48 48) u84 84) u100 100) u112 112),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R u108 Z2218 108),Z6622,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3166 127),Z7657,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z562,Z4708,Z562,Z562⟩,⟨Z1493,(R (R Z5634 u48 48) u112 112),Z1493,Z1493⟩,⟨(R u113 Z2530 113),(R Z6845 u34 34),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z728 15),(R Z4911 u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1789,(R (R Z5847 u48 48) u112 112),Z1789,Z1789⟩,⟨Z2781,Z7167,Z2781,Z2781⟩,Z3539⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u84 84) u100 100),Z3797,(R (R (R Z193 u66 66) u84 84) u100 100),(R (R (R Z193 u66 66) u84 84) u100 100)⟩,⟨(R u86 Z1110 86),(R Z5149 u100 100),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2104,(R Z6410 u34 34),Z2104,Z2104⟩,⟨(R u63 Z3024 63),(R (R Z7525 u34 34) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4176 u48 48) u112 112),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1344,(R (R (R Z5309 u48 48) u84 84) u112 112),Z1344,Z1344⟩,⟨Z2295,Z6728,Z2295,Z2295⟩,⟨Z3209,(R Z7694 u34 34),Z3209,Z3209⟩⟩,⟨⟨(R u108 Z609 108),(R Z4758 u100 100),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u90 Z1533 90),(R Z5671 u100 100),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2621 113),(R Z6948 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3325⟩,⟨⟨(R u79 Z750 79),Z4959,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1840 u34 34) u44 44),Z5895,(R (R Z1840 u34 34) u44 44),(R (R Z1840 u34 34) u44 44)⟩,⟨(R u127 Z2846 127),Z7346,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z810 u112 112),Z5011,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u38 Z1938 38),(R Z6064 u34 34),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2896,(R Z7410 u88 88),Z2896,Z2896⟩⟩,⟨⟨(R u38 Z265 38),Z3858,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1187,(R (R (R Z5218 u48 48) u84 84) u112 112),Z1187,Z1187⟩,⟨Z2136,Z6520,Z2136,Z2136⟩,⟨(R Z3095 u44 44),Z7586,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4456 u48 48) u112 112),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1401,(R (R Z5484 u48 48) u112 112),Z1401,Z1401⟩,⟨(R u38 Z2353 38),(R (R Z6796 u34 34) u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3234 63),(R Z7747 u34 34),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z677,Z4835,Z677,Z677⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5739 u48 48) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2670,(R Z6998 u34 34),Z2670,Z2670⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3689,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z969 u81 81),(R Z5058 u84 84),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2016,Z6283,Z2016,Z2016⟩,⟨(R u113 Z2946 113),Z7484,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3881,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1260 u26 26),(R Z5255 u84 84),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2175 108),(R Z6556 u34 34),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3124,Z7640,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4636 u48 48) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1439,(R Z5598 u100 100),Z1439,Z1439⟩,⟨(R (R Z2398 u102 102) u112 112),Z6825,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3256 127),Z7812,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z712,(R (R Z4885 u48 48) u112 112),Z712,Z712⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5783 u48 48) u100 100) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2733 113),Z7124,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3501⟩⟩,⟨⟨⟨Z159,Z3747,Z159,Z159⟩,⟨(R Z1046 u22 22),(R (R Z5123 u48 48) u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u38 Z2046 38),(R (R Z6363 u34 34) u88 88),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R Z2991 u26 26),(R Z7511 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z378,Z4072,Z378,Z378⟩,⟨(R u90 Z1324 90),(R (R (R Z5288 u48 48) u84 84) u112 112),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2229,Z6647,Z2229,Z2229⟩,⟨Z3184,Z7671,Z3184,Z3184⟩⟩,⟨⟨Z579,(R (R Z4720 u48 48) u112 112),Z579,Z579⟩,⟨Z1497,(R (R Z5647 u48 48) u112 112),Z1497,Z1497⟩,⟨(R u113 Z2535 113),Z6865,(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u15 Z734 15),(R Z4924 u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1810,(R (R Z5853 u48 48) u112 112),Z1810,Z1810⟩,⟨(R (R Z2800 u102 102) u114 114),(R Z7309 u88 88),(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩,Z3548⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3813,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R Z5168 u48 48) u112 112),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2109,Z6450,Z2109,Z2109⟩,⟨(R u127 Z3049 127),(R (R Z7530 u34 34) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4204 u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1364,Z5431,Z1364,Z1364⟩,⟨Z2326,Z6741,Z2326,Z2326⟩,⟨Z3214,Z7715,Z3214,Z3214⟩⟩,⟨⟨Z618,(R Z4771 u84 84),Z618,Z618⟩,⟨(R u90 (R u86 Z1537 86) 90),(R (R Z5698 u48 48) u112 112),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u113 Z2632 113),(R Z6961 u34 34),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3351⟩,⟨⟨(R u79 Z754 79),Z4979,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1880 38),(R Z5915 u34 34),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u127 Z2852 127),(R Z7354 u34 34),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3658,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,(R Z5019 u100 100),Z917,Z917⟩,⟨(R u38 (R Z1946 u34 34) 38),Z6100,(R u38 (R Z1946 u34 34) 38),(R u38 (R Z1946 u34 34) 38)⟩,⟨Z2906,Z7436,Z2906,Z2906⟩⟩,⟨⟨(R u86 Z281 86),Z3862,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1191,(R Z5236 u84 84),Z1191,Z1191⟩,⟨Z2155,(R Z6535 u34 34),Z2155,Z2155⟩,⟨(R u108 Z3100 108),(R Z7591 u34 34),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4500 u48 48) u112 112),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1411,Z5492,Z1411,Z1411⟩,⟨(R u38 Z2365 38),(R Z6800 u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3239 63),(R Z7753 u34 34),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z689,(R (R Z4845 u48 48) u112 112),Z689,Z689⟩,⟨Z1627,(R (R Z5748 u48 48) u112 112),Z1627,Z1627⟩,⟨(R (R Z2695 u84 84) u114 114),Z7031,(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3699,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z978,(R (R Z5063 u84 84) u100 100),Z978,Z978⟩,⟨Z2025,Z6306,Z2025,Z2025⟩,⟨(R u113 Z2955 113),(R Z7494 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3886,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1267 90),(R Z5261 u84 84),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2179,(R Z6561 u34 34),Z2179,Z2179⟩,⟨(R u127 Z3151 127),(R Z7644 u34 34),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4657 u48 48) u112 112),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1453,(R (R Z5604 u48 48) u112 112),Z1453,Z1453⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6835,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),Z7830,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z717,(R (R Z4898 u48 48) u112 112),Z717,Z717⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5824 u48 48) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2744 113),(R Z7130 u34 34),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3515⟩⟩,⟨⟨⟨Z163,Z3765,Z163,Z163⟩,⟨(R u86 Z1053 86),Z5135,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R Z6386 u88 88),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u90 Z2998 90),(R Z7516 u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z386,Z4100,Z386,Z386⟩,⟨(R u90 (R u82 Z1329 82) 90),(R Z5295 u84 84),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R u108 Z2272 108),Z6700,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3196,Z7685,Z3196,Z3196⟩⟩,⟨⟨Z593,(R (R Z4747 u48 48) u112 112),Z593,Z593⟩,⟨Z1510,Z5652,Z1510,Z1510⟩,⟨(R u49 Z2543 49),Z6882,(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R Z3316 u112 112)⟩,⟨⟨(R u79 Z742 79),(R Z4929 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1814 u100 100),(R (R Z5863 u48 48) u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2814 63),(R Z7317 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3826,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1130,(R (R Z5183 u48 48) u112 112),Z1130,Z1130⟩,⟨Z2115,Z6464,Z2115,Z2115⟩,⟨(R u127 Z3057 127),(R Z7549 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4232 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1375,Z5443,Z1375,Z1375⟩,⟨Z2330,Z6767,Z2330,Z2330⟩,⟨Z3220,Z7730,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z634 15),(R Z4777 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u86 Z1541 86),Z5706,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2636 113),Z6979,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3357⟩,⟨⟨(R u15 Z759 15),(R (R Z4987 u48 48) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1912,(R Z5974 u88 88),Z1912,Z1912⟩,⟨Z2871,(R Z7359 u34 34),Z2871,Z2871⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z766 15),(R Z4992 u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1923,Z6032,Z1923,Z1923⟩,⟨Z2882,Z7393,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z233 65),Z3831,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1167,Z5192,Z1167,Z1167⟩,⟨Z2125,Z6490,Z2125,Z2125⟩,⟨Z3071,(R Z7556 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z447 65),(R Z4332 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1389,Z5453,Z1389,Z1389⟩,⟨Z2341,Z6777,Z2341,Z2341⟩,⟨Z3225,(R Z7738 u34 34),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z656 79),(R Z4803 u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u86 Z1546 86),(R Z5715 u100 100),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2663,Z6989,Z2663,Z2663⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3670,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z961,(R (R Z5043 u48 48) u112 112),Z961,Z961⟩,⟨Z2002,Z6155,Z2002,Z2002⟩,⟨(R Z2911 u88 88),(R Z7447 u34 34),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u15 Z308 15),Z3873,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1202,(R (R (R Z5243 u48 48) u84 84) u112 112),Z1202,Z1202⟩,⟨Z2168,(R Z6541 u34 34),Z2168,Z2168⟩,⟨(R u108 Z3111 108),Z7620,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u90 Z495 90),(R (R (R Z4573 u48 48) u100 100) u112 112),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1421 90),(R (R Z5505 u48 48) u112 112),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2380,(R Z6808 u34 34),Z2380,Z2380⟩,⟨(R u127 Z3249 127),(R Z7763 u34 34),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z702,(R (R Z4855 u48 48) u112 112),Z702,Z702⟩,⟨(R Z1653 u88 88),(R (R (R Z5764 u48 48) u100 100) u112 112),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2701 49),(R Z7087 u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3458⟩⟩,⟨⟨⟨Z141,Z3719,Z141,Z141⟩,⟨Z989,Z5090,Z989,Z989⟩,⟨(R u38 Z2031 38),Z6336,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2968,(R Z7503 u88 88),Z2968,Z2968⟩⟩,⟨⟨Z366,(R Z4012 u100 100),Z366,Z366⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5266 u84 84),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R Z2212 u44 44),(R Z6567 u34 34),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3163 127),(R Z7650 u34 34),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4692,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1490,(R Z5614 u100 100),Z1490,Z1490⟩,⟨(R u49 Z2514 49),(R Z6841 u34 34),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3266 63)⟩,⟨⟨Z722,(R Z4904 u84 84),Z722,Z722⟩,⟨Z1786,(R (R Z5839 u48 48) u112 112),Z1786,Z1786⟩,⟨(R u38 Z2767 38),(R Z7136 u34 34),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3524⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3774,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z5145,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z6402,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u90 Z3010 90),(R (R Z7522 u34 34) u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4152 u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1337 90),(R (R (R Z5303 u48 48) u84 84) u112 112),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R (R u108 Z2291 108) u112 112),Z6720,(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨Z3202,(R Z7690 u34 34),Z3202,Z3202⟩⟩,⟨⟨(R u108 Z604 108),Z4753,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u86 Z1528 86),Z5662,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2598 49),(R Z6922 u34 34),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3321⟩,⟨⟨(R u79 Z747 79),(R Z4935 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1828,(R (R Z5869 u48 48) u112 112),Z1828,Z1828⟩,⟨(R u127 Z2837 127),Z7340,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3645,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z789 79),(R (R Z5008 u48 48) u112 112),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u38 Z1932 38),(R Z6061 u34 34),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2886,(R Z7404 u88 88),Z2886,Z2886⟩⟩,⟨⟨Z244,Z3847,Z244,Z244⟩,⟨(R Z1179 u88 88),(R (R Z5212 u84 84) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2133,Z6504,Z2133,Z2133⟩,⟨(R Z3092 u44 44),(R Z7566 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z455,(R Z4432 u100 100),Z455,Z455⟩,⟨Z1394,Z5463,Z1394,Z1394⟩,⟨Z2345,(R Z6793 u88 88),Z2345,Z2345⟩,⟨Z3229,(R Z7744 u34 34),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z660 79),Z4812,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5734 u48 48) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2667,(R Z6994 u34 34),Z2667,Z2667⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3683,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z965 u81 81) u84 84),(R (R Z5053 u48 48) u112 112),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2009,(R Z6255 u34 34),Z2009,Z2009⟩,⟨(R u49 Z2932 49),(R Z7452 u34 34),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3878,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1235,(R Z5247 u84 84),Z1235,Z1235⟩,⟨Z2172,(R Z6547 u34 34),Z2172,Z2172⟩,⟨(R u108 Z3116 108),Z7630,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u90 Z504 90),Z4624,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1432 90),(R (R Z5594 u48 48) u112 112),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z6819 u34 34),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u127 Z3253 127),(R Z7767 u34 34),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z708,(R (R (R Z4864 u48 48) u100 100) u112 112),Z708,Z708⟩,⟨(R Z1657 u88 88),(R Z5772 u100 100),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2727 113),Z7100,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3467⟩⟩,⟨⟨⟨Z150,Z3735,Z150,Z150⟩,⟨Z1023,Z5099,Z1023,Z1023⟩,⟨Z2040,(R Z6354 u88 88),Z2040,Z2040⟩,⟨(R Z2987 u26 26),(R Z7508 u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z375,Z4052,Z375,Z375⟩,⟨(R u90 Z1321 90),(R (R Z5274 u84 84) u100 100),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u108 Z2219 108),Z6624,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3175,Z7659,Z3175,Z3175⟩⟩,⟨⟨Z565,(R (R Z4709 u48 48) u112 112),Z565,Z565⟩,⟨Z1494,Z5636,Z1494,Z1494⟩,⟨(R u113 Z2531 113),(R Z6846 u34 34),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z730 15),(R (R Z4917 u48 48) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1791,(R (R Z5848 u48 48) u112 112),Z1791,Z1791⟩,⟨(R u86 Z2783 86),(R Z7297 u34 34),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3542⟩⟩,⟨⟨⟨Z194,Z3799,Z194,Z194⟩,⟨(R u86 Z1112 86),(R (R (R Z5153 u48 48) u100 100) u112 112),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2105,(R Z6411 u34 34),Z2105,Z2105⟩,⟨(R u63 Z3025 63),(R (R Z7527 u34 34) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z404 u88 88),Z4180,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1345,(R Z5310 u84 84),Z1345,Z1345⟩,⟨Z2300,Z6732,Z2300,Z2300⟩,⟨Z3211,(R Z7695 u34 34),Z3211,Z3211⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4764 u48 48) u112 112),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u86 Z1534 86),(R (R Z5683 u48 48) u112 112),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2622 113),(R (R Z6949 u34 34) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3326⟩,⟨⟨(R u79 Z751 79),(R (R Z4962 u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1843 u44 44),Z5903,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u127 Z2847 127),Z7349,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3652,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5016 u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1939 38),Z6080,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2897,(R Z7413 u34 34),Z2897,Z2897⟩⟩,⟨⟨(R Z268 u22 22),Z3859,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1188,(R Z5219 u84 84),Z1188,Z1188⟩,⟨Z2142,Z6528,Z2142,Z2142⟩,⟨(R Z3096 u44 44),(R Z7588 u34 34),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z482 u26 26),Z4460,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1402,Z5485,Z1402,Z1402⟩,⟨(R u38 Z2356 38),(R Z6797 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3235 63),(R Z7750 u34 34),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z681,Z4836,Z681,Z681⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5743 u48 48) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2671,(R Z6999 u34 34),Z2671,Z2671⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3690,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z975,(R Z5060 u84 84),Z975,Z975⟩,⟨Z2019,(R Z6294 u88 88),Z2019,Z2019⟩,⟨(R u113 Z2947 113),(R Z7489 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3882,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1262 90),(R Z5257 u84 84),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2176 108),(R Z6558 u34 34),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3127 63),Z7641,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4640,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1445 u84 84),Z5600,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R (R Z2400 u102 102) u112 112),Z6826,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3257 127),Z7819,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z713,Z4886,Z713,Z713⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5784 u48 48) u100 100) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2738 113),Z7125,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3505⟩⟩,⟨⟨⟨Z160,Z3749,Z160,Z160⟩,⟨(R Z1048 u22 22),Z5125,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2049,(R (R Z6364 u34 34) u88 88),Z2049,Z2049⟩,⟨Z2992,(R (R Z7512 u34 34) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z379,Z4080,Z379,Z379⟩,⟨(R u90 (R u82 Z1325 82) 90),(R Z5289 u84 84),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z2230,Z6668,Z2230,Z2230⟩,⟨Z3190,Z7682,Z3190,Z3190⟩⟩,⟨⟨(R Z587 u44 44),(R Z4734 u84 84),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1500,(R (R Z5648 u48 48) u112 112),Z1500,Z1500⟩,⟨(R u113 Z2537 113),Z6866,(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z735 15),(R Z4925 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1811,(R (R Z5857 u48 48) u112 112),Z1811,Z1811⟩,⟨Z2806,(R (R Z7310 u34 34) u88 88),Z2806,Z2806⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3814,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u86 Z1122 86),Z5169,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2110,(R Z6454 u34 34),Z2110,Z2110⟩,⟨(R u127 Z3050 127),(R Z7532 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4212 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1366,Z5432,Z1366,Z1366⟩,⟨Z2327,Z6744,Z2327,Z2327⟩,⟨Z3215,Z7716,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z621 15),(R Z4772 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1538 90),(R (R Z5702 u48 48) u112 112),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2633 113),Z6971,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3352⟩,⟨⟨(R u79 Z755 79),Z4980,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1887,Z5939,Z1887,Z1887⟩,⟨Z2855,(R Z7355 u34 34),Z2855,Z2855⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3660,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z922,(R Z5020 u100 100),Z922,Z922⟩,⟨Z1977,(R Z6130 u34 34),Z1977,Z1977⟩,⟨(R Z2907 u88 88),Z7440,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u86 Z287 86),Z3863,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1192,(R (R Z5237 u84 84) u100 100),Z1192,Z1192⟩,⟨(R u108 Z2163 108),(R Z6536 u34 34),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u108 Z3105 108),(R Z7593 u34 34),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z486,Z4512,Z486,Z486⟩,⟨Z1412,(R (R Z5499 u48 48) u112 112),Z1412,Z1412⟩,⟨(R u38 Z2366 38),(R Z6802 u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3241 63),(R Z7755 u34 34),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z690,Z4846,Z690,Z690⟩,⟨Z1628,(R (R Z5749 u48 48) u112 112),Z1628,Z1628⟩,⟨(R (R (R Z2696 u84 84) u100 100) u114 114),(R Z7058 u34 34),(R (R (R Z2696 u84 84) u100 100) u114 114),(R (R (R Z2696 u84 84) u100 100) u114 114)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3703,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z979,(R (R (R Z5069 u48 48) u84 84) u112 112),Z979,Z979⟩,⟨Z2027,(R Z6310 u34 34),Z2027,Z2027⟩,⟨(R u113 Z2956 113),(R Z7497 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z349,Z3976,Z349,Z349⟩,⟨(R u90 Z1268 90),(R Z5262 u84 84),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2180,(R Z6562 u34 34),Z2180,Z2180⟩,⟨(R u127 Z3152 127),(R Z7645 u34 34),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4660 u48 48) u112 112),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1454,Z5606,Z1454,Z1454⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6836,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),Z7849,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z718,(R (R Z4899 u48 48) u112 112),Z718,Z718⟩,⟨(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114),(R (R Z5828 u48 48) u112 112),(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114),(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114)⟩,⟨(R u113 Z2745 113),(R Z7131 u34 34),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3517⟩⟩,⟨⟨⟨Z164,Z3767,Z164,Z164⟩,⟨(R u86 Z1057 86),Z5136,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z6388 u88 88),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u90 Z3001 90),(R Z7518 u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z390,(R (R Z4108 u48 48) u112 112),Z390,Z390⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z5296 u84 84),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R u108 Z2278 108),Z6712,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3197,Z7686,Z3197,Z3197⟩⟩,⟨⟨(R u108 Z595 108),Z4748,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1516,(R Z5653 u100 100),Z1516,Z1516⟩,⟨(R u49 Z2546 49),(R Z6887 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3317⟩,⟨⟨(R u79 Z743 79),(R Z4930 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1815 u100 100),(R (R Z5864 u48 48) u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2815 63),(R Z7322 u34 34),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3827,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1132,(R (R Z5187 u48 48) u112 112),Z1132,Z1132⟩,⟨Z2116,Z6478,Z2116,Z2116⟩,⟨(R u127 Z3061 127),(R Z7550 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4240 u48 48) u84 84) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1376,(R Z5444 u100 100),Z1376,Z1376⟩,⟨Z2331,Z6768,Z2331,Z2331⟩,⟨Z3221,(R Z7733 u34 34),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4780 u48 48) u84 84) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1542,Z5707,Z1542,Z1542⟩,⟨Z2645,Z6981,Z2645,Z2645⟩,Z3359⟩,⟨⟨(R u15 Z760 15),Z4988,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1918 u102 102),(R Z5975 u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2872,(R Z7360 u34 34),Z2872,Z2872⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z785 79),Z5001,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u38 Z1926 38),(R Z6048 u88 88),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2883,Z7396,Z2883,Z2883⟩⟩,⟨⟨(R u65 Z237 65),Z3832,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1168,(R Z5209 u84 84),Z1168,Z1168⟩,⟨Z2128,(R Z6494 u34 34),Z2128,Z2128⟩,⟨Z3073,(R Z7561 u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4356 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1390,(R Z5454 u100 100),Z1390,Z1390⟩,⟨Z2342,Z6778,Z2342,Z2342⟩,⟨Z3226,(R Z7739 u34 34),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z657 79),Z4806,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5716 u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2664,Z6990,Z2664,Z2664⟩,Z3392⟩⟩,⟨⟨⟨Z88,Z3679,Z88,Z88⟩,⟨Z962,(R (R Z5047 u48 48) u112 112),Z962,Z962⟩,⟨Z2004,Z6156,Z2004,Z2004⟩,⟨Z2912,(R Z7449 u34 34),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z309 15),Z3874,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1203 u22 22),(R Z5244 u84 84),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2169,(R Z6542 u34 34),Z2169,Z2169⟩,⟨(R u108 Z3113 108),Z7621,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u90 Z497 90),(R (R (R Z4575 u48 48) u100 100) u112 112),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1423 90),Z5506,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2381,Z6815,Z2381,Z2381⟩,⟨(R u127 Z3250 127),(R Z7764 u34 34),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z704,Z4856,Z704,Z704⟩,⟨(R Z1654 u88 88),(R Z5769 u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2706 49),(R Z7091 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3460⟩⟩,⟨⟨⟨Z147,Z3721,Z147,Z147⟩,⟨Z990,Z5091,Z990,Z990⟩,⟨(R u38 Z2033 38),Z6346,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2971,(R Z7504 u88 88),Z2971,Z2971⟩⟩,⟨⟨Z369,Z4020,Z369,Z369⟩,⟨(R u90 Z1317 90),(R Z5267 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2214 u44 44),(R Z6568 u34 34),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3164 127),(R Z7651 u34 34),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4693 u48 48) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1491,(R Z5615 u100 100),Z1491,Z1491⟩,⟨(R u49 Z2515 49),(R Z6842 u34 34),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 Z3268 63)⟩,⟨⟨Z723,Z4909,Z723,Z723⟩,⟨Z1787,(R (R Z5843 u48 48) u112 112),Z1787,Z1787⟩,⟨(R u38 Z2770 38),Z7146,(R u38 Z2770 38),(R u38 Z2770 38)⟩,Z3525⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),Z3793,(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z5146,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2083,Z6404,Z2083,Z2083⟩,⟨(R Z3012 u114 114),(R (R Z7523 u34 34) u88 88),(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨Z401,Z4160,Z401,Z401⟩,⟨Z1341,(R (R (R Z5307 u48 48) u84 84) u112 112),Z1341,Z1341⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),(R Z6721 u34 34),(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨Z3203,(R Z7691 u34 34),Z3203,Z3203⟩⟩,⟨⟨(R u108 Z606 108),Z4756,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R (R Z5668 u48 48) u100 100) u112 112),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2608 49),(R Z6936 u34 34),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3323⟩,⟨⟨(R u79 Z748 79),(R Z4936 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1837,(R (R Z5870 u48 48) u112 112),Z1837,Z1837⟩,⟨(R u127 Z2840 127),(R Z7343 u34 34),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3647,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u79 Z790 79),Z5009,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u38 Z1933 38),(R Z6062 u34 34),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2888,(R Z7407 u88 88),Z2888,Z2888⟩⟩,⟨⟨Z247,Z3848,Z247,Z247⟩,⟨(R Z1180 u88 88),(R Z5215 u84 84),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2134,Z6518,Z2134,Z2134⟩,⟨Z3093,(R Z7568 u34 34),Z3093,Z3093⟩⟩,⟨⟨Z459,Z4440,Z459,Z459⟩,⟨Z1399,(R Z5466 u100 100),Z1399,Z1399⟩,⟨Z2347,(R Z6794 u88 88),Z2347,Z2347⟩,⟨(R u63 Z3232 63),(R Z7745 u34 34),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z669,Z4827,Z669,Z669⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5735,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2668,(R Z6995 u34 34),Z2668,Z2668⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3686,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z966 u81 81) u84 84),Z5054,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2010,(R Z6256 u34 34),Z2010,Z2010⟩,⟨(R u113 Z2940 113),Z7471,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3879,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1257 u26 26),(R (R Z5248 u84 84) u100 100),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u108 Z2173 108),(R Z6548 u34 34),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u108 Z3117 108),(R Z7633 u34 34),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z507 u66 66),Z4628,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u90 Z1433 90),Z5596,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R Z2396 u102 102) u112 112),Z6820,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u127 Z3254 127),(R Z7768 u34 34),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z710,(R Z4867 u100 100),Z710,Z710⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5775 u48 48) u100 100) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2731 113),(R Z7108 u34 34),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3498⟩⟩,⟨⟨⟨Z153,Z3739,Z153,Z153⟩,⟨(R Z1044 u22 22),Z5101,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u38 Z2042 38),(R Z6358 u88 88),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R Z2989 u26 26),(R Z7509 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z376,(R Z4056 u84 84),Z376,Z376⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z5275 u84 84) u100 100),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u108 Z2223 108),Z6628,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3177,Z7669,Z3177,Z3177⟩⟩,⟨⟨Z567,(R (R Z4712 u48 48) u112 112),Z567,Z567⟩,⟨Z1495,(R (R Z5639 u48 48) u112 112),Z1495,Z1495⟩,⟨(R u113 Z2532 113),(R Z6847 u34 34),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z731 15),Z4920,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1808,(R (R Z5849 u48 48) u112 112),Z1808,Z1808⟩,⟨(R u86 Z2788 86),Z7306,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3810,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z5154 u100 100),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2107,(R Z6412 u34 34),Z2107,Z2107⟩,⟨(R u63 Z3037 63),(R (R Z7528 u34 34) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z405 u88 88),Z4188,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1356,(R Z5311 u84 84),Z1356,Z1356⟩,⟨Z2318,Z6737,Z2318,Z2318⟩,⟨Z3212,(R Z7696 u34 34),Z3212,Z3212⟩⟩,⟨⟨(R u108 Z611 108),Z4765,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u86 Z1535 86),(R (R Z5689 u48 48) u112 112),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2623 113),(R Z6955 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3327⟩,⟨⟨(R u79 Z752 79),Z4963,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1844 u34 34) u44 44),Z5907,(R (R Z1844 u34 34) u44 44),(R (R Z1844 u34 34) u44 44)⟩,⟨(R u127 Z2849 127),Z7350,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3654,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5017 u48 48) u100 100) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1940 38),Z6088,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2899,(R Z7424 u34 34),Z2899,Z2899⟩⟩,⟨⟨Z275,Z3860,Z275,Z275⟩,⟨Z1189,(R Z5220 u84 84),Z1189,Z1189⟩,⟨Z2143,Z6532,Z2143,Z2143⟩,⟨(R Z3097 u44 44),(R Z7589 u34 34),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z483 u26 26),Z4464,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1403,(R (R Z5490 u48 48) u112 112),Z1403,Z1403⟩,⟨(R u38 Z2357 38),(R Z6798 u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3237 63),(R Z7751 u34 34),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z683,Z4838,Z683,Z683⟩,⟨Z1606,Z5746,Z1606,Z1606⟩,⟨Z2678,(R Z7000 u34 34),Z2678,Z2678⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3691,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z976,(R Z5061 u84 84),Z976,Z976⟩,⟨Z2022,Z6298,Z2022,Z2022⟩,⟨(R u113 Z2952 113),(R Z7490 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3884,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1264 90),(R (R Z5258 u84 84) u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2177 108),(R Z6559 u34 34),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 Z3128 63),Z7642,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4644,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1447,Z5601,Z1447,Z1447⟩,⟨Z2401,(R Z6829 u34 34),Z2401,Z2401⟩,⟨(R u127 Z3258 127),Z7827,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z715,(R (R Z4890 u48 48) u112 112),Z715,Z715⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5785 u48 48) u100 100) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2739 113),(R Z7128 u34 34),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3506⟩⟩,⟨⟨⟨Z161,Z3756,Z161,Z161⟩,⟨(R u86 Z1051 86),(R Z5128 u100 100),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2055 u48 48),(R Z6372 u88 88),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u90 Z2995 90),(R Z7513 u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z380,(R Z4084 u100 100),Z380,Z380⟩,⟨(R u90 Z1327 90),(R Z5290 u84 84),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2241,Z6695,Z2241,Z2241⟩,⟨Z3194,Z7683,Z3194,Z3194⟩⟩,⟨⟨(R Z588 u44 44),Z4736,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1503,(R (R Z5649 u48 48) u112 112),Z1503,Z1503⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6878,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u15 Z737 15),(R Z4926 u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1812 u100 100),(R (R Z5858 u48 48) u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2808 63),(R Z7311 u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3817,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R Z5174 u48 48) u112 112),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2112,(R Z6455 u34 34),Z2112,Z2112⟩,⟨(R u127 Z3051 127),(R Z7542 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4216 u84 84) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1369,Z5436,Z1369,Z1369⟩,⟨Z2328,Z6745,Z2328,Z2328⟩,⟨Z3217,Z7727,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z622 15),(R Z4773 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 Z1539 90),(R (R Z5703 u48 48) u112 112),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2634 113),(R Z6972 u34 34),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3353⟩,⟨⟨(R u79 Z757 79),(R Z4981 u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1897,Z5967,Z1897,Z1897⟩,⟨Z2859,(R Z7356 u34 34),Z2859,Z2859⟩,Z3604⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3661,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z940,(R (R Z5032 u48 48) u112 112),Z940,Z940⟩,⟨Z1978,(R Z6131 u34 34),Z1978,Z1978⟩,⟨(R Z2908 u88 88),(R Z7444 u34 34),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),Z3864,(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨Z1199,(R Z5239 u84 84),Z1199,Z1199⟩,⟨(R u108 Z2164 108),(R Z6538 u34 34),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3106,(R Z7594 u34 34),Z3106,Z3106⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4540 u48 48) u112 112),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1413,Z5502,Z1413,Z1413⟩,⟨Z2367,(R Z6803 u88 88),Z2367,Z2367⟩,⟨(R u63 Z3242 63),(R Z7756 u34 34),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z691,Z4848,Z691,Z691⟩,⟨Z1629,Z5750,Z1629,Z1629⟩,⟨(R (R (R Z2697 u84 84) u100 100) u114 114),(R Z7072 u34 34),(R (R (R Z2697 u84 84) u100 100) u114 114),(R (R (R Z2697 u84 84) u100 100) u114 114)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3704,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z980,(R Z5070 u84 84),Z980,Z980⟩,⟨Z2028,(R Z6311 u34 34),Z2028,Z2028⟩,⟨(R u113 Z2958 113),(R Z7500 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z353,(R Z3984 u84 84),Z353,Z353⟩,⟨(R u90 Z1271 90),(R Z5263 u84 84),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2181,(R Z6563 u34 34),Z2181,Z2181⟩,⟨(R u127 Z3153 127),(R Z7646 u34 34),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4672,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1464,Z5607,Z1464,Z1464⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6838,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3263 127),Z7850,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z719,(R (R Z4900 u48 48) u112 112),Z719,Z719⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R Z5832 u48 48) u112 112),(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩,⟨Z2750,(R Z7133 u34 34),Z2750,Z2750⟩,Z3519⟩⟩,⟨⟨⟨Z165,Z3769,Z165,Z165⟩,⟨(R u86 Z1058 86),(R Z5138 u100 100),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6390 u88 88),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z3003,(R Z7519 u88 88),Z3003,Z3003⟩⟩,⟨⟨Z392,Z4112,Z392,Z392⟩,⟨(R u90 (R u82 Z1332 82) 90),(R (R (R Z5299 u48 48) u84 84) u112 112),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u108 Z2284 108),Z6713,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3199,Z7687,Z3199,Z3199⟩⟩,⟨⟨(R u108 Z600 108),Z4749,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5659 u48 48) u112 112),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2594,(R Z6891 u34 34),Z2594,Z2594⟩,Z3318⟩,⟨⟨(R u79 Z744 79),(R Z4931 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1817,(R (R Z5865 u48 48) u112 112),Z1817,Z1817⟩,⟨(R u63 Z2821 63),Z7332,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3828,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1133,(R (R Z5188 u48 48) u112 112),Z1133,Z1133⟩,⟨Z2119,Z6479,Z2119,Z2119⟩,⟨(R u127 Z3062 127),(R Z7551 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4244 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1381,Z5447,Z1381,Z1381⟩,⟨Z2338,(R Z6769 u34 34),Z2338,Z2338⟩,⟨Z3222,(R Z7734 u34 34),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z646 79),(R Z4781 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5710 u100 100),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2647,(R Z6982 u34 34),Z2647,Z2647⟩,Z3372⟩,⟨⟨(R u15 Z761 15),Z4989,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1919 u102 102),(R Z5990 u34 34),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2875,(R Z7361 u34 34),Z2875,Z2875⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3642,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z786 79),(R Z5002 u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1927 38),Z6056,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2884,(R Z7399 u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z238 65),Z3842,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1176 u88 88),(R Z5210 u84 84),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2130,(R Z6495 u34 34),Z2130,Z2130⟩,⟨Z3075,(R Z7562 u88 88),Z3075,Z3075⟩⟩,⟨⟨(R u65 Z450 65),Z4360,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1392,Z5457,Z1392,Z1392⟩,⟨Z2343,(R Z6779 u88 88),Z2343,Z2343⟩,⟨Z3227,(R Z7740 u34 34),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4809 u48 48) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5728 u48 48) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2665,(R Z6992 u34 34),Z2665,Z2665⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3680,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z963,(R (R Z5051 u48 48) u112 112),Z963,Z963⟩,⟨Z2006,Z6164,Z2006,Z2006⟩,⟨(R u49 Z2920 49),(R Z7450 u34 34),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3875,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1205 u22 22),(R Z5245 u84 84),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2170,(R Z6543 u34 34),Z2170,Z2170⟩,⟨(R u108 Z3114 108),Z7627,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z498,(R (R (R Z4576 u48 48) u100 100) u112 112),Z498,Z498⟩,⟨(R u90 Z1424 90),Z5507,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2384,Z6816,Z2384,Z2384⟩,⟨(R u127 Z3251 127),(R Z7765 u34 34),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z705,Z4857,Z705,Z705⟩,⟨Z1655,(R (R (R Z5770 u48 48) u100 100) u112 112),Z1655,Z1655⟩,⟨(R u49 Z2707 49),(R Z7093 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3463⟩⟩,⟨⟨⟨Z148,Z3722,Z148,Z148⟩,⟨(R Z993 u18 18),Z5095,(R Z993 u18 18),(R Z993 u18 18)⟩,⟨(R u38 Z2034 38),Z6347,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2977,(R Z7505 u88 88),Z2977,Z2977⟩⟩,⟨⟨Z370,Z4028,Z370,Z370⟩,⟨(R u90 Z1318 90),(R (R Z5270 u84 84) u100 100),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u108 Z2217 108),Z6616,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3165 127),Z7653,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4696 u48 48) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1492,(R (R Z5628 u48 48) u112 112),Z1492,Z1492⟩,⟨(R u49 Z2524 49),(R Z6844 u34 34),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z727 15),Z4910,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1788,Z5845,Z1788,Z1788⟩,⟨(R Z2775 u22 22),Z7154,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3536⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),Z3794,(R (R (R Z191 u66 66) u84 84) u100 100),(R (R (R Z191 u66 66) u84 84) u100 100)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z5147,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2084,Z6406,Z2084,Z2084⟩,⟨Z3018,(R (R Z7524 u34 34) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R Z402 u88 88),Z4172,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1343,(R (R (R Z5308 u48 48) u84 84) u112 112),Z1343,Z1343⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),Z6727,(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,⟨Z3208,(R Z7693 u34 34),Z3208,Z3208⟩⟩,⟨⟨(R u108 Z607 108),Z4757,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u90 Z1532 90),(R Z5669 u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2610 49),(R Z6947 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3324⟩,⟨⟨(R u79 Z749 79),Z4955,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1839 u34 34) u44 44),(R (R Z5871 u48 48) u112 112),(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,⟨(R u127 Z2841 127),Z7344,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3587⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z792 79),Z5010,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 Z1934 38),(R Z6063 u34 34),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2891,(R Z7409 u88 88),Z2891,Z2891⟩⟩,⟨⟨(R u38 Z262 38),Z3854,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1181,(R Z5216 u84 84),Z1181,Z1181⟩,⟨Z2135,Z6519,Z2135,Z2135⟩,⟨(R Z3094 u44 44),(R Z7578 u34 34),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z472,Z4452,Z472,Z472⟩,⟨Z1400,(R (R (R Z5469 u48 48) u100 100) u112 112),Z1400,Z1400⟩,⟨Z2348,(R Z6795 u88 88),Z2348,Z2348⟩,⟨(R u63 Z3233 63),(R Z7746 u34 34),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z671,(R (R Z4834 u48 48) u112 112),Z671,Z671⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5736,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2669,(R Z6997 u34 34),Z2669,Z2669⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3688,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z967 u81 81) u84 84),Z5055,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2015,Z6279,Z2015,Z2015⟩,⟨(R u113 Z2943 113),Z7472,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3880,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1259 u26 26),(R (R (R Z5254 u48 48) u84 84) u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2174 108),(R Z6555 u34 34),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3119,Z7639,Z3119,Z3119⟩⟩,⟨⟨Z512,Z4632,Z512,Z512⟩,⟨(R u90 Z1436 90),Z5597,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R Z2397 u112 112),Z6822,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3255 127),Z7769,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z711,(R (R Z4879 u48 48) u112 112),Z711,Z711⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5779 u48 48) u100 100) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2732 113),(R Z7118 u34 34),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3500⟩⟩,⟨⟨⟨Z158,Z3742,Z158,Z158⟩,⟨(R Z1045 u22 22),Z5116,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u38 Z2043 38),(R (R Z6362 u34 34) u88 88),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R Z2990 u26 26),(R Z7510 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z377,Z4064,Z377,Z377⟩,⟨(R u90 (R u82 Z1323 82) 90),(R (R Z5276 u84 84) u100 100),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u108 Z2224 108),Z6639,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3182,Z7670,Z3182,Z3182⟩⟩,⟨⟨Z576,(R (R Z4716 u48 48) u112 112),Z576,Z576⟩,⟨Z1496,(R (R Z5643 u48 48) u112 112),Z1496,Z1496⟩,⟨(R u113 Z2534 113),Z6853,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z732 15),(R Z4922 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1809,Z5850,Z1809,Z1809⟩,⟨(R u86 Z2794 86),(R Z7308 u88 88),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3811,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R Z5156 u100 100),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2108,Z6439,Z2108,Z2108⟩,⟨(R u127 Z3045 127),(R (R Z7529 u34 34) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z406,(R Z4196 u84 84),Z406,Z406⟩,⟨Z1362,(R Z5312 u84 84),Z1362,Z1362⟩,⟨Z2319,(R Z6738 u34 34),Z2319,Z2319⟩,⟨Z3213,Z7701,Z3213,Z3213⟩⟩,⟨⟨Z612,Z4767,Z612,Z612⟩,⟨Z1536,(R (R Z5694 u48 48) u112 112),Z1536,Z1536⟩,⟨(R u113 Z2624 113),(R Z6957 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3328⟩,⟨⟨(R u79 Z753 79),Z4965,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1873 38),Z5911,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2850 127),(R Z7353 u34 34),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3656,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5018 u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1944 38),Z6096,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2902,(R Z7434 u34 34),Z2902,Z2902⟩⟩,⟨⟨(R u86 Z276 86),Z3861,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1190,(R Z5221 u84 84),Z1190,Z1190⟩,⟨Z2146,(R Z6534 u34 34),Z2146,Z2146⟩,⟨Z3099,(R Z7590 u34 34),Z3099,Z3099⟩⟩,⟨⟨(R Z484 u26 26),Z4468,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1404,Z5491,Z1404,Z1404⟩,⟨Z2358,(R Z6799 u88 88),Z2358,Z2358⟩,⟨(R u63 Z3238 63),(R Z7752 u34 34),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z688,(R Z4839 u100 100),Z688,Z688⟩,⟨Z1617,(R (R Z5747 u48 48) u112 112),Z1617,Z1617⟩,⟨(R (R Z2694 u100 100) u114 114),Z7020,(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3697,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z977,(R Z5062 u84 84),Z977,Z977⟩,⟨Z2024,Z6302,Z2024,Z2024⟩,⟨(R u113 Z2953 113),(R (R Z7491 u34 34) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3885,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1265 90),(R Z5260 u84 84),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u108 Z2178 108),(R Z6560 u34 34),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3140 63),(R Z7643 u34 34),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4652,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1452,Z5602,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6832,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),Z7829,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z716,(R (R Z4894 u48 48) u112 112),Z716,Z716⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5819 u48 48) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2743 113),(R Z7129 u34 34),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3510⟩⟩,⟨⟨⟨Z162,Z3763,Z162,Z162⟩,⟨(R u86 Z1052 86),(R (R Z5134 u48 48) u112 112),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2066,(R Z6375 u88 88),Z2066,Z2066⟩,⟨Z2997,(R Z7515 u88 88),Z2997,Z2997⟩⟩,⟨⟨Z383,Z4092,Z383,Z383⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R (R Z5294 u48 48) u84 84) u112 112),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u108 Z2271 108),Z6696,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3195,Z7684,Z3195,Z3195⟩⟩,⟨⟨(R Z590 u44 44),Z4740,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1504,Z5650,Z1504,Z1504⟩,⟨(R u49 Z2542 49),Z6879,(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u15 Z741 15),(R (R Z4927 u84 84) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1813 u100 100),(R (R Z5859 u48 48) u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2811 63),(R Z7313 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3823,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1129,(R (R Z5179 u48 48) u112 112),Z1129,Z1129⟩,⟨Z2113,(R Z6456 u34 34),Z2113,Z2113⟩,⟨(R u127 Z3056 127),(R Z7545 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4224 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1370,(R (R Z5439 u48 48) u112 112),Z1370,Z1370⟩,⟨Z2329,(R Z6765 u88 88),Z2329,Z2329⟩,⟨Z3219,Z7728,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4774 u84 84) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u86 Z1540 86),(R (R Z5704 u48 48) u112 112),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2635 113),Z6975,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3355⟩,⟨⟨Z758,Z4984,Z758,Z758⟩,⟨Z1911,Z5971,Z1911,Z1911⟩,⟨Z2870,(R Z7358 u34 34),Z2870,Z2870⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3665,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z941,(R (R Z5038 u48 48) u112 112),Z941,Z941⟩,⟨Z1984,(R Z6132 u34 34),Z1984,Z1984⟩,⟨(R Z2909 u88 88),(R Z7445 u34 34),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z300,Z3866,Z300,Z300⟩,⟨Z1200,(R Z5240 u84 84),Z1200,Z1200⟩,⟨(R u108 Z2165 108),(R Z6539 u34 34),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u108 Z3107 108),(R Z7595 u34 34),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z489,Z4544,Z489,Z489⟩,⟨Z1414,(R (R Z5503 u48 48) u112 112),Z1414,Z1414⟩,⟨(R u38 Z2368 38),(R Z6804 u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3247 63),(R Z7757 u34 34),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z694,(R Z4849 u100 100),Z694,Z694⟩,⟨Z1630,Z5751,Z1630,Z1630⟩,⟨(R (R (R Z2699 u84 84) u100 100) u114 114),(R Z7084 u88 88),(R (R (R Z2699 u84 84) u100 100) u114 114),(R (R (R Z2699 u84 84) u100 100) u114 114)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3706,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z987,(R Z5071 u84 84),Z987,Z987⟩,⟨Z2029,(R Z6312 u34 34),Z2029,Z2029⟩,⟨Z2961,(R Z7501 u88 88),Z2961,Z2961⟩⟩,⟨⟨Z359,Z3992,Z359,Z359⟩,⟨Z1277,(R (R (R Z5264 u48 48) u84 84) u112 112),Z1277,Z1277⟩,⟨Z2187,(R Z6564 u34 34),Z2187,Z2187⟩,⟨(R u127 Z3154 127),(R Z7648 u34 34),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4676,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1470,(R Z5610 u100 100),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6839 u34 34),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3264,Z7851,Z3264,Z3264⟩⟩,⟨⟨Z720,Z4901,Z720,Z720⟩,⟨Z1765,(R (R Z5833 u48 48) u112 112),Z1765,Z1765⟩,⟨Z2753,(R Z7134 u34 34),Z2753,Z2753⟩,Z3521⟩⟩,⟨⟨⟨Z172,Z3771,Z172,Z172⟩,⟨Z1065,Z5143,Z1065,Z1065⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z6396 u88 88),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u90 Z3004 90),(R Z7520 u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z394,(R Z4124 u84 84),Z394,Z394⟩,⟨(R u90 Z1333 90),(R Z5300 u84 84),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),Z6715,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨Z3200,(R Z7688 u34 34),Z3200,Z3200⟩⟩,⟨⟨(R u108 Z601 108),Z4750,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5660,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2596 49),Z6894,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3319⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4933 u48 48) u84 84) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1824,Z5867,Z1824,Z1824⟩,⟨(R u63 Z2826 63),(R Z7333 u34 34),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3829,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1136,(R (R Z5189 u48 48) u112 112),Z1136,Z1136⟩,⟨Z2121,Z6482,Z2121,Z2121⟩,⟨(R u127 Z3063 127),(R Z7554 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4320,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1382,(R (R Z5450 u48 48) u112 112),Z1382,Z1382⟩,⟨Z2339,Z6775,Z2339,Z2339⟩,⟨Z3223,(R Z7735 u34 34),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z647 79),(R Z4782 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R (R (R Z5713 u48 48) u100 100) u112 112),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2652,Z6985,Z2652,Z2652⟩,Z3373⟩,⟨⟨(R u15 Z763 15),Z4990,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1920 u102 102),(R Z5991 u34 34),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2878,Z7367,Z2878,Z2878⟩,Z3617⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36258 ok36258)
