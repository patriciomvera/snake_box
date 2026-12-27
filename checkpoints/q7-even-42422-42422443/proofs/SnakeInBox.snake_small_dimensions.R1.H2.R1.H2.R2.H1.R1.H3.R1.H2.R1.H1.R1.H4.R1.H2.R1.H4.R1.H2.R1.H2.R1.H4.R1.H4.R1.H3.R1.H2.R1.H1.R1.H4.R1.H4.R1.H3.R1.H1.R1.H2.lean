import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s24869 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 548908) (lf 57349) (lf 57349)) (node (lf 127005875364007) (lf 131954281152576) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728661) (lf 122607895183416) (lf 1728661) (lf 1728661)) (node (lf 16980549869) (lf 882806687403638840) (lf 16980549869) (lf 16980549869))) (node (node (lf 79174032212100) (lf 927848738507571264) (lf 79174032212100) (lf 79174032212100)) (node (lf 133603213598867) (lf 8855364992568851546158) (lf 133603213598867) (lf 133603213598867)) (node (lf 1876131) (lf 1098953083654111240) (lf 1876131) (lf 1876131)) (lf 3375389)) (node (node (lf 3422724115) (lf 8855256889685120040976) (lf 3422724115) (lf 3422724115)) (node (lf 1581213) (lf 1004411577682149384) (lf 1581213) (lf 1581213)) (node (lf 16846250187) (lf 882786895388868628) (lf 16846250187) (lf 16846250187)) (lf 3490127)) (node (node (lf 10805813389) (lf 131951865233436) (lf 10805813389) (lf 10805813389)) (node (lf 1053955576127045770) (lf 1004413778584485924) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577880243) (lf 828753596270444582) (lf 16577880243) (lf 16577880243)) (lf 13086515224))) (node (node (node (lf 1204363) (lf 16107462768) (lf 1204363) (lf 1204363)) (node (lf 8633913991695749628042) (lf 16107110512) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51133398278219) (lf 1004413780866187334) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056439) (lf 1044942872669454404) (lf 2056439) (lf 2056439))) (node (node (lf 1946296333) (lf 1135020368882270286) (lf 1946296333) (lf 1946296333)) (node (lf 1351829) (lf 9298023804341949300790) (lf 1351829) (lf 1351829)) (node (lf 7852630117) (lf 8117306059743079727116) (lf 7852630117) (lf 7852630117)) (lf 3227943)) (node (node (lf 1220755) (lf 1134986279257047056) (lf 1220755) (lf 1220755)) (node (lf 11806492703664705568800) (lf 860285394758287372) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 138554371817700) (lf 8560054952304818077732) (lf 138554371817700) (lf 138554371817700)) (lf 3318163)) (node (node (lf 1319055) (lf 783712105122873372) (lf 1319055) (lf 1319055)) (node (lf 7315628113) (lf 860288695038050342) (lf 7315628113) (lf 7315628113)) (node (lf 16980549861) (lf 8707691958588081111082) (lf 16980549861) (lf 16980549861)) (lf 927820693310300176))) (node (node (node (lf 10000343173) (lf 113260637044780) (lf 10000343173) (lf 10000343173)) (node (lf 26941189316623) (lf 1080966172666970156) (lf 26941189316623) (lf 26941189316623)) (node (lf 8389369947) (lf 127558314950736) (lf 8389369947) (lf 8389369947)) (node (lf 8658034753) (lf 1099008059235991632) (lf 8658034753) (lf 8658034753))) (node (node (lf 5301739535) (lf 864770297587499024) (lf 5301739535) (lf 5301739535)) (node (lf 135801968418983) (lf 981890278326222912) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003074085041038983332) (lf 909804095509233676) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3309875)) (node (node (lf 10330428900450345598984) (lf 16912449560) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1459221259480481796) (lf 1099000914021089292) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943791) (lf 8707664933691781955620) (lf 16040943791) (lf 16040943791)) (lf 3309929)) (node (node (lf 2214797329) (lf 13825065004) (lf 2214797329) (lf 2214797329)) (node (lf 43435743043599) (lf 105014769352746) (lf 43435743043599) (lf 43435743043599)) (node (lf 13872528070710259515496) (lf 1044936275599491120) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 107214061027352))) (node (node (node (lf 10134560903) (lf 95668451147822) (lf 10134560903) (lf 10134560903)) (node (lf 62126769446959) (lf 6863008546213539004462) (lf 62126769446959) (lf 62126769446959)) (node (lf 778319) (lf 6789032397843495747592) (lf 778319) (lf 778319)) (lf 3178761)) (node (node (lf 26939175837705) (lf 9664462864) (lf 26939175837705) (lf 26939175837705)) (node (lf 67623924949035) (lf 1135026961187078234) (lf 67623924949035) (lf 67623924949035)) (node (lf 66528037642341) (lf 8707745985290935238668) (lf 66528037642341) (lf 66528037642341)) (lf 3522881)) (node (node (lf 12550627467) (lf 1080969471201902616) (lf 12550627467) (lf 12550627467)) (node (lf 15637995657) (lf 990896931314827284) (lf 15637995657) (lf 15637995657)) (node (lf 141303419347177) (lf 990882084149657636) (lf 141303419347177) (lf 141303419347177)) (lf 3449251)) (node (node (lf 1368227) (lf 105565330604086) (lf 1368227) (lf 1368227)) (node (lf 62127843434513) (lf 120959097602096) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980598971) (lf 1062960569982206000) (lf 16980598971) (lf 16980598971)) (lf 89620667007004)))) (node (node (node (node (lf 286727) (lf 12483584058) (lf 286727) (lf 286727)) (node (lf 1035927981061849222) (lf 131955220676686) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 2007261) (lf 1004411581708681284) (lf 2007261) (lf 2007261)) (node (lf 1056891) (lf 909828285167910968) (lf 1056891) (lf 1056891))) (node (node (lf 5033385995) (lf 105564055797824) (lf 5033385995) (lf 5033385995)) (node (lf 16443187379) (lf 95663954772014) (lf 16443187379) (lf 16443187379)) (node (lf 1892515) (lf 882780299124572168) (lf 1892515) (lf 1892515)) (lf 3359007)) (node (node (lf 10403094675) (lf 837748703581650960) (lf 10403094675) (lf 10403094675)) (node (lf 138551351525532) (lf 1004418174752014344) (lf 138551351525532) (lf 138551351525532)) (node (lf 1941613) (lf 1062930883168043028) (lf 1941613) (lf 1941613)) (lf 3342675)) (node (node (lf 14832345229) (lf 837755296490553372) (lf 14832345229) (lf 14832345229)) (node (lf 6241787979) (lf 1004418176631062564) (lf 6241787979) (lf 6241787979)) (node (lf 9224480056519836713138) (lf 1044926379995037734) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 13086933027))) (node (node (node (lf 1089541) (lf 1597560) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 864786790262095916) (lf 24741897609229) (lf 24741897609229)) (node (lf 104576584825608357357961242) (lf 1062972120894373958) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023647) (lf 8707908145663846449220) (lf 2023647) (lf 2023647))) (node (node (lf 86321394720907) (lf 119859854442586) (lf 86321394720907) (lf 86321394720907)) (node (lf 1098979476094877844) (lf 8855301948771138011194) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 7852564517) (lf 747674507178983436) (lf 7852564517) (lf 7852564517)) (lf 3391789)) (node (node (lf 1677910035) (lf 85768349646872) (lf 1677910035) (lf 1677910035)) (node (lf 17248559289) (lf 1004410478438940684) (lf 17248559289) (lf 17248559289)) (node (lf 7584211047) (lf 828752495148138532) (lf 7584211047) (lf 7584211047)) (lf 3473761)) (node (node (lf 1269903) (lf 8855301932278463594524) (lf 1269903) (lf 1269903)) (node (lf 6241689613) (lf 1004411579695415334) (lf 6241689613) (lf 6241689613)) (node (lf 8121147507) (lf 1044928579018293290) (lf 8121147507) (lf 8121147507)) (lf 89619862126608))) (node (node (node (lf 13221601413) (lf 10939531308) (lf 13221601413) (lf 13221601413)) (node (lf 131403384971431) (lf 105559559241772) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510321693) (lf 1004423677276291154) (lf 6510321693) (lf 6510321693)) (lf 17249050865)) (node (node (lf 5301723143) (lf 79172890460176) (lf 5301723143) (lf 5301723143)) (node (lf 9076653869361651925142) (lf 105561170116672) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7047274567) (lf 1062926485121531916) (lf 7047274567) (lf 7047274567)) (lf 3506487)) (node (node (lf 3959660571) (lf 113254932512792) (lf 3959660571) (lf 3959660571)) (node (lf 56630687948871) (lf 1004393986301149204) (lf 56630687948871) (lf 56630687948871)) (node (lf 8855513644349823500462) (lf 828752496758816804) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3457393)) (node (node (lf 6509830161) (lf 16107044908) (lf 6509830161) (lf 6509830161)) (node (lf 100949364644900102929432590) (lf 1004413778987139114) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13872528070710125199416) (lf 909834881834975280) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 113262784528408))) (node (node (node (lf 13355835527) (lf 95668451344430) (lf 13355835527) (lf 13355835527)) (node (lf 62125695672337) (lf 7600896323561772761134) (lf 62125695672337) (lf 62125695672337)) (node (lf 12986944728738600452128) (lf 6272631650169745866760) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3326217)) (node (node (lf 82209907356971112272592904) (lf 783705503087034384) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12550824107) (lf 122606687084582) (lf 12550824107) (lf 12550824107)) (node (lf 16175145189) (lf 990868890010124300) (lf 16175145189) (lf 16175145189)) (lf 3260741)) (node (node (lf 15944730714125) (lf 131948912230424) (lf 15944730714125) (lf 15944730714125)) (node (lf 1908873) (lf 860278799299035172) (lf 1908873) (lf 1908873)) (node (lf 140753663541480) (lf 8707854084876131860516) (lf 140753663541480) (lf 140753663541480)) (lf 3375485)) (node (node (lf 1315075282931302404) (lf 138550679928886) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 62128917192721) (lf 134153237332016) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846250171) (lf 129749620490288) (lf 16846250171) (lf 16846250171)) (lf 878301993364799516)))) (node (node (node (node (lf 1138821) (lf 1335382) (lf 1138821) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 16107044950) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 2007189) (lf 122608700489796) (lf 2007189) (lf 2007189)) (node (lf 974959) (lf 1062950674377605176) (lf 974959) (lf 974959))) (node (node (lf 11476770955) (lf 1135012670153392192) (lf 11476770955) (lf 11476770955)) (node (lf 12013838485) (lf 95665565466670) (lf 12013838485) (lf 12013838485)) (node (lf 1990851) (lf 1062924286098538504) (lf 1990851) (lf 1990851)) (lf 3522847)) (node (node (lf 7748434236364146507923) (lf 927820694518611984) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516151) (lf 1099000913752653832) (lf 516151) (lf 516151)) (node (lf 7584194605) (lf 6789149506826970382372) (lf 7584194605) (lf 7584194605)) (lf 3473751)) (node (node (lf 221207) (lf 981870486713892892) (lf 221207) (lf 221207)) (node (lf 7315480645) (lf 1062972118612672548) (lf 7315480645) (lf 7315480645)) (node (lf 13724936103172250681444) (lf 891806189405732906) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 878287698908119056))) (node (node (node (lf 4630585349) (lf 107214061027372) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416805) (lf 864791188308672556) (lf 59926672416805) (lf 59926672416805)) (node (lf 8191345281055680184474) (lf 990902981514461258) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445859000902036996286) (lf 990902974870585418) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 79174300680324) (lf 13087211616) (lf 79174300680324) (lf 79174300680324)) (node (lf 65424633258023) (lf 981886979791339578) (lf 65424633258023) (lf 65424633258023)) (node (lf 15638241477) (lf 6789167508031340363788) (lf 15638241477) (lf 15638241477)) (lf 3359023)) (node (node (lf 12282159251) (lf 12214255640) (lf 12282159251) (lf 12282159251)) (node (lf 581699) (lf 1004418175020449804) (lf 581699) (lf 581699)) (node (lf 7449960495) (lf 90165322580004) (lf 7449960495) (lf 7449960495)) (lf 3162467)) (node (node (lf 1564815) (lf 8855419025868775440412) (lf 1564815) (lf 1564815)) (node (lf 12249052440094292082700) (lf 1004418176765280294) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 7986667575) (lf 97861903990832) (lf 7986667575) (lf 7986667575)) (lf 107212048367632))) (node (node (node (lf 1006706695) (lf 13087211564) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176664260774) (lf 113256140750892) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14832853149) (lf 1062970471157170268) (lf 14832853149) (lf 14832853149)) (lf 3162371)) (node (node (lf 11745239183) (lf 8855139796094808195088) (lf 11745239183) (lf 11745239183)) (node (lf 35737953558553) (lf 981897974907617358) (lf 35737953558553) (lf 35737953558553)) (node (lf 16577798375) (lf 7453313345080875483148) (lf 16577798375) (lf 16577798375)) (lf 3506491)) (node (node (lf 3959644171) (lf 819750793317302296) (lf 3959644171) (lf 3959644171)) (node (lf 15503843527) (lf 1004400583371014164) (lf 15503843527) (lf 15503843527)) (node (lf 62129722695729) (lf 7453367401470543560740) (lf 62129722695729) (lf 62129722695729)) (lf 3178869)) (node (node (lf 12953329809) (lf 102266258800686) (lf 12953329809) (lf 12953329809)) (node (lf 1071978770998050958) (lf 105015708942384) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8389615707) (lf 1062957271447273520) (lf 8389615707) (lf 8389615707)) (lf 13087014936))) (node (node (node (lf 7305658333200028598407) (lf 107214598225974) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1466419) (lf 7600923345159537033262) (lf 1466419) (lf 1466419)) (node (lf 843877) (lf 765686706665242632) (lf 843877) (lf 843877)) (lf 3522833)) (node (node (lf 720655664502898824) (lf 1080943082922672144) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 138001260109995) (lf 122610311200831) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315742763) (lf 8707908114877520871436) (lf 7315742763) (lf 7315742763)) (lf 3211591)) (node (node (lf 85837127537679366701088780) (lf 95667980976156) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 7181295691) (lf 105014366699556) (lf 7181295691) (lf 7181295691)) (node (lf 7852679219) (lf 765703199339659302) (lf 7852679219) (lf 7852679219)) (lf 3539325)) (node (node (lf 10773348923200854310916) (lf 12483035194) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12470512451469747699730) (lf 122607492530226) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727329366109) (lf 1098999263142838320) (lf 68727329366109) (lf 68727329366109)) (lf 107212853395484)))) (node (node (node (node (lf 1138823) (lf 786467) (lf 1138823) (lf 1138823)) (node (lf 837765199679471754) (lf 138553095848026) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 47834326425623) (lf 1062957277017636932) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105591) (lf 909834882237677636) (lf 2105591) (lf 2105591))) (node (node (lf 13624369291) (lf 113260637192270) (lf 13624369291) (lf 13624369291)) (node (lf 1515669) (lf 1135002771931463726) (lf 1515669) (lf 1515669)) (node (lf 7315726437) (lf 738667307924226060) (lf 7315726437) (lf 7315726437)) (lf 3309861)) (node (node (lf 10182728842672787832836) (lf 1080943082923098128) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1564855) (lf 860278797688422412) (lf 1564855) (lf 1564855)) (node (lf 1135039063399416036) (lf 6567806592340562624548) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3391835)) (node (node (lf 516111) (lf 7084333436405832597532) (lf 516111) (lf 516111)) (node (lf 7315480589) (lf 105014500917286) (lf 7315480589) (lf 7315480589)) (node (lf 16980549875) (lf 1044928579018031146) (lf 16980549875) (lf 16980549875)) (lf 837748699420712976))) (node (node (node (lf 2483200005) (lf 107214866432044) (lf 2483200005) (lf 2483200005)) (node (lf 11068532859376786292748) (lf 1080963973643681836) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1810525) (lf 1062972121162809418) (lf 1810525) (lf 1810525)) (node (lf 8658067553) (lf 1044956066809086032) (lf 8658067553) (lf 8658067553))) (node (node (lf 1171471) (lf 702640708586242064) (lf 1171471) (lf 1171471)) (node (lf 135802102669491) (lf 9298086860234290741312) (lf 135802102669491) (lf 135802102669491)) (node (lf 15906676901) (lf 9002776796880513089548) (lf 15906676901) (lf 15906676901)) (lf 3244337)) (node (node (lf 18143619751945) (lf 704536) (lf 18143619751945) (lf 18143619751945)) (node (lf 1630403) (lf 1062926485121654796) (lf 1630403) (lf 1630403)) (node (lf 16175194343) (lf 1062939679261065252) (lf 16175194343) (lf 16175194343)) (lf 3342691)) (node (node (lf 2214830105) (lf 11677319212) (lf 2214830105) (lf 2214830105)) (node (lf 44535523139655) (lf 1062954526560845862) (lf 44535523139655) (lf 44535523139655)) (node (lf 66528440393833) (lf 891813885987192880) (lf 66528440393833) (lf 66528440393833)) (lf 1597464))) (node (node (node (lf 4764852231) (lf 878307492130979886) (lf 4764852231) (lf 4764852231)) (node (lf 35737416622125) (lf 131948912312364) (lf 35737416622125) (lf 35737416622125)) (node (lf 1826911) (lf 1099008066416705644) (lf 1826911) (lf 1826911)) (lf 3285391)) (node (node (lf 11745222791) (lf 100065222246416) (lf 11745222791) (lf 11745222791)) (node (lf 12953526455) (lf 1135020364117311566) (lf 12953526455) (lf 12953526455)) (node (lf 16577781959) (lf 7453367388276404027404) (lf 16577781959) (lf 16577781959)) (lf 3408193)) (node (node (lf 12550643867) (lf 1135002771930857496) (lf 12550643867) (lf 12550643867)) (node (lf 15637995717) (lf 1004411578487455764) (lf 15637995717) (lf 15637995717)) (node (lf 111225898279995991999184976) (lf 8707745998485074772004) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3342709)) (node (node (lf 319523) (lf 11677728814) (lf 319523) (lf 319523)) (node (lf 7583965263) (lf 111063492804656) (lf 7583965263) (lf 7583965263)) (node (lf 8255135803) (lf 1062958370958917680) (lf 8255135803) (lf 8255135803)) (lf 10469269532))) (node (node (node (lf 1188959098322862084) (lf 927848738104918074) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12282388627) (lf 864786794020339758) (lf 12282388627) (lf 12282388627)) (node (lf 1892581) (lf 882780298319101960) (lf 1892581) (lf 1892581)) (lf 3326229)) (node (node (lf 87970662170760) (lf 783705506442493968) (lf 87970662170760) (lf 87970662170760)) (node (lf 16980123835) (lf 860278797419986952) (lf 16980123835) (lf 16980123835)) (node (lf 15906726091) (lf 738671708118220820) (lf 15906726091) (lf 15906726091)) (lf 3490125)) (node (node (lf 10478164982626875768844) (lf 113260167282716) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 129207314800843) (lf 882810541331480612) (lf 129207314800843) (lf 129207314800843)) (node (lf 7718199347) (lf 91264834207782) (lf 7718199347) (lf 7718199347)) (lf 3441023)) (node (node (lf 10847144912193109418018) (lf 113262583201856) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1089990970752647314) (lf 882810542673657912) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 14020102025499227553884) (lf 7453367409167124955186) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 107212853674012))))) (node (node (node (node (node (lf 155653) (lf 1597484) (lf 155653) (lf 155653)) (node (lf 819750800901554310) (lf 12885884992) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16443482323) (lf 1004418177973239864) (lf 16443482323) (lf 16443482323)) (node (lf 16980549853) (lf 8117450199120411656248) (lf 16980549853) (lf 16980549853))) (node (node (lf 2885787659) (lf 105558888177728) (lf 2885787659) (lf 2885787659)) (node (lf 8929061901273685835922) (lf 927837188803641390) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1925351) (lf 828737103596027912) (lf 1925351) (lf 1925351)) (lf 3391773)) (node (node (lf 5570207763) (lf 9297978747454954586128) (lf 5570207763) (lf 5570207763)) (node (lf 2072769) (lf 909832137216704520) (lf 2072769) (lf 2072769)) (node (lf 16846250155) (lf 81369229557780) (lf 16846250155) (lf 16846250155)) (lf 3162451)) (node (node (lf 14832378013) (lf 10469965852) (lf 14832378013) (lf 14832378013)) (node (lf 1053962173196812426) (lf 105014366961700) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846315731) (lf 8707691956389057855526) (lf 16846315731) (lf 16846315731)) (lf 107212852977692))) (node (node (node (lf 1335435) (lf 16107044931) (lf 1335435) (lf 1335435)) (node (lf 26941055131685) (lf 138554572243056) (lf 26941055131685) (lf 26941055131685)) (node (lf 51133398278171) (lf 122608834707526) (lf 51133398278171) (lf 51133398278171)) (node (lf 2056431) (lf 1062957271447371844) (lf 2056431) (lf 2056431))) (node (node (lf 3020038157) (lf 119859854393430) (lf 3020038157) (lf 3020038157)) (node (lf 2007205) (lf 8855364996966898057270) (lf 2007205) (lf 2007205)) (node (lf 7315693637) (lf 8560027917512914272268) (lf 7315693637) (lf 7315693637)) (lf 3309863)) (node (node (lf 10537312389) (lf 10469212184) (lf 10537312389) (lf 10537312389)) (node (lf 11806492703664705503264) (lf 1004400582834143244) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 138554573168868) (lf 8707628904894762926116) (lf 138554573168868) (lf 138554573168868)) (lf 3375457)) (node (node (lf 1564833) (lf 8855256896282189807644) (lf 1564833) (lf 1564833)) (node (lf 6241787917) (lf 1004403883113906214) (lf 6241787917) (lf 6241787917)) (node (lf 2072821) (lf 9002839863767970807850) (lf 2072821) (lf 2072821)) (lf 927831143100301328))) (node (node (node (lf 11074084997) (lf 113262784528428) (lf 11074084997) (lf 11074084997)) (node (lf 61026049777679) (lf 927847081589604396) (lf 61026049777679) (lf 61026049777679)) (node (lf 6241869853) (lf 129757338239056) (lf 6241869853) (lf 6241869853)) (node (lf 8657969249) (lf 9003074085033454960744) (lf 8657969249) (lf 8657969249))) (node (node (lf 3154239499) (lf 927820693310210064) (lf 3154239499) (lf 3154239499)) (node (lf 135801968418967) (lf 981890279936835648) (lf 135801968418967) (lf 135801968418967)) (node (lf 1892455) (lf 76971183046668) (lf 1892455) (lf 1892455)) (lf 3326259)) (node (node (lf 1269787) (lf 100059182366744) (lf 1269787) (lf 1269787)) (node (lf 1876165) (lf 860277698713649172) (lf 1876165) (lf 1876165)) (node (lf 16040911055) (lf 7231952429390097743908) (lf 16040911055) (lf 16040911055)) (lf 3342697)) (node (node (lf 4362346521) (lf 704556) (lf 4362346521) (lf 4362346521)) (node (lf 61028197523471) (lf 860288695306485802) (lf 61028197523471) (lf 61028197523471)) (node (lf 13872528070710259515448) (lf 1062950674377408560) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 107214597963800))) (node (node (node (lf 11208302727) (lf 107214061436974) (lf 11208302727) (lf 11208302727)) (node (lf 62125695688721) (lf 819750796135940142) (lf 62125695688721) (lf 62125695688721)) (node (lf 1827035) (lf 630578719991365640) (lf 1827035) (lf 1827035)) (lf 3211529)) (node (node (lf 44531361882121) (lf 131951059927056) (lf 44531361882121) (lf 44531361882121)) (node (lf 11585104751532957909034) (lf 131949449314400) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1621357445551800420) (lf 909804095912099852) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3547567)) (node (node (lf 14698111115) (lf 1135012667535654936) (lf 14698111115) (lf 14698111115)) (node (lf 1908933) (lf 1004423673115541524) (lf 1908933) (lf 1908933)) (node (lf 1153054011731837160) (lf 1044925280483409956) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3506553)) (node (node (lf 1400995) (lf 12214599734) (lf 1400995) (lf 1400995)) (node (lf 7584096337) (lf 122610311200816) (lf 7584096337) (lf 7584096337)) (node (lf 16846315739) (lf 115454224498736) (lf 16846315739) (lf 16846315739)) (lf 107212853051420)))) (node (node (node (node (lf 286739) (lf 13087752250) (lf 286739) (lf 286739)) (node (lf 8486322024707295297670) (lf 13825409102) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1810581) (lf 909834881834975295) (lf 1810581) (lf 1810581)) (node (lf 1056887) (lf 8707773031077955321912) (lf 1056887) (lf 1056887))) (node (node (lf 5033517067) (lf 107215269396544) (lf 5033517067) (lf 5033517067)) (node (lf 1466533) (lf 981880382721572910) (lf 1466533) (lf 1466533)) (node (lf 1990891) (lf 909801896888844296) (lf 1990891) (lf 1990891)) (lf 3408159)) (node (node (lf 12013707411) (lf 864770299064221712) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 990896930509520904) (lf 1564735) (lf 1564735)) (node (lf 8389501035) (lf 990873288056635412) (lf 8389501035) (lf 8389501035)) (lf 3359063)) (node (node (lf 8117288054694580748428) (lf 864776894657429532) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7315529803) (lf 990896932388569124) (lf 7315529803) (lf 7315529803)) (node (lf 2007157) (lf 1062940778772955174) (lf 2007157) (lf 2007157)) (lf 119859854393379))) (node (node (node (lf 872488965) (lf 16912769148) (lf 872488965) (lf 872488965)) (node (lf 59926403964965) (lf 95663954444332) (lf 59926403964965) (lf 59926403964965)) (node (lf 104576584825608357357895706) (lf 1099000917913403462) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023615) (lf 9003056050843736145988) (lf 2023615) (lf 2023615))) (node (node (lf 86321394720901) (lf 119859854639194) (lf 86321394720901) (lf 86321394720901)) (node (lf 1499191) (lf 864793391090106426) (lf 1499191) (lf 1499191)) (node (lf 6778560549) (lf 747674509326467084) (lf 6778560549) (lf 6778560549)) (lf 3440941)) (node (node (lf 3691192343) (lf 1080949679992307736) (lf 3691192343) (lf 3691192343)) (node (lf 1153027620231119008) (lf 1004411577950584844) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7584211023) (lf 882795691481890852) (lf 7584211023) (lf 7584211023)) (lf 3490145)) (node (node (lf 1564827) (lf 864776898415689756) (lf 1564827) (lf 1564827)) (node (lf 7315431437) (lf 909832139229970470) (lf 7315431437) (lf 7315431437)) (node (lf 8121147495) (lf 1062942977796210730) (lf 8121147495) (lf 8121147495)) (lf 107212048171024))) (node (node (node (lf 11074183301) (lf 13087014956) (lf 11074183301) (lf 11074183301)) (node (lf 131403384971407) (lf 1080969471201902636) (lf 131403384971407) (lf 131403384971407)) (node (lf 68725987057693) (lf 1062972121699680338) (lf 68725987057693) (lf 68725987057693)) (lf 17249050817)) (node (node (lf 5301985295) (lf 1134986279256260624) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651826838) (lf 1135012667535917120) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047274535) (lf 1098955282677366796) (lf 7047274535) (lf 7047274535)) (lf 3522871)) (node (node (lf 6107144219) (lf 6442811416) (lf 6107144219) (lf 6107144219)) (node (lf 47834057990151) (lf 1004396185324437524) (lf 47834057990151) (lf 47834057990151)) (node (lf 1974385) (lf 8560118002699601379364) (lf 1974385) (lf 1974385)) (lf 3482023)) (node (node (lf 6510092321) (lf 983084) (lf 6510092321) (lf 6510092321)) (node (lf 131405532717255) (lf 1004423674591936554) (lf 131405532717255) (lf 131405532717255)) (node (lf 2056315) (lf 107757508788272) (lf 2056315) (lf 2056315)) (lf 10939449368))) (node (node (node (lf 11208417415) (lf 107214061633582) (lf 11208417415) (lf 11208417415)) (node (lf 62126769446929) (lf 837765194645454894) (lf 62126769446929) (lf 62126769446929)) (node (lf 12987084341976450695200) (lf 738665108900970504) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3375377)) (node (node (lf 82209907429036952849072140) (lf 864770297587662864) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16845856947) (lf 105014501302310) (lf 16845856947) (lf 16845856947)) (node (lf 131957033582820) (lf 1044912086343876620) (lf 131957033582820) (lf 131957033582820)) (lf 3293509)) (node (node (lf 51129237069845) (lf 1080983764853276696) (lf 51129237069845) (lf 51129237069845)) (node (lf 127556637982856) (lf 1004393987374891044) (lf 127556637982856) (lf 127556637982856)) (node (lf 140753663525096) (lf 8707908128071660404772) (lf 140753663525096) (lf 140753663525096)) (lf 3391869)) (node (node (lf 1315106069726666786) (lf 105565599039546) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 1728595) (lf 882810542271004722) (lf 1728595) (lf 1728595)) (node (lf 16846119099) (lf 134148203872304) (lf 16846119099) (lf 16846119099)) (lf 878304192388087836)))) (node (node (node (node (lf 1204357) (lf 1597526) (lf 1204357) (lf 1204357)) (node (lf 90068884532266470469812234) (lf 16912449622) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14832672917) (lf 1004418178778546244) (lf 14832672917) (lf 14832672917)) (node (lf 974911) (lf 8707854095871248138296) (lf 974911) (lf 974911))) (node (node (lf 13624254603) (lf 1135012667535679552) (lf 13624254603) (lf 13624254603)) (node (lf 16443138213) (lf 1135002771931267118) (lf 16443138213) (lf 16443138213)) (node (lf 1990819) (lf 666609716033650700) (lf 1990819) (lf 1990819)) (lf 3178789)) (node (node (lf 1220629) (lf 8855364976076177129488) (lf 1220629) (lf 1220629)) (node (lf 516143) (lf 1004384090159480844) (lf 516143) (lf 516143)) (node (lf 8389500973) (lf 747687703466000420) (lf 8389500973) (lf 8389500973)) (lf 3490135)) (node (node (lf 221199) (lf 85768349777948) (lf 221199) (lf 221199)) (node (lf 5033730061) (lf 1098983323445657636) (lf 5033730061) (lf 5033730061)) (node (lf 1675405039932162148) (lf 909820588183650346) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 10939924496))) (node (node (node (lf 1409392645) (lf 100066497314860) (lf 1409392645) (lf 1409392645)) (node (lf 59926672416781) (lf 927841584031383596) (lf 59926672416781) (lf 59926672416781)) (node (lf 9224371956933029675162) (lf 1004423676739420234) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105473) (lf 1062960569982255178) (lf 2105473) (lf 2105473))) (node (node (lf 85771571798154) (lf 138551552344160) (lf 85771571798154) (lf 85771571798154)) (node (lf 93696104730989123407855638) (lf 1080966172667281466) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15638241445) (lf 765688907835981836) (lf 15638241445) (lf 15638241445)) (lf 3408175)) (node (node (lf 12282159239) (lf 12482723864) (lf 12282159239) (lf 12282159239)) (node (lf 614467) (lf 990896930777956364) (lf 614467) (lf 614467)) (node (lf 7449927727) (lf 945846087204601892) (lf 7449927727) (lf 7449927727)) (lf 3195235)) (node (node (lf 1826959) (lf 9298140883638609985564) (lf 1826959) (lf 1826959)) (node (lf 12249124497688330010636) (lf 990896932522786854) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 16577880247) (lf 990889780730806320) (lf 16577880247) (lf 16577880247)) (lf 1135014318145765392))) (node (node (node (lf 2617319431) (lf 878301994572759086) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664260750) (lf 1080977167783411756) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 139103053766813) (lf 1062972122370768988) (lf 139103053766813) (lf 139103053766813)) (lf 3187075)) (node (node (lf 13892722831) (lf 702640714760290320) (lf 13892722831) (lf 13892722831)) (node (lf 66524816023607) (lf 9298140911126400680014) (lf 66524816023607) (lf 66524816023607)) (node (lf 15638257831) (lf 828739302619283468) (lf 15638257831) (lf 15638257831)) (lf 3522875)) (node (node (lf 6107389979) (lf 837765192095219736) (lf 6107389979) (lf 6107389979)) (node (lf 13893165191) (lf 1004403881905946644) (lf 13893165191) (lf 13893165191)) (node (lf 62129722499121) (lf 882795692287361060) (lf 62129722499121) (lf 62129722499121)) (lf 3195253)) (node (node (lf 105563922071696) (lf 105564793733166) (lf 105563922071696) (lf 105563922071696)) (node (lf 1071978770998018190) (lf 107764957872176) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8389615675) (lf 1098986069003108400) (lf 8389615675) (lf 8389615675)) (lf 131954482479128))) (node (node (node (lf 1122313) (lf 107214598504502) (lf 1122313) (lf 1122313)) (node (lf 11289920813158002606098) (lf 8043645202929371578414) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 942181) (lf 8707628889501600137224) (lf 942181) (lf 942181)) (lf 3178773)) (node (node (lf 720655664502898824) (lf 79172890624016) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9224227823600260169882) (lf 1004379691844468744) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7181262891) (lf 6272631656766815633428) (lf 7181262891) (lf 7181262891)) (lf 3260743)) (node (node (lf 10478164982626875818004) (lf 100066027552796) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 7181393995) (lf 860285396368900132) (lf 7181393995) (lf 7181393995)) (node (lf 7986896979) (lf 828753594659766310) (lf 7986896979) (lf 7986896979)) (lf 3359103)) (node (node (lf 125355399856260) (lf 131953878499386) (lf 125355399856260) (lf 125355399856260)) (node (lf 12470512453668770955282) (lf 990896933328093234) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 114852675792889672658419804) (lf 1062977062656868400) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 981891931620196380)))) (node (node (node (node (lf 1204359) (lf 1335392) (lf 1204359) (lf 1204359)) (node (lf 1053944579064422562) (lf 16107044960) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12618104422856248672278) (lf 1062972120760156228) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105583) (lf 8117477227315245695044) (lf 2105583) (lf 2105583))) (node (node (lf 13624500363) (lf 113262784675918) (lf 13624500363) (lf 13624500363)) (node (lf 2007225) (lf 7084387493895012302902) (lf 2007225) (lf 2007225)) (node (lf 7852597349) (lf 6789140486433576091660) (lf 7852597349) (lf 7852597349)) (lf 3326245)) (node (node (lf 1243006692703223812) (lf 79172891050000) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1564847) (lf 1004393985764278284) (lf 1564847) (lf 1564847)) (node (lf 1135039063399416036) (lf 6789167521225479897124) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3440987)) (node (node (lf 86441664369572614215221262) (lf 7600842270470639566876) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 6241787973) (lf 122606686961702) (lf 6241787973) (lf 6241787973)) (node (lf 16980549875) (lf 1062942977795948586) (lf 16980549875) (lf 16980549875)) (lf 837748700024881168))) (node (node (node (lf 4630683653) (lf 105564055535660) (lf 4630683653) (lf 4630683653)) (node (lf 11068532859376786243596) (lf 100063611633708) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6510321755) (lf 1099000918181838922) (lf 6510321755) (lf 6510321755)) (node (lf 8658067521) (lf 1062970465587003472) (lf 8658067521) (lf 8658067521))) (node (node (lf 1140973579) (lf 9663873040) (lf 1140973579) (lf 1140973579)) (node (lf 101717107859607) (lf 981890277923536960) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443547845) (lf 801717702841729036) (lf 16443547845) (lf 16443547845)) (lf 3309873)) (node (node (lf 31337759285257) (lf 786456) (lf 31337759285257) (lf 31337759285257)) (node (lf 1663171) (lf 1062926485121916940) (lf 1663171) (lf 1663171)) (node (lf 16175194319) (lf 1098968476816900132) (lf 16175194319) (lf 16175194319)) (lf 3178857)) (node (node (lf 2214830097) (lf 12214255660) (lf 2214830097) (lf 2214830097)) (node (lf 61028331806791) (lf 1062972118746890278) (lf 61028331806791) (lf 61028331806791)) (node (lf 70926621122665) (lf 909828284765110320) (lf 70926621122665) (lf 70926621122665)) (lf 10939105304))) (node (node (node (lf 4764917767) (lf 927837191689322542) (lf 4764917767) (lf 4764917767)) (node (lf 26941189365777) (lf 138546787385388) (lf 26941189365777) (lf 26941189365777)) (node (lf 794719) (lf 6051162634893771505672) (lf 794719) (lf 794719)) (lf 3293443)) (node (node (lf 13892706439) (lf 102264245534736) (lf 13892706439) (lf 13892706439)) (node (lf 12886417590) (lf 1080977168320561230) (lf 12886417590) (lf 12886417590)) (node (lf 16577781927) (lf 882782498147827724) (lf 16577781927) (lf 16577781927)) (lf 3440961)) (node (node (lf 14698127515) (lf 1080963973643681816) (lf 14698127515) (lf 14698127515)) (node (lf 13356277897) (lf 1004413777510744084) (lf 13356277897) (lf 13356277897)) (node (lf 111225898279995991999184944) (lf 9002893903664964468772) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3252619)) (node (node (lf 352291) (lf 131953073193006) (lf 352291) (lf 352291)) (node (lf 5436465169) (lf 5369225264) (lf 5436465169) (lf 5436465169)) (node (lf 16980599027) (lf 111056043720752) (lf 16980599027) (lf 16980599027)) (lf 10940022812))) (node (node (node (lf 1188963496369373188) (lf 981891933633462330) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 16308953267) (lf 9298023799943902789678) (lf 16308953267) (lf 16308953267)) (node (lf 1925349) (lf 909801896485978120) (lf 1925349) (lf 1925349)) (lf 3375385)) (node (node (lf 87970662154376) (lf 8855220860888101011472) (lf 87970662154376) (lf 87970662154376)) (node (lf 1532061) (lf 1004393985495842824) (lf 1532061) (lf 1532061)) (node (lf 15906726059) (lf 8707601874500905631764) (lf 15906726059) (lf 15906726059)) (lf 3359055)) (node (node (lf 86322065875085) (lf 10469687324) (lf 86322065875085) (lf 86322065875085)) (node (lf 120410416439435) (lf 1004410480049553444) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577896691) (lf 1044926379994775590) (lf 16577896691) (lf 16577896691)) (lf 3506559)) (node (node (lf 10847144907794593103878) (lf 12885606464) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1810643) (lf 1004410481391730744) (lf 1810643) (lf 1810643)) (node (lf 14020102025498824900700) (lf 8707908135768241799218) (lf 14020102025498824900700) (lf 14020102025498824900700)) (lf 1135014318951071772))))) (node (node (node (node (node (lf 286725) (lf 11678277678) (lf 286725) (lf 286725)) (node (lf 1035927981531652258) (lf 138551351017536) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14161584277) (lf 990896933730746424) (lf 14161584277) (lf 14161584277)) (node (lf 16980484317) (lf 8707746009480191049784) (lf 16980484317) (lf 16980484317))) (node (node (lf 5033271307) (lf 981890282822516800) (lf 5033271307) (lf 5033271307)) (node (lf 1515699) (lf 9298086850338686091310) (lf 1515699) (lf 1515699)) (node (lf 1990887) (lf 8707691939896383438856) (lf 1990887) (lf 1990887)) (lf 3490077)) (node (node (lf 5570453523) (lf 7600896307069098344464) (lf 5570453523) (lf 5570453523)) (node (lf 16980123805) (lf 1004413776705437704) (lf 16980123805) (lf 16980123805)) (node (lf 15772246187) (lf 990873288056373268) (lf 15772246187) (lf 15772246187)) (lf 3277139)) (node (node (lf 10537312397) (lf 138548935098396) (lf 10537312397) (lf 10537312397)) (node (lf 8634058124478159274122) (lf 122606553006116) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315699) (lf 7453367402570055188518) (lf 16846315699) (lf 16846315699)) (lf 1335363))) (node (node (node (lf 1597579) (lf 16107724912) (lf 1597579) (lf 1597579)) (node (lf 26941055131661) (lf 16912449656) (lf 26941055131661) (lf 26941055131661)) (node (lf 104576584825608357357961290) (lf 1004418178912763974) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056383) (lf 1098986069003206724) (lf 2056383) (lf 2056383))) (node (node (lf 1946263557) (lf 13087211606) (lf 1946263557) (lf 1946263557)) (node (lf 2007189) (lf 9298239977124063477814) (lf 2007189) (lf 2007189)) (node (lf 7315693605) (lf 8707601870102859120652) (lf 7315693605) (lf 7315693605)) (lf 3162411)) (node (node (lf 1286293) (lf 85764859985944) (lf 1286293) (lf 1286293)) (node (lf 96718788228421268019740704) (lf 1004403881369075724) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1957999) (lf 9002776810074652622884) (lf 1957999) (lf 1957999)) (lf 3408225)) (node (node (lf 1826977) (lf 837755299040804892) (lf 1826977) (lf 1826977)) (node (lf 7315529741) (lf 882810541465698342) (lf 7315529741) (lf 7315529741)) (node (lf 2007269) (lf 8707746001783609655338) (lf 2007269) (lf 2007269)) (lf 927848735286345744))) (node (node (node (lf 10000375941) (lf 13086933036) (lf 10000375941) (lf 10000375941)) (node (lf 91277957943850287122169870) (lf 105558888153132) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 68725718605853) (lf 134155384815696) (lf 68725718605853) (lf 68725718605853)) (lf 8657969217)) (node (node (lf 5301723147) (lf 79171279847440) (lf 5301723147) (lf 5301723147)) (node (lf 7010591510958326464662) (lf 9298140903429819285568) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7449944167) (lf 990868890009862156) (lf 7449944167) (lf 7449944167)) (lf 3359031)) (node (node (lf 1946378259) (lf 102258474057752) (lf 1946378259) (lf 1946378259)) (node (lf 1613957) (lf 1004392886789505044) (lf 1613957) (lf 1613957)) (node (lf 16040911023) (lf 7305739405685070168100) (lf 16040911023) (lf 16040911023)) (lf 3285391)) (node (node (lf 6509830169) (lf 14630469676) (lf 6509830169) (lf 6509830169)) (node (lf 100949364644900102929465414) (lf 882810541734133802) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13872496543863466164280) (lf 1098979471933243440) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 107214866432024))) (node (node (node (lf 13355786375) (lf 1080959579020197934) (lf 13355786375) (lf 13355786375)) (node (lf 35737416605713) (lf 9297978763947629002798) (lf 35737416605713) (lf 35737416605713)) (node (lf 1827023) (lf 8707493781512778776584) (lf 1827023) (lf 1827023)) (lf 3260681)) (node (node (lf 44533509398541) (lf 9664659472) (lf 44533509398541) (lf 44533509398541)) (node (lf 11585104751532957909018) (lf 1135039055815114848) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1621361843598311524) (lf 8117477196528920117260) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3178821)) (node (node (lf 14698373275) (lf 113256140750872) (lf 14698373275) (lf 14698373275)) (node (lf 1613961) (lf 1062972117538930708) (lf 1613961) (lf 1613961)) (node (lf 132507124990184) (lf 1062939679261327396) (lf 132507124990184) (lf 132507124990184)) (lf 3187075)) (node (node (lf 1466531) (lf 131953610063926) (lf 1466531) (lf 1466531)) (node (lf 6510223377) (lf 127556167467056) (lf 6510223377) (lf 6510223377)) (node (lf 16846315707) (lf 120952453726256) (lf 16846315707) (lf 16846315707)) (lf 783715955829489692)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12886237248) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 138552290541646) (lf 1400875) (lf 1400875)) (node (lf 2007237) (lf 909834889686761540) (lf 2007237) (lf 2007237)) (node (lf 1007735) (lf 990893079265935416) (lf 1007735) (lf 1007735))) (node (node (lf 9597722763) (lf 1080971125838446656) (lf 9597722763) (lf 9597722763)) (node (lf 1466517) (lf 981880384332185646) (lf 1466517) (lf 1466517)) (node (lf 1925315) (lf 8707773004689676255240) (lf 1925315) (lf 1925315)) (lf 3440927)) (node (node (lf 14161191059) (lf 8855301925681393827856) (lf 14161191059) (lf 14161191059)) (node (lf 532543) (lf 1004423672310235144) (lf 532543) (lf 532543)) (node (lf 8389533805) (lf 8707908119275567382548) (lf 8389533805) (lf 8389533805)) (lf 3408215)) (node (node (lf 270363) (lf 927827290380140572) (lf 270363) (lf 270363)) (node (lf 5436432397) (lf 1004423674189283364) (lf 5436432397) (lf 5436432397)) (node (lf 68727597867123) (lf 828755793683021866) (lf 68727597867123) (lf 68727597867123)) (lf 138551552344099))) (node (node (node (lf 1409359877) (lf 16913031292) (lf 1409359877) (lf 1409359877)) (node (lf 59926403964941) (lf 1080959575597105196) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510733439179) (lf 122609103142986) (lf 121510733439179) (lf 121510733439179)) (node (lf 1958111) (lf 9003074065242245660740) (lf 1958111) (lf 1958111))) (node (node (lf 702640716170477700) (lf 1135026965952036954) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 31339772796967) (lf 9298023806540972556346) (lf 31339772796967) (lf 31339772796967)) (node (lf 15906709733) (lf 8707610877302113878028) (lf 15906709733) (lf 15906709733)) (lf 3457325)) (node (node (lf 5838675991) (lf 360472) (lf 5838675991) (lf 5838675991)) (node (lf 1597507) (lf 1004413776973873164) (lf 1597507) (lf 1597507)) (node (lf 7584210991) (lf 891802890870849572) (lf 7584210991) (lf 7584210991)) (lf 3514795)) (node (node (lf 1237135) (lf 9298023790048298139676) (lf 1237135) (lf 1237135)) (node (lf 7315628045) (lf 105014501179430) (lf 7315628045) (lf 7315628045)) (node (lf 8121147479) (lf 8707854088174666743850) (lf 8121147479) (lf 8121147479)) (lf 1080953530431176720))) (node (node (node (lf 13221798021) (lf 131954482479148) (lf 13221798021) (lf 13221798021)) (node (lf 131403384938639) (lf 105561169854508) (lf 131403384938639) (lf 131403384938639)) (node (lf 8389369885) (lf 1044956072647655516) (lf 8389369885) (lf 8389369885)) (lf 17248952513)) (node (node (lf 9731956875) (lf 85771570872336) (lf 9731956875) (lf 9731956875)) (node (lf 9076653868811560468630) (lf 1080969471739166784) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6912794663) (lf 8707664920497642422284) (lf 6912794663) (lf 6912794663)) (lf 3359035)) (node (node (lf 3959644179) (lf 131948911886360) (lf 3959644179) (lf 3959644179)) (node (lf 12027736546106338197510) (lf 105013292957716) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129856913457) (lf 8707691955289546227748) (lf 62129856913457) (lf 62129856913457)) (lf 3506545)) (node (node (lf 10805813393) (lf 16912449580) (lf 10805813393) (lf 10805813393)) (node (lf 1071978770998051014) (lf 1062972119015325738) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8389615731) (lf 990899676335603760) (lf 8389615731) (lf 8389615731)) (lf 13086933016))) (node (node (node (lf 13355901063) (lf 1135014320159031342) (lf 13355901063) (lf 13355901063)) (node (lf 11216124826914795126800) (lf 8855274920576303972398) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 106390194929471084095471648) (lf 738665111048454152) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3457297)) (node (node (lf 79724190736521) (lf 927820693310373904) (lf 79724190736521) (lf 79724190736521)) (node (lf 12550758555) (lf 122608834625599) (lf 12550758555) (lf 12550758555)) (node (lf 1925227) (lf 1062926485121794060) (lf 1925227) (lf 1925227)) (lf 3342661)) (node (node (lf 51129505521685) (lf 131948912312344) (lf 51129505521685) (lf 51129505521685)) (node (lf 1663051) (lf 860280998322323492) (lf 1663051) (lf 1663051)) (node (lf 1990771) (lf 9003056033251550101540) (lf 1990771) (lf 1990771)) (lf 3416479)) (node (node (lf 10773348923200854310916) (lf 113262180548666) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 63228026216531) (lf 1004410480989077554) (lf 63228026216531) (lf 63228026216531)) (node (lf 9298289549712696230074) (lf 1044956066809086000) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 878307490923020316)))) (node (node (node (node (lf 1335429) (lf 14631067738) (lf 1335429) (lf 1335429)) (node (lf 102816082649227) (lf 14630518874) (lf 102816082649227) (lf 102816082649227)) (node (lf 1098999269451923604) (lf 1004423676336767044) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 115457138689183988937637950) (lf 8707908139066776682552) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 11476787339) (lf 1135014321366990912) (lf 11476787339) (lf 11476787339)) (node (lf 16443138197) (lf 1080959576134516782) (lf 16443138197) (lf 16443138197)) (node (lf 8929278100447367282850) (lf 6125057699778824273932) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195173)) (node (node (lf 15944596496403) (lf 927820696129224720) (lf 15944596496403) (lf 15944596496403)) (node (lf 1581247) (lf 860277698176778252) (lf 1581247) (lf 1581247)) (node (lf 139104396091627) (lf 8707610890496253411364) (lf 139104396091627) (lf 139104396091627)) (lf 3539287)) (node (node (lf 516123) (lf 1080949679992438812) (lf 516123) (lf 516123)) (node (lf 7315628107) (lf 1099000915631702052) (lf 7315628107) (lf 7315628107)) (node (lf 1675407238955417700) (lf 93463857463338) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 107212047745040))) (node (node (node (lf 2483134469) (lf 107214597963820) (lf 2483134469) (lf 2483134469)) (node (lf 59926403915789) (lf 100061329932332) (lf 59926403915789) (lf 59926403915789)) (node (lf 9224371956933029609626) (lf 1044946177043005514) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067577) (lf 8707854105766852788298) (lf 8658067577) (lf 8658067577))) (node (node (lf 85771370446980) (lf 131954482544752) (lf 85771370446980) (lf 85771370446980)) (node (lf 93696104730989123407757334) (lf 927847082797678656) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443613413) (lf 8560054939110678544396) (lf 16443613413) (lf 16443613413)) (lf 3178801)) (node (node (lf 100065692762246) (lf 12885426200) (lf 100065692762246) (lf 100065692762246)) (node (lf 680003) (lf 1004423672578670604) (lf 680003) (lf 680003)) (node (lf 7449731119) (lf 990882084149395492) (lf 7449731119) (lf 7449731119)) (lf 3260771)) (node (node (lf 8191210140627507527822) (lf 1080949679992864796) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12249124504285802479628) (lf 1004423674323501094) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16577781943) (lf 1044932977064558640) (lf 16577781943) (lf 16577781943)) (lf 107212852920344))) (node (node (node (lf 4764803079) (lf 878304193596047406) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664227982) (lf 119853210615852) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16980353181) (lf 1099000919389798492) (lf 16980353181) (lf 16980353181)) (lf 3195139)) (node (node (lf 11745222795) (lf 9664036880) (lf 11745222795) (lf 11745222795)) (node (lf 66524279136281) (lf 1080977167783559246) (lf 66524279136281) (lf 66524279136281)) (node (lf 16040911047) (lf 8117396131735627300876) (lf 16040911047) (lf 16040911047)) (lf 3350935)) (node (node (lf 10537361555) (lf 864786790262095896) (lf 10537361555) (lf 10537361555)) (node (lf 1035941177349128326) (lf 882810540257738772) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 70926084153425) (lf 8117450188125295378468) (lf 70926084153425) (lf 70926084153425)) (lf 3277173)) (node (node (lf 1335331) (lf 113261375242286) (lf 1335331) (lf 1335331)) (node (lf 8781650092016033906830) (lf 122608700391472) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255332443) (lf 108857020432432) (lf 8255332443) (lf 8255332443)) (lf 13087211544))) (node (node (node (lf 13745036271623) (lf 864793393975787578) (lf 13745036271623) (lf 13745036271623)) (node (lf 11289920815357025861650) (lf 864786792409727022) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 942183) (lf 801715503818473480) (lf 942183) (lf 942183)) (lf 3277077)) (node (node (lf 79724123619464) (lf 6715398548333900709904) (lf 79724123619464) (lf 79724123619464)) (node (lf 1581243) (lf 1004384089891045384) (lf 1581243) (lf 1581243)) (node (lf 16040960235) (lf 738671705970737172) (lf 16040960235) (lf 16040960235)) (lf 3293511)) (node (node (lf 10478164982626875817996) (lf 102265050841116) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 58829979639883) (lf 1004400584444756004) (lf 58829979639883) (lf 58829979639883)) (node (lf 8255332435) (lf 882796790993518630) (lf 8255332435) (lf 8255332435)) (lf 3383707)) (node (node (lf 1368103) (lf 12483231802) (lf 1368103) (lf 1368103)) (node (lf 16309248211) (lf 1004423675128807474) (lf 16309248211) (lf 16309248211)) (node (lf 14020102025499227619436) (lf 1099005860212703280) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 107212853477404)))) (node (node (node (node (lf 1335431) (lf 786499) (lf 1335431) (lf 1335431)) (node (lf 1053937981793255562) (lf 983136) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12618104422856248573974) (lf 1098986074036666436) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2105567) (lf 8707773037675025088580) (lf 2105567) (lf 2105567))) (node (node (lf 1155085) (lf 1080977171206242382) (lf 1155085) (lf 1155085)) (node (lf 12416491669) (lf 8855274924974350483510) (lf 12416491669) (lf 12416491669)) (node (lf 7047258181) (lf 7453223273088327909388) (lf 7047258181) (lf 7047258181)) (lf 3162407)) (node (node (lf 1243008891726479364) (lf 1080943083460100112) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1581121) (lf 105012756086796) (lf 1581121) (lf 1581121)) (node (lf 131957302051044) (lf 7231889378995314442276) (lf 131957302051044) (lf 131957302051044)) (lf 3490139)) (node (node (lf 1319067) (lf 783712103512260636) (lf 1319067) (lf 1319067)) (node (lf 7315529797) (lf 860285396503117862) (lf 7315529797) (lf 7315529797)) (node (lf 2007283) (lf 7231952432688632627242) (lf 2007283) (lf 2007283)) (lf 878304191582781456))) (node (node (node (lf 4630814725) (lf 105557613084716) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 864793387331960876) (lf 1433647) (lf 1433647)) (node (lf 68725987057755) (lf 122609640030288) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658034801) (lf 1098999263142838352) (lf 8658034801) (lf 8658034801))) (node (node (lf 1140973575) (lf 79167790186512) (lf 1140973575) (lf 1140973575)) (node (lf 135802102669479) (lf 105559559422016) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443547813) (lf 828739301008605196) (lf 16443547813) (lf 16443547813)) (lf 3162419)) (node (node (lf 10330320810210796666888) (lf 16107044888) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1728707) (lf 1062972117002059788) (lf 1728707) (lf 1728707)) (node (lf 16175194287) (lf 7231925407792333471780) (lf 16175194287) (lf 16175194287)) (lf 3211625)) (node (node (lf 4362346525) (lf 12482723884) (lf 4362346525) (lf 4362346525)) (node (lf 44535523106831) (lf 1098983323579875366) (lf 44535523106831) (lf 44535523106831)) (node (lf 70926621122617) (lf 101160438923312) (lf 70926621122617) (lf 70926621122617)) (lf 13086588952))) (node (node (node (lf 4765048839) (lf 927848737299611694) (lf 4765048839) (lf 4765048839)) (node (lf 62125695688749) (lf 131949449314348) (lf 62125695688749) (lf 62125695688749)) (node (lf 778331) (lf 6272523563778688778248) (lf 778331) (lf 778331)) (lf 3318163)) (node (node (lf 13892968591) (lf 105562780467216) (lf 13892968591) (lf 13892968591)) (node (lf 1531963) (lf 119853210615894) (lf 1531963) (lf 1531963)) (node (lf 15503777959) (lf 8117450174931155845132) (lf 15503777959) (lf 15503777959)) (lf 3473729)) (node (node (lf 12550627475) (lf 864793387331960856) (lf 12550627475) (lf 12550627475)) (node (lf 1908935) (lf 122605479264276) (lf 1908935) (lf 1908935)) (node (lf 111225898279995991998988336) (lf 8117477209723059650596) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3375481)) (node (node (lf 417827) (lf 11677925422) (lf 417827) (lf 417827)) (node (lf 62128917192783) (lf 12818448432) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980599019) (lf 990902974870536240) (lf 16980599019) (lf 16980599019)) (lf 10469531676))) (node (node (node (lf 9731907719) (lf 107214866939962) (lf 9731907719) (lf 9731907719)) (node (lf 16308986035) (lf 8043708253324154880046) (lf 16308986035) (lf 16308986035)) (node (lf 1990885) (lf 74772159791112) (lf 1990885) (lf 1990885)) (lf 3424537)) (node (node (lf 1204243) (lf 6863008529720864587792) (lf 1204243) (lf 1204243)) (node (lf 2072763) (lf 105012487651336) (lf 2072763) (lf 2072763)) (node (lf 16040943819) (lf 6789167512429386874900) (lf 16040943819) (lf 16040943819)) (lf 3408207)) (node (node (lf 10537361549) (lf 119857237147676) (lf 10537361549) (lf 10537361549)) (node (lf 1053962173398212802) (lf 1004411579561197604) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846332147) (lf 1062940778772693030) (lf 16846332147) (lf 16846332147)) (lf 3539327)) (node (node (lf 10847144912192639614982) (lf 119859653066816) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1728709) (lf 1004411580903374904) (lf 1728709) (lf 1728709)) (node (lf 16980599021) (lf 7305793459875714990136) (lf 16980599021) (lf 16980599021)) (lf 360483))))) (node (node (node (node (node (lf 155655) (lf 12215148598) (lf 155655) (lf 155655)) (node (lf 1035923583015338118) (lf 13825212494) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1810629) (lf 1099000916973879352) (lf 1810629) (lf 1810629)) (node (lf 9445872513900345131228) (lf 8707755016679445807160) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 2885804043) (lf 981891934036115520) (lf 2885804043) (lf 2885804043)) (node (lf 12416606373) (lf 981880382318886958) (lf 12416606373) (lf 12416606373)) (node (lf 1892547) (lf 7453367386077380771848) (lf 1892547) (lf 1892547)) (lf 3522845)) (node (node (lf 10134659219) (lf 8855274904083629555728) (lf 10134659219) (lf 10134659219)) (node (lf 2072733) (lf 122604673957896) (lf 2072733) (lf 2072733)) (node (lf 9224444023324234301610) (lf 1044916484390125588) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293523)) (node (node (lf 121506572181645) (lf 819740897712635932) (lf 121506572181645) (lf 121506572181645)) (node (lf 5436432453) (lf 945860936114782244) (lf 5436432453) (lf 5436432453)) (node (lf 16309182643) (lf 891803991053746214) (lf 16309182643) (lf 16309182643)) (lf 107214597963811))) (node (node (node (lf 7158066364012550996100) (lf 1335416) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416811) (lf 819750793317302316) (lf 59926672416811) (lf 59926672416811)) (node (lf 104575551798932480008470554) (lf 1004423676470984774) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2023663) (lf 8707854102468317904964) (lf 2023663) (lf 2023663))) (node (node (lf 3020136461) (lf 138551552344150) (lf 3020136461) (lf 3020136461)) (node (lf 16443023509) (lf 864793389479493690) (lf 16443023509) (lf 16443023509)) (node (lf 7852564549) (lf 9002749775282748817420) (lf 7852564549) (lf 7852564549)) (lf 3375405)) (node (node (lf 1237015) (lf 864776894657298456) (lf 1237015) (lf 1237015)) (node (lf 12953526433) (lf 882810539720867852) (lf 12953526433) (lf 12953526433)) (node (lf 7584211051) (lf 801730896981262372) (lf 7584211051) (lf 7584211051)) (lf 3440993)) (node (node (lf 1269911) (lf 864776896805077020) (lf 1269911) (lf 1269911)) (node (lf 7315628101) (lf 1004410480183771174) (lf 7315628101) (lf 7315628101)) (node (lf 2023543) (lf 8707773023381373927466) (lf 2023543) (lf 2023543)) (lf 981891930814890000))) (node (node (node (lf 11074117765) (lf 119859854393388) (lf 11074117765) (lf 11074117765)) (node (lf 96218744414351) (lf 981890277923356716) (lf 96218744414351) (lf 96218744414351)) (node (lf 8389402717) (lf 990907379560972370) (lf 8389402717) (lf 8389402717)) (lf 8657838145)) (node (node (lf 3154239495) (lf 1080943082922508304) (lf 3154239495) (lf 3154239495)) (node (lf 9076653869361651925158) (lf 1080969471202164800) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7986815079) (lf 1044912086343614476) (lf 7986815079) (lf 7986815079)) (lf 3424567)) (node (node (lf 1946378251) (lf 105557411594264) (lf 1946378251) (lf 1946378251)) (node (lf 1630279) (lf 860278798225293332) (lf 1630279) (lf 1630279)) (node (lf 16040714415) (lf 7453313358275015016484) (lf 16040714415) (lf 16040714415)) (lf 3408241)) (node (node (lf 4362346513) (lf 786476) (lf 4362346513) (lf 4362346513)) (node (lf 100949364644900102929465358) (lf 1004411579963850794) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13872528070710259417144) (lf 891820483057057840) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 107215269134360))) (node (node (node (lf 11208351879) (lf 1080971124630487086) (lf 11208351879) (lf 11208351879)) (node (lf 62126769446957) (lf 7084387489496965791790) (lf 62126769446957) (lf 62126769446957)) (node (lf 12987084341976450695248) (lf 666607514862911496) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3293449)) (node (node (lf 44533509398537) (lf 138548129792016) (lf 44533509398537) (lf 44533509398537)) (node (lf 11585104751532957843482) (lf 122606552866852) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16175145191) (lf 8707773006888699510796) (lf 16175145191) (lf 16175145191)) (lf 3195205)) (node (node (lf 1286173) (lf 1080977167783411736) (lf 1286173) (lf 1286173)) (node (lf 15637979273) (lf 1099000914557960212) (lf 15637979273) (lf 15637979273)) (node (lf 140753663541484) (lf 1098968476817162276) (lf 140753663541484) (lf 140753663541484)) (lf 3219847)) (node (node (lf 1351717) (lf 12214796342) (lf 1351717) (lf 1351717)) (node (lf 7583965201) (lf 129755190755376) (lf 7583965201) (lf 7583965201)) (node (lf 16846250203) (lf 127550328799280) (lf 16846250203) (lf 16846250203)) (lf 878297595318222876)))) (node (node (node (node (lf 1106053) (lf 13087801408) (lf 1106053) (lf 1106053)) (node (lf 32438747504683) (lf 786518) (lf 32438747504683) (lf 32438747504683)) (node (lf 1613973) (lf 1004413780731969604) (lf 1613973) (lf 1613973)) (node (lf 1007727) (lf 1044936275599687736) (lf 1007727) (lf 1007727))) (node (node (lf 10403029131) (lf 107215269593152) (lf 10403029131) (lf 10403029131)) (node (lf 2007219) (lf 1080959575597514798) (lf 2007219) (lf 2007219)) (node (lf 1925283) (lf 990866690986868744) (lf 1925283) (lf 1925283)) (lf 3490079)) (node (node (lf 14161436819) (lf 864770301345923088) (lf 14161436819) (lf 14161436819)) (node (lf 516155) (lf 1062972116733624328) (lf 516155) (lf 516155)) (node (lf 68727060930605) (lf 747687701318516772) (lf 68727060930605) (lf 68727060930605)) (lf 3424599)) (node (node (lf 270351) (lf 85767678689308) (lf 270351) (lf 270351)) (node (lf 6241738821) (lf 1062954526426628132) (lf 6241738821) (lf 6241738821)) (node (lf 68727597867109) (lf 882798990016774186) (lf 68727597867109) (lf 68727597867109)) (lf 107212047581200))) (node (node (node (lf 2483101701) (lf 95668450738220) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 837769590141796396) (lf 26941055082509) (lf 26941055082509)) (node (lf 9224371956933029675210) (lf 1004418179181199434) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1958079) (lf 990900775847329862) (lf 1958079) (lf 1958079))) (node (node (lf 702640716170477700) (lf 131954482479200) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 65424767508531) (lf 927843784262795322) (lf 65424767508531) (lf 65424767508531)) (node (lf 16443580645) (lf 765688905688498188) (lf 16443580645) (lf 16443580645)) (lf 3506477)) (node (node (lf 5838921751) (lf 11677319192) (lf 5838921751) (lf 5838921751)) (node (lf 565315) (lf 122604942393356) (lf 565315) (lf 565315)) (node (lf 7449960527) (lf 909817289648767012) (lf 7449960527) (lf 7449960527)) (lf 3539297)) (node (node (lf 1826967) (lf 981870487116922908) (lf 1826967) (lf 1826967)) (node (lf 12249124504285802479684) (lf 945860936248999974) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 8121147447) (lf 882803388063301680) (lf 8121147447) (lf 8121147447)) (lf 1080971122617221136))) (node (node (node (lf 7231862348606289805445) (lf 10939727916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 855780147877691534) (lf 1135012667535654956) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16980353243) (lf 1044957723861254236) (lf 16980353243) (lf 16980353243)) (lf 141304157569216)) (node (node (lf 9731956871) (lf 6715317483540607893520) (lf 9731956871) (lf 9731956871)) (node (lf 1515577) (lf 1135012667536113728) (lf 1515577) (lf 1515577)) (node (lf 16040927463) (lf 7231952416195958210572) (lf 16040927463) (lf 16040927463)) (lf 3391803)) (node (node (lf 6107127827) (lf 8053424152) (lf 6107127827) (lf 6107127827)) (node (lf 12027736550504384708614) (lf 122605479002132) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129722695761) (lf 9002839860469435924516) (lf 62129722695761) (lf 62129722695761)) (lf 3539313)) (node (node (lf 12953329821) (lf 100067235512366) (lf 12953329821) (lf 12953329821)) (node (lf 999912930287337614) (lf 105015306240048) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8389615723) (lf 1044942872669356080) (lf 8389615723) (lf 8389615723)) (lf 119859854393368))) (node (node (node (lf 13356032135) (lf 878307492667850806) (lf 13356032135) (lf 13356032135)) (node (lf 11216124835161333678096) (lf 837765196256067630) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12987084341976450596896) (lf 8707601867903835865096) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3490065)) (node (node (lf 88520417976457) (lf 79171280011280) (lf 88520417976457) (lf 88520417976457)) (node (lf 16845856939) (lf 14965932095) (lf 16845856939) (lf 16845856939)) (node (lf 7315742795) (lf 8707854071681992327180) (lf 7315742795) (lf 7315742795)) (lf 3162439)) (node (node (lf 10477894764999764770828) (lf 10469343260) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 6107553867) (lf 1004396186398179364) (lf 6107553867) (lf 6107553867)) (node (lf 7852679251) (lf 9003074047650059616292) (lf 7852679251) (lf 7852679251)) (lf 3506557)) (node (node (lf 1315106069256880132) (lf 119859250413626) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 50033618214931) (lf 1004411580500721714) (lf 50033618214931) (lf 50033618214931)) (node (lf 2072701) (lf 1062970465587003440) (lf 2072701) (lf 2072701)) (lf 927848736091652124)))) (node (node (node (node (lf 1597573) (lf 14631329882) (lf 1597573) (lf 1597573)) (node (lf 129205167055019) (lf 131956025983066) (lf 129205167055019) (lf 129205167055019)) (node (lf 65426781003847) (lf 1044957722250641476) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105595) (lf 7453376426261984362564) (lf 2105595) (lf 2105595))) (node (node (lf 11476885643) (lf 981897981551394894) (lf 11476885643) (lf 11476885643)) (node (lf 1515685) (lf 9298239972726016966702) (lf 1515685) (lf 1515685)) (node (lf 1876069) (lf 6272631652368769122316) (lf 1876069) (lf 1876069)) (lf 3260709)) (node (node (lf 15944596496389) (lf 1080943082923016208) (lf 15944596496389) (lf 15944596496389)) (node (lf 1564859) (lf 1004392886252634124) (lf 1564859) (lf 1564859)) (node (lf 139104396091621) (lf 765702099828031524) (lf 139104396091621) (lf 139104396091621)) (lf 3359067)) (node (node (lf 516119) (lf 6715398554930970476572) (lf 516119) (lf 516119)) (node (lf 6241738765) (lf 860280998456541222) (lf 6241738765) (lf 6241738765)) (node (lf 1675407239156768868) (lf 990885382684278826) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 878297594512916496))) (node (node (node (lf 4630618117) (lf 102265520603180) (lf 4630618117) (lf 4630618117)) (node (lf 11068262641749675245580) (lf 100062001020972) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 9224371956382669815962) (lf 1044957722653294666) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067569) (lf 990907372917112912) (lf 8658067569) (lf 8658067569))) (node (node (lf 85771571798148) (lf 138551552344184) (lf 85771571798148) (lf 85771571798148)) (node (lf 101717107957927) (lf 8855365002464456196160) (lf 101717107957927) (lf 101717107957927)) (node (lf 15906676933) (lf 8707628891700623392780) (lf 15906676933) (lf 15906676933)) (lf 3211569)) (node (node (lf 13745439023113) (lf 13825064984) (lf 13745439023113) (lf 13745439023113)) (node (lf 1614019) (lf 1044957718492545036) (lf 1614019) (lf 1614019)) (node (lf 16175194347) (lf 1044925280483147812) (lf 16175194347) (lf 16175194347)) (lf 3309923)) (node (node (lf 1318945) (lf 1134992876326617116) (lf 1318945) (lf 1318945)) (node (lf 12249124504285802430476) (lf 1044940128051331110) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 135805928259766) (lf 882806686598234160) (lf 135805928259766) (lf 135805928259766)) (lf 1335320))) (node (node (node (lf 2617368583) (lf 864786796906020910) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959233624260750) (lf 1080983764853276716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138553297944732) (lf 1062977070374420584) (lf 138553297944732) (lf 138553297944732)) (lf 3219847)) (node (node (lf 13892706443) (lf 95667175669776) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023577) (lf 113257751511118) (lf 66524816023577) (lf 66524816023577)) (node (lf 16040911015) (lf 8707691942095406694412) (lf 16040911015) (lf 16040911015)) (lf 3375425)) (node (node (lf 10537361547) (lf 95663283355672) (lf 10537361547) (lf 10537361547)) (node (lf 1630405) (lf 1004410478975811604) (lf 1630405) (lf 1630405)) (node (lf 62129454063665) (lf 8560172045895129923620) (lf 62129454063665) (lf 62129454063665)) (lf 3309941)) (node (node (lf 303139) (lf 11677646894) (lf 303139) (lf 303139)) (node (lf 6510223439) (lf 122608834625584) (lf 6510223439) (lf 6510223439)) (node (lf 8255266907) (lf 990900775847247920) (lf 8255266907) (lf 8255266907)) (lf 138551552344088))) (node (node (node (lf 13745036271621) (lf 878307492936286266) (lf 13745036271621) (lf 13745036271621)) (node (lf 12550856883) (lf 8855301942174068244526) (lf 12550856883) (lf 12550856883)) (node (lf 106994141370981130044981282) (lf 828737101985349640) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293461)) (node (node (lf 87970662170764) (lf 7084333429808762830864) (lf 87970662170764) (lf 87970662170764)) (node (lf 12953542813) (lf 1004392885984198664) (lf 12953542813) (lf 12953542813)) (node (lf 16846266603) (lf 7231862348601457147924) (lf 16846266603) (lf 16846266603)) (lf 3391821)) (node (node (lf 10478164980977407000588) (lf 105563585773596) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 50033081278475) (lf 860288694903832612) (lf 50033081278475) (lf 50033081278475)) (node (lf 8255332403) (lf 909818389160394790) (lf 8255332403) (lf 8255332403)) (lf 3408255)) (node (node (lf 56628540203047) (lf 138550948364346) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698569875) (lf 1062972119552196658) (lf 14698569875) (lf 14698569875)) (node (lf 14020102025499227619420) (lf 1099008059235991600) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 1080971123422527516)))) (node (node (node (node (lf 1597575) (lf 1597536) (lf 1597575) (lf 1597575)) (node (lf 1053944578863022218) (lf 16912449632) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1794139) (lf 1099000917779185732) (lf 1794139) (lf 1794139)) (node (lf 2105535) (lf 990899676335702084) (lf 2105535) (lf 2105535))) (node (node (lf 24740957921293) (lf 113262784872526) (lf 24740957921293) (lf 24740957921293)) (node (lf 16443187365) (lf 8043645207327418089526) (lf 16443187365) (lf 16443187365)) (node (lf 7047258149) (lf 738667310071709708) (lf 7047258149) (lf 7047258149)) (lf 3211559)) (node (node (lf 10537312403) (lf 9298239956233342550032) (lf 10537312403) (lf 10537312403)) (node (lf 11806208975238511067168) (lf 122604942131212) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 138554573168874) (lf 765702101975515172) (lf 138554573168874) (lf 138554573168874)) (lf 3539291)) (node (node (lf 1319063) (lf 8855220867485170778140) (lf 1319063) (lf 1319063)) (node (lf 5436383245) (lf 1004400584578973734) (lf 5436383245) (lf 5436383245)) (node (lf 16980549861) (lf 828755795293700138) (lf 16980549861) (lf 16980549861)) (lf 878307490117713936))) (node (node (node (lf 9463472261) (lf 107215269134380) (lf 9463472261) (lf 9463472261)) (node (lf 26941189349415) (lf 102261024309292) (lf 26941189349415) (lf 26941189349415)) (node (lf 53332555816989) (lf 122610311200848) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034785) (lf 1062977062656868432) (lf 8658034785) (lf 8658034785))) (node (node (lf 3154255887) (lf 837748699420622864) (lf 3154255887) (lf 3154255887)) (node (lf 135802102669463) (lf 1135012667535835200) (lf 135802102669463) (lf 135802102669463)) (node (lf 15369543845) (lf 882782497342357516) (lf 15369543845) (lf 15369543845)) (lf 3195187)) (node (node (lf 10330428900450345598996) (lf 983064) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1613893) (lf 1098983321835044876) (lf 1613893) (lf 1613893)) (node (lf 16040943823) (lf 801730898994544676) (lf 16040943823) (lf 16040943823)) (lf 3260777)) (node (node (lf 6509830173) (lf 12885426220) (lf 6509830173) (lf 6509830173)) (node (lf 61028197556295) (lf 1099000915765919782) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528306077753) (lf 990893079265738800) (lf 66528306077753) (lf 66528306077753)) (lf 95668450738200))) (node (node (node (lf 9597689991) (lf 981891932828155950) (lf 9597689991) (lf 9597689991)) (node (lf 35737416622097) (lf 1135039055815114796) (lf 35737416622097) (lf 35737416622097)) (node (lf 778327) (lf 630578717843881992) (lf 778327) (lf 778327)) (lf 3326211)) (node (node (lf 1187857) (lf 113259361976336) (lf 1187857) (lf 1187857)) (node (lf 32439015923739) (lf 1080983764853325914) (lf 32439015923739) (lf 32439015923739)) (node (lf 1908841) (lf 8560172032700990390284) (lf 1908841) (lf 1908841)) (lf 3506497)) (node (node (lf 14698111123) (lf 105559559241752) (lf 14698111123) (lf 14698111123)) (node (lf 1630345) (lf 1004418175557320724) (lf 1630345) (lf 1630345)) (node (lf 132507192107241) (lf 8707773020082839044132) (lf 132507192107241) (lf 132507192107241)) (lf 3424633)) (node (node (lf 1351843) (lf 138550143057966) (lf 1351843) (lf 1351843)) (node (lf 53331750412305) (lf 115461539381296) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980599003) (lf 1044946171204288560) (lf 16980599003) (lf 16980599003)) (lf 13087506460))) (node (node (node (lf 9731907717) (lf 1135014320964337722) (lf 9731907717) (lf 9731907717)) (node (lf 102816619585683) (lf 927837187193028654) (lf 102816619585683) (lf 102816619585683)) (node (lf 1876163) (lf 1062924286098276360) (lf 1876163) (lf 1876163)) (lf 3490073)) (node (node (lf 1812111379) (lf 7600878292670588829712) (lf 1812111379) (lf 1812111379)) (node (lf 16980074653) (lf 1004410478170505224) (lf 16980074653) (lf 16980074653)) (node (lf 16040943787) (lf 8707628896098669903892) (lf 16040943787) (lf 16040943787)) (lf 3457359)) (node (node (lf 14832345243) (lf 10469769244) (lf 14832345243) (lf 14832345243)) (node (lf 981897982089117834) (lf 909832139095752740) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577880275) (lf 7231952430489609371686) (lf 16577880275) (lf 16577880275)) (lf 107212047671312)) (node (node (lf 100617059360903) (lf 12885688384) (lf 100617059360903) (lf 100617059360903)) (node (lf 2007251) (lf 105015709139000) (lf 2007251) (lf 2007251)) (node (lf 17249050861) (lf 7453367412465659838520) (lf 17249050861) (lf 17249050861)) (lf 1335340))))))
set_option maxRecDepth 524288 in
private def p24869 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cd423b47338e6611da398c73108ed1a4639c84768d1f1cdc23b419b8d1e066a346c69103351a26346819a8cbf1a240cd400d8cbe003232dc65b0019195632a800c8ca3194400642e5861e0b92173c30f05cd10a622e84288837117c20d441d88be10721e2c46107890f2623083c887e70cd41f94f2588b611aa233c45b08cd11a622d84689e07118c7814efb83963bea730c4631cc13b660f08ed89dc7078c7714ebf83923afa045c4f301153b0e0e88ec29d530cec7544eb58b0e3ad2750c33b1d4107c625281f09d470cec7514e8b86623a2a74fc4631d3d399e18d8e669ca3114c72842518636094212bc31b04ad0f5623283d48433078c10c421d83c6087210dc1e3043510be231842e870b0cec1c2437f86760dfa1bec33b06f90f3e23283ce879b11941e643d388ca0f4a163c319058d0b2e18c82ca859b0c6416642f3862e0bca104c1e1041108160f0820484170784105421f83c6087a1fcc33d07f1080e0f08202858b0c6416242c986320b22141c1e5050508860f1822086ab0ce41aa438186760e021c1c33b070510de23184368867118c219443188c610c221ac46308693c0619c8f009e4712e47554ed183c63b422b5c1e10ad53c8629e85689d7709cc75d811c9e3f03e478ec067040d3c6e09f8f198e4e19f63b0867c84a7080c10484d704a53c5e12780d901a20202345c68b03353c5601d83409e27047476383409e23040c77447138d921cb438946c78ec21b1a787c53d0ac53c362c98f0b86821bac3ab4f0982023ba2783c6770ead3c1628a851709293c0e0b18e60849b18c412681b49e0301bc26e83549dff036406a802686830cbc1a04efd802e11fc05b4efb88b6191c2354ef9863603447334ef7837a3bd60a481729de706fc39781730d0f1b8c3434ee783963b9a237c45b08dd3bc629c853709293bbe393875f8ec21d7a498ceef126a0b4c4984eef85ae0b544f047b98f720b5c4074eed89a613aa775c0410101013625f804c9dd30cbc01d811b1d8e0d0276fcedf127d3a4e3248e931dae1252773c45b0c8e11ac772ce9b06453b8e19d850509293b86021806301013b7e50182d113cd3b7600b801f01013b6e76b8ed980c6082276bc4db09ae18c2139c1dd04e53a4e3248e929dab132402a84e500f61d063a086678e42199a769c1e109a60812768c5050136087a12ac31b04a93b3624e84e49d9715142a0849499df3b2c7668cdd072233ba766cecb1d9a0e3c6704ecf893a0d02766c3951d97339c67283a719b13b261d1839f071a386a630cc6118ee038c65e4c6181ca039c6304213872e0e4c713408b83b6022c10946eb8e421baa33bc7210ced3b1e37686798daa19e2026c04d016d366e26e8d9a9d8b18dc2e8850d088217e42ae876b0eda1d1a761c0d101ed3b0631d83209d7f116c32183e908d9084625284f103b6020c0f882111d7b1a943494d539a56154c6a94ebb8d7a19ca75cc33908ca0d5275bc08b04211af63b286bc81f714442868a5a81eb03ec0d080f49c5b3adc25484a51c593ade6ac84a11ab53ad608783f885670c441594eb38cc61b9a758c4b3016d3abe19c806901ba0d52756c4b31d57011c05b4ea981260dfa358c7750d611a0e39285dd8eda1a0a2edc5dd0bb612520f9c1d101a203e205bc1df03e502ce0598011016d081e0f082069d47024c1c04d9b83c2366a719cde90722376a645cc8b1c463a8c70c4c8b99160e4c1c88cec991738cc1d58ce299133224648839119150cae18a832a9d4f0ce40e880f900d2034c1aa4ea5829610aa751c3990722336a1e8c46501ba0f42750c09307053a7e2f183f508653a7625684f90a393a6e36f872b8e5a1caa74cc1d101f13a5e0228107004d3a5618b85e91d2714dc3184e9181a207440784e8f82020472746c49f03dd3a2e266805d069d3a2603c86950cc71d9c3314e878a7a159a742c1d70d2607ba2f0c5e10c613a0e32486069d03088c0f64e7f8be216520f8c1d7006a08d40f84e7d85da06d273dc18101de02b232cc6590eaa165273cc5610abe18c273bc103023939d625481f09ce706fc0cd846b0d121dd43914e71823a39be34b86758e8a19d2736c12d0b5a05042e38e6b8cfe1cb43b14e698342067c12a86270595399e29e82549ccb0c4409585af056a171c36287750eb939862ef843298cb3984118822f18c9398662d823318dd197604880ac8caf0cec32b456b89a60aec03582088acb159430d856a8caf141404d83808213126c33186670cae19743a987410b2611d42724003800a000c73041078212041c0da4e5f8d7a1d943a8469d9cbe1a721e8c54707a1398e18d82529cc315c413946f588ca0f42377c7210de9194e32986ee9cbf1d9439d46a58eca1a92382c6590e093976264834c8e7b1394378c6570e791afe32b86f08d3f1a7c3b386be9cb71d9c34f4e59896612fc25c8e28849f0c6c1274cf799ee0a646a14e578eca1a7272ac4cb09c919b639485238e9619b228fc52308f6147a729c1330262009a728c5df02b610ca727c51301460ed2726c567095a15a26cdc06f04111da636687750ed10c8e1868322996f326465782351b353266118822f044632da116cc991a7208b468b4e4b9ade34ec1198ca69c93155c2a98e1483db075c0f64e479c8e22343cf826310b1391e723886704be1eba723c26104d61e5a722c1cb0641) (q (ReplayFast.packedGroup 6 0x409e0a481bf1f52174c739502585aa04ac2d782b4a047408c11a82331a6d408e6638231194540868108cbd0462326a810c235046634a280fcd6b1be608bc6784ae581f6144c5724fdd8ba23f7280ec5d11ed9406e0e28140a03316b42e14a35825604b451a50178256403a70dccef0426386c1d58e34a02b174c7b7501393e6288c7d389809367111c224843b1365404649180a71259403e31f8f19838a3c6256bc2d904a6246e00780190169245656b891b07ae245256bc3e507b62b5a7e7c31702b206d256dc0db0a763f3a48ed00f15c624741ef8adaa01f403c1f483e115ad403e48d83dd122940362a380dd07a5402e1148b709fd304bc7f44f77841e3dda804c091048b13ec10e418f8a5a083c11c86a70d5a1ac436e8245031e3d627f0c21d012a024407b4f758bb23dd2173c2e71fc205d273dc44d0a1a18dc0df83e31f5239ec7b64fc5837618dc0508fc4a00f03040dd83df200b3ea4801c66d01d519c632181c90ce1400606c81ff04a9018622d812d00c211ba7ffc05303f93fae2a38fea9ffb06b416645038a06087a7fdc1bf07c63ea27fcc5d10bf13fde1e386ff8dfe1ca27fac26913953fce7928edf0bed3fc636586149edb18e47b64fef9dfe09527f6c33d067610c27f5c0dd04a93fa62d882b29fcf0f447688f2c9fcb057c0da4fe3886a06a437a47718ee205d27f0c6850da11ace36786b29ef705242e98f7b02e939ee394860f1cf53f7e674822f1ac13f760a584289fb706a421a4f2d81ba3cb27ecc3690ad13f5e76f8f249fab06a407c4f4783963d1a7e9ce331b953df610e82190a0a3df27e8c70f0e4d3f3e1a983d29f9b1c643924fcb864605d47e4c6850dbd3f1e06080ea9f273e4c1a046718a5603043384fc58a1a3eb27e1c567012214dc10e4fc18e161c8c237415782aa055c0134fbf8e321bf27cfc63b1f3d3ef66628cbf071e33027ddc36f1f7314d41e345818b0218c27dbc53504893ed62728fb38de21a527d8cfb107520e5c6e44fb19b9a0e4c6ee4faf8ca21a4c0f64fad817e14b43384fab8a461ca42344fa9889618e42364fa78292174c1734fa589f6086a659c22f19653e8e32685689f431d5436c4f9f838e09940518f569f3b1cdc387841c9e3311bc78c81409f37190c7938ebe9eff19147bf4f99849e09542a0821e9f2f05247cac1750bba1c942344f938d361bb27c8c6b10cd53e3e2ec836f08553cc61908f3102813e3672982ca9f17032c1e44f898bd610da7c3c149089606fc39285dd014205d27c2cc9f1966088c6614f83808a02ba7abc3231eae03aa140c5e505013e0606780f88503057414082f29eff3d743a7855c9ebf143431b844d029617441b785f91ebe10aa7bec16508693dee2fc87718d0e1dc27bcc0d301f13dde0a985d905cd3dd60a9842a9ee7018c1034d71845635c27b8c0d307a615a41b0c36101f13dbe31c84470a263db6793846c9ed7134c1034f69825a05027b3c15b08693d960d480f29ec7052c2228f618ba210aa7afc6d50edd3d360df8f4c9e673ccc2ae4f5d837a3d627a8cf511eb71b7c395846e9eb319141914f578cde1b7a7aac0d11cc53d4e35686dc9ea3191c1914f4f8b3e181a7a6cebf1e971a0c0ba4f4981a23cba7a3c64706463a6c2364f458032087a7a1c14902e93d066e6839f19893cfe01f8f3d812602d279dc39d197d3ce60ba868308d93cde34281749e6b177c21a474f8dc21d3a11dc0a70a2208ea799c74d08dd3cc633f86de8e9b1cac3a64f2f8a7a398a796c5471cc53cae33c86909e5317442144f278bf23b7e3aa872480c3197c391405f80be01840da468f8cb61a3a76dc4ad09d53b3e0cd87388ce303ac2ae86710e9d3b0629d83d29d6f00640404ea5894e3c32749c74508ed3a3e2e8845c9d1b34ac2538d3a9d0318e473fc44b1e4939ee3a4855c9ceb14f41284e7385ce39a6369872e9ccb1d542fd4e5d8bee12842fc4e4583c23a4a126c31b049920a622d8e7284a7078412947b983c23b6a235c63f08d51df62508e7e8ef70b5473242138732084a3bcc0311d9d1dde3dc88288eeb24c476f476d861a3b02108c23504211dae2798eb68ecf19342b3445d88ba3a923b2c1a31cd11d861988e5c8eb700e473a474b83ae3a32396c03f1cf51c8601d8e8e8e3b127c74041e983ae07a2192c30d06490916189824488db116c236434f86620d3a15ac311056907f60ec81fc83f307640fc41fb83b207ea171c30f05c507be0eb81ee83d7075c0f5427583ba09d2371c30d1c890c861868320863f0c3418f43f1866a0fc21a6c3310699109e22e84268857117421543c788c20f1a212c45d08491a36371868c8dc31b8c37046d38dc61b4a365c6e30d9519c6371867083371cb40cd46858e5a1a1237cc72d0df11c0639687008dab1cb438e466f8e5a19ba33fc72d0cfd003636a800c8d371b5434d46698daa19a2361c6d50d85196e390865a8e0f1c8438347498e961d2237fc74b0dfd1ab63a586ac8e1f1d8438747558eda1daa38cc76d0e311bde3b686f68d9f1db436746a98eda1aa239ac7750e69197e3ba865e8e2f1dd438b470b8eea1c2a37dc7750df51b363ba86cc8d8b1dd436247458e8a1d5235cc75b0d711ade3b386b68e631d9439846518eca1942381c7650e0518563be86148ee71ddc30a47398ef6185239bc7790c291cd63b9861488ef) (ReplayFast.packedGroup 6 0x1e2379c03d1231196632c86f2972f00c437686e70cd21bc403d82d51d992da616a82d714612d862418520968f26e412f89be966718bc30f85689633120c28c420b89c6152c28e41eb830e07ac1054b0b88f2120c28e4b03862e0c64085828295d739ac09f420b841641541b54aab854a2e4a550c4f91d45255601e895503dd257602a807a92ab1a54378905e8a17142c39849199f2607ba489c055027601ea449c6eb068120f6017874a8b233ecc27141eb830e07ac2c84681893e3ed43a5459186320c543ba82db17fd13be23080cb03350d4e0808e6e85c3196c34c41eb83d60d4c170862503560ff4203843286a7103c0f5840706a60e241b18365160630d431781b10c3e068c2b480f917b2039c2ab840592320f5c489420b86320c6c26e806f04150d4e6188b6107160e346288b331e462e2c1b1835302060404623810f17e50d4e18c8315189a4154585830b05b63012185c039027639ba170c31906360df41bf84830032082a0f5c62f03620c6418d83d306a20d4c10541e989f23a820c3c625035607a45a38187176607ac5d28bad07420e8c1c48bb916322eac04984f9070610142194221803202ba0f5c18717660e6c5d6418783d62e945d681e9168e0e7c1c38b19175601140c38f3c83d707a42098b4683d30b844ae8b69007207a434986990d2e1af433b8745023a046c1858221177a13bc17081e90d261af434b874512ba2da401c86990cee047408d830b04422ef40f5829b051e2e845ce82d104e508860f581bd044216542c9863b05ae0c845d086db050a1b1c5ce902504e50c2e4ae8b690956127c5d28363176d0abe0c48308846b1a6434b86770e8a16420f4c95d16d208d40f441eb92ba2da40f58bb7093e08d4340803905c207b434c8677055e2ecc41e8bbd023a1134185483d92ba2da40f58bb7093e08d4340803903da1a5c3a286990cee0b841108591823a16542f78590855f25745b481eb176e127c11a8681007207b434c86eb080e0aba340cb4705321a023acc6c90cfe04fa340c2a503d62edc5d08315177a16fc501423592ba08d45b441eb92ba2da40f58235846a2e622dec13b12a908d64ae8b6915f241b411a459182ce0c5c18a830883d725745b4905903d514ce183898a861719dc4ae8b6900720b8408e811b0372075c575831706160c6418d83150b462b3c4498aad154229ec812814902561b240cd80c70186196a277c28f173a15e41ff8bae844315c41108b9c85c3040c0808baf173a043e18b8319021e161c14142df89f214620f5c95d16d207ac01c81ed0d321bac1b182af86822e92110c317063215b42b78283021e2eba0f5cb4715562ee40f584ef163107ae5a38aab177208841468b9d054a2ef42b8895d16d212a414c8ba115d6189418b861f06160c6418d8315013a061457c8309172e17bc303822b087228a441e8a3d1462262c17082df055e05dc34081eb0b221d6434d836303da00f45d241eb8952075c2de873503d614cc81b4aab92ba2da4555906d17332e5c1118b9895572aac1528bbd12ba2da425481ed0d2e1d141468b9d0ae20c5c18a85950bde04941844aab92ba415c5b4422189e208845cb44ef875a13bc5d9495d9556011c758895d05422d1a4aec2a312ba2edc5de849b177a0a5c5d0804d174a00ec835828b173925765db8297174218bc30f831517320a8c5d68569177a155c2df8acc92ab0c5c18d831512ba2554107894695f30c5c18d906895570a5c5d0831706360c5458c82a3177a41cc8378af9176e16fc5558a79041e2e5c8368bb904662e6257cd06f05422d1c14b8ba1062a3ac40218af9027624d2839d07320df2c641508b4700660a8c5de828b173a0a5c5d0906f20d541ce18a89bea0e341ac4df506f85462ef4253804d174928ee52682d1147541b618b831b1f4941ae2b8810120d609cc36086bd0cee1d4408d82d70b2541ae16982d11e0f046c783859289df0eac2098ba484430c5c18d84ed09de088404d8baaa0d3024410c4e6f823639bc3a550678992419602a834ea0c700e408d90619cde07ba82fc4c91d99415e01e9056a0bb07b42c9905b8e8a1a5a11acbb9046a2c6282cc4ab20af0d8c5d247138e26107282ac3190636080e0318202a0a70c3c2e98734a0a31b1436b4f578c8a071c1358f568b0b078c0f082508b0316142c045f98ba617e20f4c03903d1413e05081bb02e941362cc859f1d953ee60658fb888ef1c1423b504b8b5a04b420e50498e561b54236818d08553fde0e480c11fee11ba823c5ad025a18fc0e2813f0cf619fc3858763083a171c1a3904589be0daa821c1650bd610ca7f9c6391fe5410606680cf004d0b960a485d305c940fe21d836f07ae38c27e3c1c907be3f1a15ac5b1025e0ad2800c20f1f4d2b5e0e8831501a23b0c8008e63049e186c195830115ad40f62258174a07704b42d6841a8ee71b3c3b95039860202d281bc69b0d2140d62258f7aa06712ac1a050319dbe17ea816c5d31ed939a67348f24a0030c04800502b88de4094365c6cb0e5d40060e880d11d860244816824903c640ac16c90010656186417a821f091a40bc01f81f2a05f394c0138279059140b617a8f98a0573b0c04880d105ea3e6410f84830412003c05a4e978122078c74b4ae595ca03ec52c5029837e052c21f8f4b9e963c9280bc2d5202d39ce2e981491ce5))) (q (ReplayFast.packedGroup 6 0x15bc2b88b5f165a2d4214ec413053a2eec23184651d522d6c58f8b65080e0e445ab4b1f8312118c75d441388162eea14ecbbb0d0e2c4c14e8b2508262cf4214862d0c3a2c7c2b18551054e2d042df8a2088272cac2098b2897770a845dd868708c611945898b6516c63aa41ca8b5a97771a1c1508f2316251a1e60b8beb17761a1c5fb840717992fde5dd8687075a2d8a5e6c3ab16ad1a1e5dd840f179918563438614979b0eac1d28c10977710a45b28bbb093a103c60d4bbb8852305c5b28eb3189639c45e68bbb08c611941be84ed081e306c01b8bf70dca0d025fbc1db17ed2eee23284cb09922eea5fbc3350e6215e42b78bf7052a31621a6c3b90699305e60b840b18813ef6265805303f53ede24f81ec977730a47808bba9f6b13ec10f4fb1899613245b5cb6b1e022df2620cc1716b6101c1c98b56982f310460b4b4988ca132c2648b491e022d62620cc41072e0e8c6164fa188ca132c2648c2b974e3c046044bbf88ca2efc7808c2a9663118c5984c419866103c6204f65845e2f8a627cbb51e02309a620c393182930de1178bd48e9b1d342ae4c1796c60e5c5ad4bf3896a18045b64b3788c61194754434d80ba13341a644298852305c5f98c37070e3102214cc41189e2cdc1c683a50851313e23184651d5230dc1c48407189d315e0e2863f1e4a1c7e77785c68e3739dc369c595082f059c20b442998ae30da006c5710cf2129c1978721020216542c981b902962e3c13a8273088a10a4095871b0e3e1b1c369868d204a00347d34add88b2118c2328add15a204bc81d8e5b0e1e1a22789c5710b293ae609681c50c723c6c792406580ca3ae2766c0530ca12d8623c8b609d77181422b4eb388c611941bf837d0042122c1fc4e7188c6119404d85050709315e5f58c56882f17bc22b43bf8832105c1e083bf1d9d39ae1f189669cb7031406486509cab1d7c2e34c4d9f4217d2623c4631659307614d8606980b032c7db4bf98c5a18742b44bf388c611947548beb166e0eac62b4b9d89161482598c10d07f11cfe3a2873e96572cac59b4b2388c603f4081810116622c8c2c383f8965b0cf475a4b2b97e6127459686ed0dce1a6c3788b9d17f22c9414b8b2a97f316fc5a082a3165707bc58b4b1b96563c0458d4bf3807a00ec58b82a116252cb65f58b2d166a102c1a0803b16252fae2318465175b13e41be4b9d893a119482f8b2b1e02395458d4b2d871e0ea459645fb8c7217ea001c4a70ea21d5c35e86eb00060d025c9cfb11f792e3e2bb85d304e92e2e22385c31dde3c922f0c6490bc12e1e0ce8f6497070b7410f4b7f80ba07ea449c4d311252dde73881f096e718145b64b718bbe10ba5b6c4fb0a412d5617e821e968713e41c04b158a0a0e0a581c4c900aa0d32555c4c91759224e15b82088d73132427246a19cb61952136c1fb04da1ae4350477d804202d20fcc1f900ae1a7e11a84ab1cd508d6255803d1f2507e602b8283030e2fac5938b5503f20ab45fc8101053630742b8823483f300e40808187112607e2239c4a90ae207bc13986bd0d2507e63be869303de11cc23882730d3e07e23bece570d7a1df2449caf917e508d601c84a904691c1e0de8fca846b08d40f74705a0c20472361c4ab007a07b2348c4ef0e7110b657c8bc4820b13e4290408784ea1b0c348405785062de40828b7716e60c5c18a829905362d0c5c98101007615c404387570cee04740b380570611021e253803b062e0c542ca85ef0612059c7894057972615c4253803b0bde3c2c2ca400d83b2021c02b800c820b2dcc0c382ad020a11cc25184a7171e2e4c18b83150c020c2415281671686040401d8eba820b2dcc3828b43085a04142008b86885b2d0c58a8b831556061c156857104e61b0435e87070ea2224c1cd839d070e0fcc5c58b8f16fe2e1c21681e891271654220840b17151c1658a8b73007604040c382ad16e21c140b3811d15f219cc5b68e570d7a08fc3bec1f908ea09ca382c113059e0c5c18a82a90b460c22157c27311261b02141cc0505160a0c1478b9285073014087828b170e15bc6238b1516f22e745818b43062e0c64141801301fa008401d8705055e2e3c0f4841f07e61c2433c811d02ce02d2157cc05021e0a2c5c3856f188e2c545bc8b9d16062d0c18b8c4d0b2a17bc18a877d055d1c165c3856f189a165401d8625035610dc38286e906811c162f7803b0cea1c1408e83f302ce111422b8b8a989b00ec7854b9d821e2e1c2b7848b08fa3acc5c78b9d1d9a16543a8870307e6107c7508b7f084231345c54ecd891611f42f785209d673acc5cecb9d051a2d0a759c48b021e2e1c2b78eb30eae16542f78ecc9d6715bc7594ecd862e0c542f882af855e2e2a759c70707e6107c1c88ea116fd39be09d8ee8988f301462384a705162de2623cc05051e0a2c5c94c05988e12ac2548c049cd700f40f74c51803202c2623c6f3188d31363028520988f2c9c5e9818706362be45e28223047e26e261ac5bf0b2530c601e8f930e9530161478c1c97e72f1411f8bd2977b132402a84e300f20f841a64bad80aa2eb25dcc4c9176f153c2714bb380f21d042714baf8aae138a5d6c3b906992eae12d826514ed2e9626484e283d7040c73b8595088a0fca0c3c18706320c6c76981ea9743061405a4b9d8202040c5b9810f170d2e6601883411d66) (q (ReplayFast.packedGroup 6 0x361a5afc0e501ce316a5adc25b0ffd2d2640682590ffd2cc600a80171de12cae0248f3c963715444e44b01899e13443184afb88963e6a159c5af05652bb6048808d1cc52ba623686ff07912b76321850d20623fea48cc15b0865244e31386230b123bc23e6c1a7033e062a3e5c4f5095a1252034c06903691dae0e680cf03691d7626581fa8eb7119406981b48e3b070c09f471b83c20ce426e85da8e2710fc79247058f961f3424a46f38a7e12522ddc263017e0fa48018ebe8a9b143c31b855c898f099c7ae448981820f8429583c88827024410f43ff8c36188c303438588c63f921b8c14b06a505ce0df817286a706fc0ba4335837a3d0a185c63f20310ad619886530e620dc4581429f8ae209ca14ac63f038a3f0481d428980721c12143d0190e161d720b6c63f205105ae0eb875b1d7a1daa085c3e307b2281a020c02d12250036006849b177e12742dd400d80822d9426f828906160a74006813b15f5003600683fd052a0cdc0b58bbf0216137c144830b053a0e140208b65005a046c33986770d7a1c0c3ab83f10b2616fc5ad8287082609cc09782b482d71034006c16b052a0ffc0b5829508ca05b478084c7065e01045b287790dd21d1437686e509be0a24185829d005a00341fd8bb482d7131c0208b6509be0a24185829d070a0a7c0b58412853f0a24185829307d605b419c84c7065e01045b287790dd21d14376867909be0a24185829d005a044c2318bbf082a042c38d416d898e0cbc0208b650ef21ba43a286ed0dca137c144830b053a0e14016829f001a309c1fd829502d6104c774804116ca137c144830b053a04ec1438b5a82d70cbc3bc86e50e061af47378ee9026e0ad2006cbbf0cf21af4263832f070a044c574845908c610e420a833d07d63ad4085841303ba1c847868ee90b2a09cc0b5816d001a112c56e429f898e01045b284df05120c2c14e833502760a7c5ad4335870a3ba2185c46516d50a260208b65005e127c0f78489052a0a245df856f06160cd40208b65005e127c574810908b2137c34986990d2e1a5438186770dd61d14378877909c61394263854d0b72103c576820a8513137c144871c861711945eb8f0117350a261c28489052a01045b2802f093e0c2c144841306a607bc09b86930d7a1c0c15a428980822d941c2830b05122d6a2ddc40d098d122624483ff177d1226231833d1d6a104c379804116ca20f434b8745005e0e1423986950de21a4c35e8571093e2ba4084845908ca164c2ca8353091216ec2dc9025171e3c043638bd70e6e153427146f389be100410544c788ca30aa15ac57904e60fc415a85b10e250e160818101070a0a542c3841289132ea40208b65005e127c0f786990dd60d041ab8ba680830d7c611835f00820a8c5be8bd70212137c152820b0072131a1c2c46301fa040c1fc829480cb06147c1404180ca121c5df810b06be0102085c4630ade15c414a8eb5082501065958b7d03ae2ea40318bbf093601942448487090a120c08484df16021bcc343820b163601045988385052a308419a873109e62f1c048802701fa042c48c84128de72cac3798b7c96031a4c24d81ef007a2c02595c06508f2010c05b4afb852e2d6a032c06515f62c061b28c0895f7019457d8b1b07260eac6108beb18512bee032846308ca3aa45d18c20923339c4610833301221af40ee873104ea13b45c146f3807204246118bd7098f127c5af8fb303dd104e23284128213132426584df0de63e841b28b65021211c6207820a821313242658919177e1bcc7d08ae9098e1314238847508b200b40848b2b03de1a4c34c86970e0619dc3a28aed07fa0a52576c10307e2046c1f985930b2a04b42dd85d11f392466379840d1f411bce379803b12322cac084c29702112ba62328aed1e022ba248cc47112311bce23884df053a1bcc59544c3a0b607ba209cbef1e022e7a084c4cb09922d6c2618c4715f62d94084802d052a040c5d7429588ca2ec47808c248213042426184df0529042626f81090826082a084c4cb09922d6c5df85bf15f62d94016813b175e001c084807a95f7132c2648b5b08e211d42098b4915f62c045df85bf06ca3c347d04b018986104c5a48afb08e20d947d08f9315f611c414981ef16552bee01d83651f41130e26584c916b6130c0d786290592104c5a48afb17522eec0168ed916012eee26584c916b6104c5a48afb175206bc31482c909863b642098b490992132c5ad8afb17de04045b28baf82761324265847108ea39bc08d8fa10cee10343ab8c35177d2bee265847108ca3c041af8b9f15f60d5c080813b1dd23e825d1c38718452d962328b011e022bea209c41109be044c2098b2b099613245ad847108ea2efc2df840f1f4200f47864b5b88ca2ff47808ba29637119458d4b519cae19825a5c48b08fa1482595c4651f612c96048821c852b0a541054b1f870e30fa38ec41104170a742148b45164a2d9458f849f081a2d5c01e83410dce1bc4376869b096a082c5a5871d169d2c7e5b38b1f08c61a1c5898b2516ca07a45ad833308520a745a2849f03ae2d245ae8b2b16ae12dc5a887330de22d3c5afc49f175d082e24f8b4909f6082a5a8cb2516ca18b430e84ed0ad21472595c46303d20e1c5ad4b258d0e2c4c2318465164a0e2c5ae438588c611940498384964b3aa45ad4b1f88c6) (ReplayFast.packedGroup 6 0x312c7d85057a0c224f451082d520ae2792830c26911ca22ec16a88d920af0a2c1645051a0a2335c1128da0a04340846a650518466089c6584e4981ea3622258c1f30c3612c41958fb71bf5329670882271b3d243647188df07ba238232ec19f008e02b432e828b00320b2410448f7921a099c134825d11ed31b67248e110aa2383a258c1f3055e31b425884b31d66362468e80d10a8e11ec07c8ca50eea361c3b2826720c2350e4fc83dd13fd32966a68d43073a3522636c2af03e6329468e8547047a3fd46368fc5941238561eb8a1a994b189c14584bf08f632926c3c93d05ae28026c1c06b041132966c48d1d01a208f406f836b01f2067c0e682c90eea366c75e841305fa32146528a01143626046af8a22990b38546428e051b0e360a691c93d14020b444f24ca584ce143c5024c97992e32920f9c1f306d2348a761c47b08f23b0c7e280f6a03f144c5f74f3183863cc2801c08f203d310604980b0942f24f45118c411436285c68ac1c517dd325668a8233192935ae5e685511ad53d16828826904ba235a6c4d0571e8935a601f8afa9a4707cc14b8d888ef735941198c9e83e70abc14b877b03e6348a6afc44b1f8107ce25884af08f611e40f9854901a603e40e88d1da0de3466133825d13a507ce24b86230c4e03440f980f9033a067c0e682db05560a641429003059a089c6128d1d1a4a3464179857100060c242f78594956f2b1c1eb8ab69ab305941794d239a461dec157847b08f235642a4906f01a60c9c07c4d5983e641ca6aacd551abe35641c78d68a0e7151c1678a011412286c838c3d71c8541be500825913b5417e0378206a03b01ac80e4fe59b0e3562691c2971fe91dee14b877b055d329669182251949358e06a8fe48ef7417c3bd8b5f1a270c040594b5f96be238a636c47b092e31b46b190611a261a762658fbd0d3a138a634c22718d1325e1198227192d41866b2905b046609245928c9ea0bf1dec7a24cf98c82070c67c505b9aca089c68f5059838639523bdc4971fea12bc258905704d20a64142830311ce22ec287877aa0af09a413388dc9ff706a47fd824ea0a3238c12d89da97572b1c12c8a8e921b2eac486825911f53d6e50d8f5b14013d167a288e296a300b45a84e7d8a8e18bc31683551d5e006473e503d8cc201e2711c5511c4540de05a80f49d9f16bc0958ecea06315ac0da4d89853636225afcb5f193e038463650298c7e07142374221801e0882157c2af1391408e1eb8d0ca03f05f40564fcb88f611e47e54e8b8ba21cd273ec06d1f3239f412746ef8d461bbc745501d857608226d4c8d504c626e258dc399078d2bee047817d01690abe30d82af16360bd418183011f6e2bea6b7c28f059135ae6d48d6a95f7273428689bd12de271c46a85d315f5354e2ee8d4182920d4a69fc055173133e681290510641250e169894296372c6c157892d13963fc46a685531a910abe58d829b05320a141578303125a3fd41b484b1092e3c343bdc4df1ab235bc67d8d4118de400c01d85711d4a18f43bd80531aca039c5cc42af96360a6c14c82851fea12c424b82db0556400c2a98d5319f200ec6a98d67055e34fa801cd591ade33ec6a0803b055f15c408082ae9fef396c3a84ff59fea3fdc6b54ffb85da025c7cc4ff78aa6358a7fac5511b512c6e58d89c89cab0c8472a86da9a1b070c7ad4b1b9a1a2c6c1818f0c96370a5c6868b1b0966154c4e5892d1c1e3fc616b89be9fcb0244127465d8342060432e824e9e373c6c2374fa19fea23ca130c9bf04c226e258dcb1b1a19396618280b29c87072c7ad4d0d9f4227242598297097a390c72c84971a1937ee0e780b29a1b385430d8fe51f6e0a841458d0d1bf600ec8384fe58c36189c78a832b033e385414582c91f6726ec4e582d512593e867d989c881e33e840d680f09f9707cc07c8fc581a615227e0cefb1d373a6c3714f5b8c8e3d6c3714fbb8e8201e27d9c297097a3eca7dbc1d106553ece2ab8e4113953ec664280e119ad390670885bf1c8123ae1958181016523a6474826304c223aa474ca2904d623a27d6c18901653ea61b78e349f4311ec23c862f170e03c43ad80d10a9135762d785c69aab35746aa83951aa135761c883a71ab93e7639385af1ca93e3e0b284369e8b09945004a5387be294a78ac8d504d626fa777ceef08dd3c3628689cc9d7f3d141274ebd81a2093a75dc36f13893ad639487490ab1097e12f8a2c9d6728841338a029ca303440e680f89b53155c6b24d8986ca13026c3c03116a3014c7de8b5100f1316601f80b098972724620c513144530d62e98ff0985715c40808274984b11ec23c8c2498530734078429f82020a7a612c249040e006410e4b77806a2dda60bc49d1cdd01860e2806097fb098c7d64bf7893630d25dbc499176d2fbe21e901c97af0f7c7fb4955893a25525e6d023203d19c61f08670978f06fc81e418f84c2063a5dfc3e71f891ee682a87b896b72d6c3c947cb899e1f2a389c1bf0e2516ee0e485ba86e310fc1b84bbb807207ba5dcc49d1e29178618b85e0976b12645dc4533860614ca277c31309dd2ec60658fba975f054c7c7446b88b611aa5d4c64d06552e9e0178fb6974706fc7d44779865e1de2371c6470dc52e7e0218eb09737034c7604b8f88c639425c1cda9047e36225b5c19d035203da5b2c4c90996)))) (q (q (ReplayFast.packedGroup 6 0x272c3b2826701e2079c2a389c1138e24b47f8807307ba403c09689c28ecb079c2a380f1028e26fc49a85090a4a27fc126876500e6280c49a89ff096e12e425a849713f604b480785bf1ace30c47124b7f87ba1d960e2876481e32dfc07881e70a8e31b45048a1b03962d7c1eb8f5a98db03c44e44b7f940203c607882671396079c2a38c6c8cab04ac159417980f2198c32a40f1937e079c25e8b7f1d7a151c0a38509049a27fc28f86570a8e27e42408623126a071450b87250bba1bdc6528977039a05e40784ca5814e11241da8d4106de27ac4fe8165089e10d264ace43138d31b64e089c707ba24b4612cff11a192dfe0f38147095a12dc2a38f0106d52cee36b86e2967307148154a178c8611ba47bc64308cd23a62248f3884bf23dc47488f104be292a4e2c0551f762e923b8c5af05aa171a3b2c6431d6a11ba0a3c481028d19b673286d88c2b0f7480b4261847e362a108c5a1098103a633680e883e713345bf41478422051c0f981d11d8507ce0a381f304c208c41178d1d0a8e18545048e1519d9185611782311a3a151c13389f907b233b2130c2611391167e0de876c84c308440a389c704c215664968ff11395098613080d101ee26fc0e582610a8e27041ec8645039a25bc2248e9b08d90ede38c86d883cf347413089c8828f079c10881f3028e088c118847b08f20edc50d8ad70a922c940698559007e36ac2cf80b50126369c1e7838706b636922cfc3050312288c2238dac8ab307447e543b783ce07cc0a382230462084423d825d15ae2c944ec83e31b5507fe0a587711ff1079e0f981471a3a07fc0f385470462027424b8a011412286c4c081cb0c8e11241eb846d0e4a177437b8177076e00e47c98bba83cf151c118809d03ce11ec311852504ce09344ff89770c8606fc751844908da1c9439485dd0dee1d241b88175076e15644fe8143067e137c21a84c10b16180c56e8a04849b099c6a141ff8422051c68e854703e608c423d86231d4605e40be8189086a07fc5048a1b07ae285a0ffc26713fe27e449a8a0513fa0f7468a4147842207cc30d89c9049a3edc0a3418d85d20aa20a3c2610a8e27044df8645013a271c0e58147031a25bc3b2859f0e4a177419a82fd13790636130817981a211fc23c862f0c5a073405480ab03fe05f417f81b51b063e620a3c2610a8e27044e383dd137e072c3228801013a079c0eb84970a4a27340bc896f08962e8c64a8725007217740f68bc70d26064c0a2814715d219441a589c282f309842a389c107ba26fc0e58645013a11ec31185251d461434223846d0e4a1ca437b8749076e0ed42ac833f06de137c4e284c102b610dc201843482ef05dc0c68178849b093418086148ecb188c30d84391e9d185604e896f1392149418182d905ea27344e589bb137a18dc2d783110292174c4e3845b0c2a2f1a2cfc59f0ec909364e482610a8e27044df8645059e084423c829b049a25bc0de83210dbe1cac4e3876587ba11b45d1843907fe2732126c0d1039a02a40be82fb049a3e62158c5d10e6d07fe317862d1ca63f3c0da8f9902aa07fc013421183e61d9432e8547097a186c158832b036e073c32e823d097a0bd41818c6d0e5a0844118822f04d2236c47088e70c8640d2108c8d5190a271c4de89cd08962e8c0a485d30e463d347cd86cd04223e9a158cca50cba151c25e852505b20bd41818285056227245048981144628844f289f30446118431a8fa7062216bc3b942b18cba151c292872d1a4608c41118c99045e09a47d88b3b1672309466688e711b6236431e8cad05623e9c3b9c5d30ee5348e46a89c1139a26f449689cb137606ec23080c10c6e0c3c688c1490ba63b3a652c30109790936311862d0c36189c80e824c992b112c5d1868302f1321646a83e1138131b64e48a0911c6288c4f98981143608c45e6c3df121f174c2258f6c8ecb344c25e472d919a09a44b7465d9e8a36a44e444bd9b123c544e4424f9e023abc12744b184ce09a448742af844e346a0f9c4b103e60abc23d861b097a19741958fb703423d1439683691e8a151c6b58a0911c6286c1ef877a8e5b010c770808105ea3afa32ec3691a3a362432e8c97204230940688ff501ee1d94691465d8c4e0a2c32e8c850c4e186c6c48d1d01a2188c31687b90592067c07b465d8c4e3acc1459051184a0b1c0398c6d1402279449e864102563cc225ec4b103e6186c32e83690979197601f832b1f6e3adc39644bd855e07cc25884bd1b1234740778ff50cba3fd45afcd871d65197611e849708f235346a582271a36309468884cb1cfa3514271805d0e76395c3ae44bd88f2186c31384bd06563edc180865d1e8912f625e8d1d1d66151c5af8d8704ce2f344fc4c85858e1dd25e6c51107b2390471f4b5f9b1203bc0768eb31a3a01cc317862d18da2d7c7fd81b5024e24f425d8a0096bf31b468e85470c4e186c759828b00e6188c3168c250f7232941648127156e24f425dc6411e6112c60f982af0962392430d8fb71e8a151c25d84b316be09a447088df07ba1dea25dc61b1c923edc7a2823d092e32146328c97179a40846128c951f7a132c72b873b1f6216fc72584bb09c609a42a88fe49f6323941348a20990b186c7db832b033e189c25f905720a23094313861b1f6e0cac0cf905718da3d1411e83031f62247c2898c849f63) (q (ReplayFast.packedGroup 6 0x29124a6c9cb129a271a78ac41b1de12536180892d12de235417a894d0c7e07142258f251f0e26f2767c11302e132162d690528d830ffc400854b07fe32140f345998c46186c22a85990c0d17360e2845b0b5e04ac188863d08963c9439387230cfa1b1c8298735027e0acc81285cd022a00b413a805300f2199c3604c858602272c64285250c7a0c0c17a89c712de273422d81c508963c9439189bb0b5e3b0e82989bc9d7f13d428d4ebb83c207941634eb589fe2c9274dc143086d39f630d8e4a9ccb133c2754c85990a0ffc30d8e649cdb13d428e4e658a96079c725c2d91f6d1bce195819f0835150e2a186f2990b0ffc529c54b0cb928ee0e5864705a611bc377c84f0e4d0f2637783c89233005c01280b490a30fd448c484f8ebe04bc2c59018909701cc73648498b1616223decb691475051e59c81471ab9161e0f2833d0b0e12523ddc7bb0f7a1252420c84f10a21252305c841108612522d8c8491096125220dc27b059104be2d8812f0c46189c38786c708350ffe1ff89c70a7a27242a389c107ba272c4968c31137d17260f181e11d79106e20d8fe907d609c42c443ff95ae0ffa2e2c5c90c1617124a6c30313990ffe4e38c850a7a151c2928e4b0c7e1ffc4e48d0d11aa200c4a68bd7209a0ffc2278eba938716b42e3494d8a7a25340e2854714a6392c69287230c7e116c29289cd138616b482982f51379321629e854100121472529cc8514a525363fe894c9c973e8452e4c25984a416a724c639088e119a2c8c9dd04b62392078c1bf1c9100260788a370b2200240788517128139262348725014e17741b84e41812a08726d2ca491486291c0e28d250dfe2ec22c8c591001203c429e8a370a2e284e4e689df04b228122c8c61b0b223edc167800901e214ec23c84e9146e12dc28b8e411b4a01cc5094e41943e0f5c5064a13943e2894807812d142538965d78fbf176130961188c249acb1c940538d528cdb18d40e1866d195534460968f3083ef40040a481f6984b36ac1118d6483ef1b3c345400981e214f40fb80091b4e002449d80f109d218e407880090aca1424223830105ea40444918933037e3dea171c00f0032073405a4009801207dc078853d05c62ba661289d885c700240fb81c50c7203c429d853d0a4a189c52a8d1104b227e4065844707ae3c9457487270e460d1c33e86cd08f213a451b84b716fe0dac039901713c20b8c16382cd059e049c80d42e384e209dc4f5820f0ba60b8a688c1c50c7214f42238f250e5e1b844e98cab85ae1db21a7c073068e0daa004c61b0b223edc078853b0a4a00241a78a698626281c50e84610c6a0c0416c82f512fe278c68889f0869f14f44ec40098b2203c40fb8a690c363edc29d85250a26111c1a783d70a96125c2748a37096e00221a7c1c50c720d3c2e7cfd70bf1002622381c50c720b3c7b7846d0c1a174c2e685cf0e4e1c8c3af86fb069e3e2c1a3836b00e63c64095800905b2279a004c0090b8d0d3e17a89ec80133ee47c58333068e13245d2836b0e7601cc3298731201e0024096834e94d303c40fb853d0a7618e40e2844714d20f5c6554a698a260c0417a899b14d2029c7bd4cab8a7a3dbc2e98caa9c2b174c39b4dad86de17447fc90490edd369e49782591269309612c89fe94ab277412c8a02929718e478c49258882111c52a41f7924a272a043c5cf03ee021a492c0f1146e14ec4a58925125a252461289c69297252c0788a3789d215924a5c925137d25264e383d7138125167b98f1e924b03c4284853b146e25244a5844707ae0c0417a8925128a06fc8164a3781e212b425b85910c363edc23c853d0a7614946d28073146d28fe22381c50bf528de18082f505b2369c4e0863508c20f5c5158993147e28dc1898d11819606e46884da982923b3a6d3c9c7202e26ea6d2cea706d5362e0a4812b105131ce1118c729ad71d547fc4d679932325a229c4531ecd23b647683d711dd2bae57585c29ac70ba410d4d4b8b5e414a528c3e507b62942692c63f08dd1646078853d0b222d1e5a388d511ae096446e4b47968e099412d89d28b2303c427485910ac92f361fd84368b2303c4274853b0a7a152c24b84790a1212e425b851716fe0c042c88bcd1a4a22ec47288cd089a18d40dc80a71ef60bd446d4d2584b624bc4ee89710382028c22686351ef632ae17a89d08b2323544e083db11aa02cc4b780a119b632ac64f8ceb099616443614d2387ae40525e6c9df04b6239a5bfcf7320be0daa2fdcfd70bf52d4622480a119d12006496825d125d1ff6496826911751a0e3418d408d4304bc20d44899ac63e620f9c90115462a9454e8bcd134502260e28643196234345bf808904d2236409586151672051e5a88f1a81130714321846f0e461bec22d88d50ffa20044dd8bd701821224188812b0c2a2ce432f81f300ba3c6c03b80ff01121a82078c0f116be051a68dc3df14113456779846c994f34941128ca694a7294c4784d0d91be09a44e04ccd91c209a44e34cb19f623e82656c6831e49329631f8a209937329464d82231961329611782251a352346468825b133d2d7e181851e8ddf1bbc0f94765825618f480b901b0aae19fc3b18d5c81e31d9449e80f103ce151c3b2807313923acc5048b5f143632940968a10994b0f5c8074c6d94be357c4ca4c3185ae34323b2c76504ce) (ReplayFast.packedGroup 6 0x1bce31f845b10aa352c42946d79de2244c1f583f520763f74543458783e6022409780090c36189c37982cf05aa0cac0cf81cf0b0e265c46887e70fca3c522c3c61b0656067c0ce81b7025e002436b858714c623d4532863f013e0bd43e3814914c1161e29b862f0c4618b430d86271d760b241658ed70b0e106c778833b0f2e10dc04f885f02da218a379c089049a1bcc29281b90cba14ec17a876511f22a4c53f8a6314d618d42e9846101820c446d447c7889632b45e347658c7e235c4ef89d5139e274422580c10622362a379c65d0ddf0c0409780090c36189c17a82d907920cac75d819f0592106c1458b311de200940568c9a8daf2a3c54b88fb0c7e112c04f8f2505ea1c946a98a6c83e70224097854b03e634722e6c307133107ce1818089025e09740f989dc879313fc10d41f3811204bc68c812f04ba2764529861b025e3edc134825d0a4a277c0f9824d860225c20f9c2cf05b217344e74089849a04bc13381f3011227fa0f9c1f3049b022429e8a1a83e72b5c66680898a7a022449e853d025e07cc75981f3011214f46c38547049a14f40e28f5a849b0f5c5044089825e07cc044853d1d65051e118822319fd0226097808904ce07cc49a4089825e151c0f9824d03e60f2409782670112037c2a3823d028d1a8622888508b9b17343b2459b8c46189c54f8a9b07ea09f42c44147838a3494393875f0c8627e44f089310c2a04ac0a343c9825e099c04483c915ae24d21e4c643025e099c36b845b0a8e188c2928627038a07cc13d824d1a4a1c8c1e482cf058e106c12481a713f60bcc2d6829513d6414c1f58a050963166c2c443c984f604bc13386430a8e09344fd81c51a4a1c9c3af86230c4e0a54424901883e72b5c044c53d0112288404486ef0a7a151c09786230c36149431f86f303e6231c4ad896704ca16bc4b0832b033a073c495809f0c162f5c0b6872706da25ac387843707d61a844b441f38a7a04bc6c486f30c7e022437786d708b614f4097852503e6240418885af05aa0bd418187c7120e385448f41f38c360cac0e781c50c7e14f42a382f5060607cc16a83c883e72a8c4d181f3153a2a9430582271ce50f2629e854707922822044c6ef0a7a151c097861b04d20224258891d11920cac0e281cf11a60bd418189090fc22482044c12f04d2099c37785470c36022446088c306560f740db81cf11720bd418188bf0fc2232a044c12f0a7a36240e286f3025e09a437785470c360cac0e7808905aa0bd418187fc81131bcc04447fd91fe233c47e890307ba1f86287890e8de704bc29e8d890dde1b5c30d86270de51f1e42789168ddf0b3c36b853d0d821f1c044893d0a8e14f450488e3079318fc29e8547047a149430583c90dde27921e4c63f1a36182c06089e50e462ce437d83c8811304bc29e86c10c7e151c11e852504d234343fe88d907ba07140448d250aa23e723e3c53d05b212f2396c7c705aa21ba38fcd250b5a1c7a36bc53d025e002436b85c91d962b5c371c82504ce203a36bc0090a7a399436b853d097a04bc004801503c6008c0ef8301060602b475f8d668daf3b2c19c83371dba0daa362c72d13011b066588a208d1f288c13488e68c1707241ef846e85670da407a4145890a122c2a440878b5e04ac189863503721b1432f8735204a0acc0a28086825f24b44e5812f138d0ffe2278e9e825f04bc183812f0d1e1b0400487e10f7a20bc1ff853b0c160ac44c3898d07ae28ec4c7460b8a7214ec29b860a87ff0c340e2845b0d820ffc5168995147204ac17e86e319f2290436b82410292197a417c63f038a292c4c58a310e4e1f8e2248f248fc31b041ff8009105e1f8c3f0853b106520d675580b7008603d2419c9491861182e838860a8fc30b5c36087e08fc7188c3138a29149620fc778859b04f6162429d8a4307ea0f5c6d247e1932a0ac62248fc0825f271c34786c10012071409782d716d2292c527883b05f62532097c68f07fe28d40978a1305f6002436087e10c7e116c2928833056220d43f18838906718fc22d8833106e1f8e2d78a2685631b0459d800905621f8631f81c51496293c51884471e710ac63118ef11f82249421c8850825f28d434786c107fe00245158a130c7e116c2928c6d061a357c4c387e30fc204ac2d78ef1025e09c413e82b3186a2622097c7e10fc63bc42ce85251226263c1fa812f05622642636c63f038a262c518844b1e7128d634786c107fe28d459d8a1307fe20bc17d863f038a116c292894d18da20e442286e30b5a414c36b482f969220ba636c6230012189c778827b0b3a16241fa8925924a3f024a6c63f08b614942238a3d1e4a25343914b3b9496297c52dc4471f81291616482c70266081a51ac68f0d820ffc5158a13001220ec6af896e907718fc0e286230c4e20ec41f898b1de2112c13d859d1e4a16243938a4507d61c3c81d4a2b98da292a513d053167525366428a448d1f24b44a689ca86930d24347494d929a1b041ff8a2714b20c0c29d8a2b0c363edc2928a6914b528be0d680f8944f1b0479889c906020c0c17a89cd0c7e071422d83ff0a4a289c5178a33888e3c92517c5af1d861c8a513c53b130e289c5198a2f08960c4c0658149146a20a279cc7271e493cc630d8e4b12993c7e0d680f690930fac424494d87fe25345a34a31907620fc5188ef1109e))) (q (q (ReplayFast.packedGroup 6 0xfde1fb84368fc3034c1e747bf8c7e1904563479b8c8239523b9c01b06a91da632090588e6f112421d89b08da3072c0df81c5124d1a0e56381c512c1152623c85488cdb067c51745cd92be06e44d345919a862ada2a4c47b0a9113f627e83808793023c04681b4849b0f941eb88de84833964290417b91be0f5c470412f98e631ba044c17b0169021e0448087025e07ce400893c825f0224043893f0b2224ec30d812f1b4e3edc16782f506060b640978da70602116c09780090a4a18fc0f987bf0f8225644ab895312a23bc42d6830f0ba6213c39b41f3924624cc4078940810f022409781f3049a021c0f38a210dde0bd418181b913e6288c31a844d0481021e0978089010e0f241808a548793021c29d812f049a1644044861b079113be29b8520879329544c18a0b1f6e0c0c17a81b905b228944fa89e72002052409584ef0da1021e0438307010e14ec097824d04b202241e4897713f22ba40dc80a707ae112417e8d250d0627aa2cdc88b07ae220220dc53705fa086a1e4c303010f106c0448009025e16441268259010e1dcc4bb82fb0792049429b853b0b3614847558ae913f20f5c612459b839a2dac0c5441b8b2204bc1268259010e1dcc4bb80890a6e002429081cd025e3f8420d4599833a3f5220dc5650312326407a8b9f192d090680081490ed21b441198f36810f06e40b385370a7604bc12682590012188c20d8521010e2b2c444888b0c6a113477880a70a263dec553824107ea059421b86571d460bcc1458d6684832ad422b8ac106fa3ea2043c009025e093412c841b037214ec043889511222ae477883d7014e11240788d25158a1c941fa85dd0b3a244c6a0827d1559021e31f8009025e093412c841b0372203c2258f250e4e1c9438787550fc2166c31182410b9a3bc40dc863f08963c94393870f0e46116c2ce80870b31166e311859b0b9b0cf419d88871f1e21da2cdc2d50c460904778859d0b33166c13d891307d60fd481d8aba8483078c0f288851ab221d2043c56d0ebe1b1c29285af1aba1954812884f0b86126c0ee82411106021a126c1f3011204bc00485cd152a09344cf8e6d0cda0c145d5830514ee0b5c43388650b32150c8118a808cdb02242e681f3049a267c54a812f152e0c0453b81c319561b7c3958bab0c6a28ca126c1f30112173454a812f049a2a5c1818a7705622eaa126c1f30112173454a824d151e29dc16b8d5e8b9b1734181866c8de70f5c234466d8cda1734044879b0cda022454c812f0012144c0538a91089a06e431c87fd1ef629ba336c7730b9b0224097866d0b9a29e454886f3060e2682379c53b15060f5c32381c30892029c23687250bba0cd417e8a6e8b9b19b404486f30b9a0c1c4ce45cd8b9a1bcc00482d70a76188c7e090230876216c4cd885d14fa1a8477845cd8b9a1bce09780090372209432082d706421b7c34282b110c2218c77885370a76188c05386f3066a0bf453546f38872110c54583f51e061bca158c2d7056120960978a75014e14ec53881b907ae112469287250bba0bf46a08a668cdb0224097866d14a91ff643588691de214ec54183d717de2a3413e83f50b3a244a36bc19f1e3d19b60448a13001219b4044812f0c6a1b5c53a81c319561b643aa8623133a218443185131de21a8454584411ff11b5e33680890daa071429d812f0012188c42b885914e2266477883d70a261a845f78a728dab0b5c52d466d81121ff40dc812f001229d44308a9310c619046558ef10db61b7c38786d50a26029c2268f7b0cda29ac2c5827d0dad1ff6044853b0ffa2a1453d82d720451ff631f81b90a7604bc004862308963c94392872f0dee1d5437087e1195629cc42b885914e23bc41eb8513014e0ed43e3836d07ea3a6a2c8c7fd0b2204bc12d88ba901f112c80087690da208cc3428d408ffb02242c8892e8ed340043b485f88b2302245a387730b2204ba3cdc30113411e660598d668ee70c0c20dc24d0c36149420d87730a761e647db8a69143d1e66097825b11c11dce20d81f31435106e097824d04b60c4c0f980090c36149422d863f08360c0437782f50ee63edc16782d912e626143ed87df12ea16bc77885d30e6e213c4bd477386022332377c301130115de1eb8f6e883718fc0e2812f049a0c4c0f980890012186c292841b1f6e0b6414d828505ea15dc29d86ef105a20ac50689e91de2244c065812b07ea1f9450c46ef8c7e112c79287230e4a1b343aa90010fc2202440589ef1de20fd448945778c7e116c1898a2313ca27cc2d787732001106e31f81c5025e096c004861b0ffa0bd42bb82cf05aa0cac0cf841b120623f42258e692001106e313841b05923aec77882710f661e74172844b1cd115de17a853b025e096c29286ef11ce18fc0e2845b0626112c79287270e461b1c3af86cd20021e643cd88fd120a16bc32a80cb0e6a170c2bb858f010d1ff6097825b123e112c792872305ea1b3480089068fcb10fc0a588288fc3112c31f816d04663fe23cbc33d208622b2126c30304991d966b28f248b0f161c67946f3870210ba2c3c22719f50936044824d0c36161c7db81f30112002429289db0a7639f417a829b050a1bcc4308863152629fc5318a6b122618d423083110b5e174c1f587370e1e40ec54446f393be18fc0dc852508963c9439387230e1e1c5c37988050dad) (ReplayFast.packedGroup 6 0x8a466440f181e2151c1818307037a24ac03f835f0fc23cf4493418f831e0e341cf8e1c831f33841c38ce681e30c1c078416b9a1237442cb8df681e305ac18180f0828b271c4e089bb139624b430a89c881e306f44958087028a1a0c21c8525122e0bf436b809d089e063c078416b828a06f456b82db0b460a1417e82ab0a8a15040438369052e0d941088683053217bc22783fb06fa12c411e85c90ab612540128919043e24743de83ab02d5250e6f58dcb0b2e340a258c27b096124ce256851c8b43168428e492b80c60e42494c38f19c505161818144923f07141734597894e00ec7858596828b247c0a289278dae245a48fc1bd028a0d94311862d0c361ee415b82ab0b46247a48eccbf198e32ec665849d1239247e302891e924b12e405b491f810e17bc14b88d30912247c490c3a30752372a48fccbf1976332c48ec5710007000c2ca44d782163f12244ccc51bca0e7c6e64145837a03b4077830306ca0d7c26b82db0b460bf448b81a702620c1c0de80ed007e188c2448f3d0fc20514437c605053221bc20a44d7807e18bc31684d7203a2bec0da491785b6189c47bc28505991d36321874d11ed081626b8204910b190c442474f8e9e1f0a489c49f00aa230a482c22d045632da481c9bb138e24b480b89ca917332544df474f8e9e22e247cc4a91195233e18388f9099a240c46784491435240e4488f7f13fd06f60de80f491f3248c4bf898112f207141ee88908d8712dc73641bd810e06f2301c9f906de27f211ac2350d85164608184a71dd109262538d6c837b240c0de856506c606f44818a371d5619b418180df0c4e244c47c8913037a240c51b8eab0a7614dc06f86831d46180c4698905049238cc2c88749119635f2482c90518f1244e0de866d0b3214f448b8390920706f429e853901be189c791855f060616643368917123a0e4419b8913120524762af853b086e0daa481c90305b61dd46e0849f1a51245e317862d0ed6246a481c2db120524064808d7292270b340f2827b1e09241e2df895491d312a46fb48258c46189c26b82090722209476541bd920e188c30d81bd0b4623a22c8cc89070e0e74646439189ae081a124cd39072234ba0dec1bd1d56241c183891b04920c0c06f86270b2219b447c4591850a189c16d866d0599092626b82070a8e09242c88e6506d5241e0de8e6c920b34ac4658d7491a73a3425484ab1ba5164626b824e837b0d0c0de455b9a7234bc1c58d30837b189c0de8905052e0a2c181866d05921dd42a4cdbd1b860e746db41bd920e241430d86230b42181c23d88d3036e06f42a487e10126113c1c141bd8422137c23d82fd0c36188c2d0860708720c1c18185250a8e3a8c7e985911dce06f43a4855a920f24141ae821091f323e4165877482d737446e48dd31b1e05ac6804905896e12b44838904921f34b469f8d2a92130bf420949078a8e0dac46981cd123610da482c303095a12dc79185a108fa125c23c80df0c46189c2a480d301f21664336836b16fe07341e58605086a1df41fc841505320b2c481c7751ae631dc480c8cb1a511df6009877c91ff15bc2ca48fd84b2275247dcc7f18d608ac63848f99b8635cc63b88c91a5123d66f4822b1b2923a6203860691bf06fc7ca48d7811e02d2469c66d0b3218bc07c875b01a21522468c9c71dce26fa467ca1b1dce280229fc53f1d421f82465c0531185232602984a5118700bc74481ee900300ec75247bf894a07ba0dec1bd13691dee3bd823119da08bc3bd47bd9ba237841c98cc882d708ac0b547659a6e36641158df28e930e2c1ce8dc88d67363c1158d2a8b9b34b41158d90899b13342e646b18f7a251a341c6230c3630722ecc6b1180906f652c80a70bb1063e77386b3031e06f47ae8fc90f7d17665718ab30c8215760a48706831f26744da89a5031e264a299c7bd1286253a173c643118503c617e83070b9a0b9c07886830c7a3c9439187290e2e1d244618533147a291c1f185d902da1d942ae42e795822a9c4d38a751492052c2ec80a7041e0b9a3dfc33502ea052c558476587321172359cadf1566296454788010d663dda2e6c6d10b991a0e56386830f7e1d920c7c511031d231e00a80230169230e1f185111e6520065478ab315aa29641078c0481e32b245668a4d158626ac1f180f08e5b1cb44004173829610fc0b944b18c46189c25847c38c8a0c92396c7c305ae1cb2460cddb1b960e3c6f248bf820211ca45cc6450ab913ce6ca8deb1bce376c0ed84f3093616545b283331d2522266e783871bbd1d9652589a911121d9455448918c863cca41dc1bf014e20ea444c449135122163a684689107072c43ac6471ea1156e322855b0e9e3d62439c02d027d21be21a83f8899b1b440e181bd12510fde0af83f684db1334136480190021f52434c3931c11219e31f8eef061521961f281c910c91bfe1cc85f8842733bc70d8213075a0ea470e46f397621bfc3794865814223a2430ccd301c2320a030c14b00c103a605080e890bb18d473f485b8a1a17e242bc5091ef5214e1ed8ad490a30724692484f839611ba074c0e908d91c7e31f871e909306040e9483b87c611247cb42d38b5e0b4c3cd48378b5a1e6a417c32b033e0b2a412c27b0b111f0e39682d30f85200644782d110e509b602e826c8b9f112c2e747fd8c820c8221bc4d506a9)) (q (ReplayFast.packedGroup 6 0x25412a43b18a7610da1a4c0d104a903260698974818b0dbc0a5845d014e109c30785d50bae0ec40b883b507de0f1c1e284a3007603140648348918b06fc21f846c90d313ec209405d8ae20172285c2091da6019c73144a1894215bc28588fe83ff11140ff485b85b208223a1c56f02063c1a188c31102561a32383c70712da0f644b2470787ae39aa367c63b02961114383442b88760dbc21546c98b6609ec166442b88da3f3421546b190de3b6a352c63710b51a1e3268fb68a8b034475e8e63036a15146c145338a660e7c1d58e3e8a6738a41d28e20870713e41c14519891e120429044e589ca333c669838719a113962728e01071a37fa272c39f10d1022e04586b084931274124442d890611ec275435b891e120428c4273891a11fc28c422783c6233a0f6c27318322f4c0f68233044e10b459341ed97a609cc60c831b03da0c5c7688af9164e0e6460641ed83da26e2139cbd320da07b45e2831b04e62c9c7918b79044626e2139cbd320da07b45e2831b044a26e20f6c187047e2f12045c31d0a65020e0e181c71189017626582ad09ca1cec72b86bd03fa001c139404b80963ac2000cc3f00022cdc5f58b35074a314a000cc330002314c1c58c3e800300045c68f23187e0e3459a405b83b6020c328400180b610a424f8001187e155c5f1405b80ba0d8c60a400180b6017460a8b371866268c08484e30e761d0c329869b03da2e9c0008b0d06b6309c3b083b9187d0176232805b08c62c7c7548c3280b726945868b35135230541ad8c2700b630cc5f58c5303e21a54378836708522ed461f405b9352305402d84a9081a315202dcb35134a2c344d48c1506b6309c02e840d00b6315202ec3670d0d016e4d089a3006a07b434b87450d3219dc34987030d4a021419881d715e21164232899f0cb6418c08e859512a2017402d8059037205a432f868b03361c8c36786c910ba40942398bf505ca311c0458c4917960fc4174834b155d26a659a839318660eac5f58c52934b269462a84a9166a26a401a89a303da1a64333807901c22f8a4d2cb35134a30cc1c68c3e935311940298055189d26965f58c530756103460a49a3934626a45f989a513532f2c1118be2934b26947b28b34934b31544d2899f134202444d58bf513621af413a82dd135126c601c84a91d0926ae04882e913533ed44d149a596c62f8c11789a4898712a426188fe934b2cd404880451741268e629823117c5267e0818101133d26862b8856f133f2fd46238c488bf718e42fd499b820626662b783f2932f19342b14995889606fc7f94993833e0caa4c8c31b0a8a18c24c7cef10ad1058e0df8f4a82bf058c0af4967807e259a4c6c6010a410de62f3849506f210d24c5c8e107ce286a0afc15f004d26261e683cf0c463f6a4c3c1651f11179e2f185e7092925d629d86f492d7117c22d8a0e92d3034c1e94961808a25824b3c093004d023604680930de925860c28f3c92b7132c02986e5172e395c7ff4959942e3f4420e495781362c524aac0091c99254e653822f044632e2281c2ef0a05249e29e8e67124e09424a8c4a920b9253e8188e66929b006406a82091ccd250e32b89430701160e2c1857f0c61251e5a1865712870354731492781aa087a2bec4d3041115ee2be857b0c61048e0dd809f02e9047e08f81231dfd0c8e0e382650645247613587c2922f190c0e483e908dd241e29d8649039a3dc2482c0d306c22e6a469c64d0a76034c7268567020a1bd226cc4d90c6116162c280271dfe018c12a48cf83c2095a444c1c7064521be23c8b18904b188c30b85628f7b139c27485da8d43188c30b85668d0710e423546558956040c831461583260f1a131c263177d08b66b3822c8b430b5432a45978a6a3e2a2adc5e30d41114e2ef84528a73137482f43bf88c20efa15ac4c90569133e31a8b8a8423180415441bd9916063e0c7839d074a0e2c66c416b82d606f41ce83a5199d06f666983ab1c0105ae7088e05073e335a001c0030606189c108816b037a1dd414782c6837b06f426783650006021c2a4416b842206f4267836906ca000c03f83030bde189c18380870a921dd416382cb051a1b5c2ad8f3d02d508462d181bd00fa188c30d862d0f72133c1b48365000601fc18185ef0c4e0c1c043821105160a8416486d71e7a14e40b5855b9bd6379c2df894282d722243a48df70b7e05aa29ccdc31b7a0e2c6dd42118c46186c043860703c208442a4877707f62092267c5a3099d13ce6de85a11b7d133e30281bd06be0d94267853d1256157c29c8003010e03c4181862709e60c1c2ad87750b2d16861cd8db68ab73aec16382cb04f63c1448c86d6899f13d42d0855b099e3b6a2b6c3a90736334a2adc003060606f403e80f106ca0d7c2b686d7010e17bc313860509e618543ba82c905960a341c885470ab6135c4a14615837a0d9400185979b6e0e6c6de456d8c0a06f4078808706ca0d7c284807f00060c0c29283071e7a1f8427984b1119d156e26b8de70b7e37aa279cdbf1be237b469a8dd7120e3732078c0431249000e00180f1037a106e1b485648007168c0788605050a0c1c0de835f06ca14f420d807f124a157c49583030bde188c313808705b6234c15582cd034e04c436b8f3d10de15b4279800309630e6c1c48dc8800737c46e680031b6508b61168905196e) (ReplayFast.packedGroup 6 0x18222fbca330c721c9439787550dc217dc0e2860919561c6622988aa8bef28cc3e785d10bed1bfe16b87fc8dfb0b5c304c301015d16ee4ca8ff3038a1ed22cdc7b304b622822a6c0d307a911b644d8a3710c511761b78e8e88a7174431d85f6806b075c01a80851f5d113e459844111510b9e51b886a84e710e4223843b116e293c45542138a5a097417340af842602bc12dc33906761f82057c0af112a096c4438263889e293a12dc59b1102222c0578895003e216421d836f1762389437e86fb10ee1c643918a4708ba18244624213911602bc44a8263149e221c12d809d003e084c44688590f3e10ec2dd426384b60274109888d0f3e007c42c84390b76222a12dc88b042622343cf801f10b2096c21c85bb0f3e02bc44a845501421fb212dc79f04c6072400f8859042622342968e4714621424448421384261e7c44582630392096c21c801f10b209cc379888684e702bc44a8263039210e419d833d130e2e3c43b87ed01423e5a12dca41003e0cdc19d825b172502be0578513107d098e1f483df111a084e2868880815f02bc44682130a1a166a109c2131c92222a109c88b088e18e41098f26815f20fc44580af0872098c229801f10b214b412e874c815f152c44580af0fda17bc00f88591466221c21e8273107e09746f7445386720cec1ee845284c7007c42c852d0a961e7c72381c907d22212109c33b067a174c51d40af8bde02bc1398339067628d410940af867202bc109826317362232109c88b037e18e4226801f10b20cec19e88810b3611b439187250df617743aa8bb11f72221c4c388770dfe3d0a057c88b037e18e422681670bde009419b801706760cf43cf80af07ca084c23684570e4a261c2ee888f10ed098e00f885906720cec13187e10f3d143619c833b1469114e3f08880803f28dc00f84530a9a2b5c44087ed112a1d1c446880b10ee174c28683d913ce222a405c54d003e114c56b88950e8e223451b88810fda0cec19e89871ebe221a3a3c453003e153456b87ed111606fc7a4820d112a0cec19e8747204e21dc4c38887203e20fa3a3c01f15ae28dc2cd46e39486294c3fd454d803e2b5c3718887149e18142a646e38a9a18144458a3711020cec81f454d88a6009419b8017067602d40de4453946e007c56b8881004a123419d833d107e114c44a854d1e92087c445859b130e144c22386391b5a221a2a6c01f15ae20fc2298895111a143c51b888108fe123428d833b067a1b8c2a68987110e0dbc6f0454d907e1b8c44a888d0c6e14ac43b83d90a9a3b143a388870eaa28cc21c8a6688a711fc24684530a3a007c012848d1015114e00f8025091a114c405cf4905fe087a229ca37003e2b5c440833b08a6221c1b7883f111a14443718de090070bec7cc47df86021f7a0b1c3010fd1007e00f87df0602058a3d7c2bd04110d4e18287f8803f058c5248353003d0dc619d833d0296052442389871071007e401801f146e207c77e809f02ce009400b80ad037610e42468371114218e417a821f10f2215c1164371813e06ec1ef833b067a20b45d187250bba3d0c1b8880b130e205a3cec16708ad0d4e1818162803f1eac3ce87af0c9a007c012848d090e0d4c493821f1e5e068442d832a86a70d4c39283010f220cf419d89870f4e0be43d986390e250d4e18087910f2a0cf419d89870f4e052c21c85dd06a51e761808791037e28dc3d284390c860f7423687250bba1e54532879d067a0cec4c387a7029610e41a94a6588722992533c50f0bf129960538d4086a7029c1a94a4982c60c0452448af915e22c432188b4915f18f431f88ae94c7087c1284a4982c6009400b80af1491294e52988b294c3027c8034a53887e22b2527c33b067a2dc2526c52b1121292619b833b042611fc24683030a41290e5218445089622a2521c7f5087a1fca520c025002e02c20b1c88b0f3e28dc44083db06760cf40e48a410872290c443898710ee058c44a863908da1c942ee8a49111f02847a14163867a0cec5218887130e21dc5c787ed111e18fc0b1883e949311443f64a43946e22041b78a4108721e7c0e483db0182290c23687230e4a1bec38b86f7078e2ebc41f8e4f0c1e21dc44a845d148f0bfc3f64a438c7e223a520ca3711021e7c1ed8025002e0cec81f888714661fb40578b50947b049420a4a378a8e28da51dc8770ba2261c4434a3786720cec06e83d4945f083c5174a358a760f32519c15b1fd9096e3cf883f04b62162518c3370676084a517cfc71f223012365c1c510ba1b2c2d04a2b8ab225b2514cd9b1fd526d64da88e090cb18fc4324a278c922d820b1c1490892029c0b149ef887e34524f4c5d50379279e22581bf1ed900de4f38c9d006e35424f3c035007a336227ac4f509ee18c24d5c9ab03cd273e09582d5203526d613289fe83ff07fc50a49b18e1e412a4d5c4bd0693021c1a444378a7a10da4d4cfc111c126961328a029347055c0e681b501ee02a472949a189ea13ec7aa499f84ce286a4b6c9c7137e25bc6af89cc92cb3fac27e89648653140c194863092cb195c12845538aa6155c71145539c42154c71449519a9208c470845338a6633c42998ceb0a660e7466f421b89f6086a467c3db140d175606980cd070109d62b88274894715940438521086f19242b4442795da02d21e2c6190c4e15a210dcfb50436))))) (q (q (q (ReplayFast.packedGroup 6 0x6fc79287250eaa177439186cd02ce114c09480af1abe0ac443e85d31e860b9477b85bb1cba02948354129889618e40df8f250e4a177409481131dea05dc053883882530c7400f844b0c7206fc79287250eaa1c8c37d816708fe123419b833b067a105422b85211232063c0b88371107220c409487c70bf21a943ca8399109a03247dc884282e306fc31c833b067a3dbc05385cb1d361f1a0b1c0bf0f4d053e2258639037e3c9439285dd1dea1d1a09ec44b0c7206fc79287250bba05ca094c831062602fc414812d10890146061800b08a6112c31c81bf1e4a1c942ee8167066e0cec19e80510f1e223c05087c5130e1f3c22b814b1d9e1052028c051018f096c3e44051889618e40df8f250e4a1d542ee87230e2e1bec366833b067a0f5c22e87cf130e1f147a18fa70bf21a9410683990fa63ee47a487c08017030c31c8453066e0cf400587b5024a105421c84510f9e174402887c907ae119c3918717175e0bec3e240518faa116c248847f091a121c19c833b146e1f04189825b0e0a1e3c2d681c91e4a04a4391400b8186114c19b833d00161fe409284150872114445588a5038a18e479287230df6174409680c70c22184c028889f07ae10ac1b7861480a3071422d8a3704b621ac3d880bf0cbe054c02840c78c723c942e8872308b60ce419d80c7113e28dc435831302531cd429283cc818f18e479287230e2e2ebc028c2fb10f9002e0e280c30c72114c22d833706720cec19e800b0cf619f4385872720523c9421c8415024a1fb4521898713121fac3f790530776412c3f8400b838a030c31c8453065a0cdc19c833b067a0144063813d024a105421c84511e4a1c9c391875f0e2e002c2d485ab0b5a1e2445181630b8a163c094901b027e00b40a786730cea194c39886e906e60d048328e16829f047473b814f1e51058e2d6860d038a18e479287250eaa16e42f985131089002e0e286391e4a1c9c3af870f066e0cec2e38163000a002c0ec81dd0f161e240968eb92096406c08e86730cea194c3748b030ef20dbc6fc8d85056e37fa0b1c639038a3c94393875f0b86163c2c685c70e461c5c387832d02c6183c2628129203604fc01681712076228c794842501fe0dcc795811c82e300b426281031cee19cc32987030e620fc42978b03209504a61968191025a04a44518f291ec20fc41b9847682c718e40e28f250e4e1d7c2e385c30e461c5c387872b08b605c40ca81630282065c0968178832b071431c8f250e46116c09f8eb9032e05e674588a282e340ec45185d11e52065439c4163805a1634393870f0e560cb419b833b020639dc33986750ca61c0c374899907e21de42e8904b0e7201545818c0b06ee194209ec1c50c720cdc19c833d0fda1fc4096901b027e01cc065c113082a10e479287270ebe41142e340c785ae1f7c057405180a20b540b1872c80a3071431c8337067a031c20a84391e4a1c9c3af8051139e05040968870818f044c092813f02561fa2028c1c50c72116c1968337067a1b1c028813d018e04ac2d785a10ee2409409f85c303ba040424d84cb00a6044c0168e77082a19cc21c8e570d7a1cc4792875d01961c8c2989052818f18e4028813d0e1e07141968337067a1fa43c38125082a10e479287250dee031c081802d023a19cc33a86770ca61c0c374875707e2412c18589c309922ee42c78b0309420ad41eb83ae827b15cc2c685c2818f3ae443840518d8e1c3c0e2903b00a204fc095887080a3071431c845b066e0cf4089802d082a10e479287230e5e014407f811d0ce61af406388a302a621c4065c5af0b4209d42e140c7865a0cec19e898708a21fac3c187e902a23b3481240518e2e10e4016833b067a3ca4451898708a21fac3f687e920a6171c2d08311204a090c262810100a207ec08e86770d45030e3eb88b7038a18fc06184391e4a1c9c391867d0e1e031c3fd8451115a05c43eb8719038a22dc22d88a72076032c1f7886d027a007c16b8873203505c63fd815305f621fa063c33b067a031c0a58149115a261c43f40c78fae071445b863f018610e479287270e1e19f439180c7022a045c09ec7d70e3222dc0e2878d08b60cb4453904b019621b451b801f11420c3416b834b0cbe406c0608e5b2079032e189865f017e032c2cd40c7838a18fc21c8ef31e49030e3eb8719116e18fc0e2878d08a6116c1968337067a105408981250ff6133c39387250cfa1c3c2ee86e30bee05c41ea813f027a0b5c015801f10da0c4c45387e52076030c05f80c707de05e238cc12d114d0f56371833906760cf445687971fda10bc43f81a90b96188c1878ef707aa007c45388a10f6621b2371c14302963fb445645f788921fea229c4531059133e31f81c50fc5114e2c585f70812114c00f81cb0dc61c643da87ed05ae133a38cc33b067a357c22585bb05ae172c2e8842f0f9d1b8e19d833d0ff2112c2dd85cb0ba210bc45544538bee10242c5833b067a1e7c21786e30e9a02bc3688efb0e4a1cbc3aa86e10e321db422982d70f9d1d362c5874c8f3f162c2e5879f1fda1b8c2dd47ed8b5a1fc23cfc6230b9618e422d83390676050c0d483d50f3e112c3da87f90fce1fc43f781c506261ece09685ad0d211e7e2e5858b0b751a4629a86908e9b0cec19e85bb0b96174c2e8842f0e8f0bd443d45f78b16102422385f71df6) (q (ReplayFast.packedGroup 6 0x259a1bcc00506f10dde00285e682bf00140af4373800a263a1b8c0050b09055e0028156823f001408f436f800a3e321a9c0050f790d2e0028542867b00143e5433b800a410219cc005205d0cde0028e96865b00147654325800a3c12191c0051de10c760028e44862300142ed430d800a394a013c005004d0c2e002849485cf0b9c1118cb285cf347c1128c9e85cb0b6c3ba812884e7188c2b4415d837e09ca0a9c15d02a5092625582488397193474340838396020a170c1c712390b465ad8170856b2d240b8427f8122140a13ac005047a05c477f42738c72173a131c639147d096e29f8968849f0b5c3b442438c72203a113c44715b907ee0dc885c83bb0b4467c41999e5a093a0cbc8f51a61065606986f4832304b440840c58c8603120c7c2e1107905ce31c846e82e3201440d81910b9205cc0b883df031e1eb20c8c805032217243c941918322037c40281e103c639d440681df0902008c24781e3002a0c0418180ad0ffe146c1164191903607244028191031e20820b8c17103c2078c73a889c832309ac43a418f83c2078c73a41778c760c8a0b9c80502e205dc0b987a882ef20140b883e907c222620b9c3dd0f4505c606e8547044d058e16382c50c32264a09fc165027d054e13f82f2829f23042588ddd070e373209fc1e503c617ac17940e9837e11241f280e881970bec10f40c7894e0d02062c1c907d22ff2028c44700a1030e04f820f195d02be31c8f2480c3018471340a58006159a030ce35070e38ea028c5f91dbe3bea00fc4610d21002e0438766800b0014458800500a21ec4052889f07be018400f886b0faa07040058263115609cc37940a5814a143445740a5800a01443d880a50c16245c062889e814b0184057800500a21ec400587290a46029444f83e5018602841a940c3800a01443d88061003e21ac05f87d503820ce419d80eb010e0f32052c7230df60014030801f10d601443d8800b04c622ac1ef8bb080c300144588051000a0294061889f0f6201841f480c58a1a22d2052c00500a21ec406088b107be018618680050faa002c13188ab0c8e05cc45280610ff1014600288b1014a0144435801f063a1ddc7214051800a124423f848d090e210405280050faa071402880af0c8e213c12c8ee4814b001419c833b0fc20f5c44f40518606002a012c1c51e350016409800b04c60ce419d8177000a1f3c3da80510df61c5c3e8843f037e009439285dd0dee029400180c7018a15343e440c58f02124423f848d065a121c06287ba814b1ed43c780a104c61f3c0b687b480a3002c13187cf0e461f44012c63f0e2500160bb800b04c60cdc19e812d0b4600143f981b9004a19ec3918051082a044c0ee405184c610e423588a8804b002c1318177000a1fcc0dc812d08be1c2c0128051112e28dc42f83130cbe052417e887a80a340ec13188a90bde0f5c0ca863f037204b478d88670e3e04544cc849b0e061d4447f4025a09640ec0058263000a1e2c0bb87f3025a16b422f85ef066e0664454863f004a40a4393872b0cfa014444b83c30e7215d40ca8197208e044c08a817080a328dc12d816310bd009605c833906760ef41e78896800b002c09680050322005e16b84ba800b01440bb85ad08be002c2f7832d002e19ec33e867f0e161b6c3b1903b20960fb402a802501be0654065830d0c82170c2e3849b0992063c2ca87510eae1d4c33386f100f22e94002852b0e62175c39c40258e1640ec1f6904b0b5a17bc0a781910c820b5c19285c30b8e126c2ca87530de22e9413587aa802f01cc028800b025a05dc22f80170322053c2d18337067a0c3416b871d0226105421c87f50f56052c052868b0bba413a00bc177004a005c81b40cb8322002a028c00b0b4604b40bb85ad066e0ce419e863f038a014412d8153032e0654065813e832f01cc80d83030eed054e0e2863f025a117c33d867d0e161c9c81d904b08d640a4389842303f61fbc1de868880a305dc00581c50c7e04b422f8197022601448148153029627ba028c24300a21e42121c1c50c7e04b438987270cfa07760ca813e832f071431f85a3025a117c19b833d082a10e423587270e1e412c0a9819703ba0ce419d80b9077a0f3c1f287a482a71c8c3c881fb02a6197c06080bf0fde28dc3f3415382a60bf43f541fb861a0c4c00f87e6832f071419b85a3067a105421c846b0e4e1c3c81d83ef07da18fc096814b032e07763f2830d061e0c4c00f80af05ea21520cbc1c5066e168c19e8415087211ac393870f209617bc432877f02e2065616b8191860602ba0b8c059038a04b42d6832d02e2219c38f81170936063c7fb8594831f126c32c876082f3192c7db4177801605ce22a8337067a168c51e40c787ca0f5c063878e82e30cdc19e863f038a2bac09f858b0cfa1054393868280a30fa41ef80510fed053e0dc81c10f2104a664d8128827b3634694822b1b8504a66c68d29045232f2028c50d0fdd002e00580510fea04a44548451146504a6028800b0fea22cc45886350fa2124423f848d090e107c37e844f0252182419085b10db2144c6b5412983861822061c7b1113e02fc17340a5818202fc236405182ce11fc24683370676148448c81bc80170cdc19d833d08a6030c005816700a202944c38457082a044c09e88ab0562053c05740a580a2030c005844b0c72) (ReplayFast.packedGroup 6 0x12b416f433382ee246a198ccbf1b960e346e4432f9fa61d246f083871ba104c60988110865301ac0338034863b1c8476380c685c70374760429d8bfa1482105c315057a0aec0eb8097006907c61c0837f0a0210ca000c00107d9030e00080c280d3000403441e380020eea0edc00109e9075e0008328800b000400241d5800215120dac001132106ce000894e835f00041e441a58002160a0c7c0010af505de000876a82d3000458041418002178208ec0010b01042e000833680bf000402f410980020c72083c0011dad03fe00087b881e7000473c408580023a5202dc001020d01660008630806b00040da402b81260f545a14023893610842c9400d81fe05a408e4001806a008c006829d000100360068b9f0001008e015803b00b2008c214849d0681016637386f100b10006000802b070e0e74231846517222eb45c04059800200ac006846502160da42148109093a138a000c02b001a0da4214849d06be308c577807302ee000422c840b16ba00ec198840907f60d046228c3d0dca1bb4374856f0206194c38186790e8a0fc44cc811d17ee23fc20c814b0372050433d87170cbe3d8c02c83c10ec100d634f802b835e00d4006835f181230440158c0f077211945ea808500b62b52042cc11001a0d7c604802b181e0ee401a846507c6282202dc55706d210a201ac00d0c5a18747ec402b98222fac59b8c1b074a2ca2011c369001b003401a8023035e2dea011c00d006a2bdc1718b17031e10a41ae8b7d00aa0d845a2832f00562b9c0bb800103660694232840907f62e545c484a703b6031c0818f1110021b9437686e900b604e438186790e8a2dbc01183f31cee23fc738814b0ba218d45c08b8501e602141df80e30f4219420c7c361168a0cfc015838e806b1a7c0bb8001006a063c205820a831f0d8c1b08b56806b0e5401781d705c600340bb800108c611940ea8bad035e2ca46078333010a10241fd8c1f182612a408180350852078c0c7403588ca118c5d68c0f06660d746048055186e00d20eac1770002118c204840707f62ca460d8c1f1c5a304c0f881d502061a5c5bb87450da50e560bb8001072a101c57f439585c62bcc1c983ab160a2fac587438f82ee00042318b7b093a10241fd8779172a2e2437686e903b6040c33c87450b2a105c08e436182ee102c000433182ee00047888c3d0806311c622839517e10b8e0bb80010366069407c8fac83ef00bc34041af82ee101c000400d801a05dc1fd8000801b0a5c0068c0302ee00042318331052e0034603856f080e2fec253840b03ee031c37487450b2a17bc1d68b52801b0b8c0bb8001080e0e3c19881af08520a74006893f0cd216fc3768779183d06be14b862d035e18740d2862909660d84791832b0ace1dd477682ca86c30cc40bb8001080e0fec20582e306c20e3c0d981a501e610fc07188ba887f2c4c5948b41164610921b0cb5d188a30f42c88c1085c705dc000840b080e0e3c198829702760b8c14e8b5706ba129c5ac805517320d845ae438f86622c4414b8177000206cc30e81a508ca101c1fd840b03ee2bfc5848af5094e040c2b7832b1dd20e3c07c8b0705ae10f646e89ff08570f7c4fc4425894e39ba210c73d0ea50a7e2b882ad053e397c5fb43ad82061bb433c879d02390e562538f08871f2bfc7528b1086c3039c5a7433182ee1024000407b92b61de2006c02d00f6010400642e3980e2d9c09d8b1083ef07dc01d803115e907de5ab802d15fd076e2b785711712311c5ba400d80a600320e0cb610411009609680248337122c23e851c82ef05dc0e0819b03ed07061c7819b071230420cdc36302ee066c1c4838f182205dc0cd81c107120d9458341c1881a11c4214817703360e241fe8c45187a1084081856f13321c24381869b0ea220f45fb8b85052e30020bbcbeb02ed066e0fb8365033630b40e084fb1792076c276842902122c141ab840d081e0ff46108c3b041630bc198849b0ade00b439986bf0de2198c5de41c18382066c168c4b70a3907060e08bf883c7014c02a800c8383078c232846303820df41b181f7981e0e6c61641e3871e0e24316861d03c50706316861d03820e241c781e383c630420e0c1c109f230b41cd8c0f0c5a18740f1c3630ad1077e0078c5083ab15bc2b88c13188e2fb20e0c1770337066c1d083951859066e61c8389188505de23184651d5205dc1d083ad165d05de59e83a318850546069836107a505360088eb6827f2514171820681870c54326858280ef0b3c343877480eb04ec3a1402382060fc200ec09f2009005600a801d105500563ff82d10f2605c401181e3002a0bf41838809015a030c3ed401d8f261edc0e08191003a005404087ff05a205c405f87850626077c0ea81e3027e1f6c18082fb101a20244b58177041e1b7c36c8c711b2a345c0cd86a901c601d403b8151029a08e432d86990f7d04fe3c981c103221ffc1688171017e0c4c04f896b027e0bd40fb8808827f059c2f7880d06121b3c09f881488470f94036441f839203aa091c5dd024501b62238f4680d301b4034421d8136141410e43ef81b6009a1f6c2f3036a091c78e43e182963ca41db859e87ab024c02480b1165612dc27c8521120e14721e1c10307e502260478088877b174421e87350e4602ba1ddc4d509b1001600289a2875f00147f74399800a))) (q (ReplayFast.packedGroup 6 0x192400185688383185c1394037838200dc07a41c180023d120acceab08f229120a0c9d113be25c40ae89d880d726cc4ce844d152500de0358d13006d01ae0358037008e074418a866d035e40e2035c00100d63d12097c00f20060ca2035c0370606147c01b81d1062a00043368599035e1d6c035821909ae065a07fc25d07b22752035c2f5006d019e31082eb059900de0008d1c801304bc1188c688003002401b80670a7a39d403580ff1f46000207fc649021217f407f406b8aca019a000c03700ce39d403582011e9214f479781ad034206a4000406b801200dc0338e7516c23b62033c0670606021c01b8009009a094428f8ee11cc603540268c591acd002601b800900d6050479781a105b22ea20a0c06b0606147c01b80871cc606b40d08f55001201ac18082d906561864164828b0f3101ae033856500ce002403581098a7a08f40b8831b0a2a192428b85fd015b124402c406b806e019c79781ad034206a40048e75040214f47a48001863615a430b826f04ee0002033c037097a01360438f54801300dc004808704a2398c6cd806706060824056886f00d6359c026836a815b07044cb406b80120c0401b80871cc60354004806b04a2366c056804906d501ae18d80d11d7a0744748825303aa003c0be845c801300dc0048d891cea3cbc033820909b6121423c806b021200dc79681ee821300dc73a831b089e17f4084406b8eea0b6c01b80091b1239d479780670412136c0d4853d028201ac09481c105163c3c30b82f280d7002417d80b2801300dc11e8171063603447aa8ebd04a6188c004800f00d60cb40ac81fb02ee05f461441fb80060c220acc1fb02b211720fdc27d05e5032e2418ed8806f00dc18080ca8037006400d4037819600dc13482f51da212340fd426987ee02ca0fdc0cb092e3a4401b8565041a1b04181830104ce140434786c503f61c8c36682f51f4e404c13488da892f0fdc68980ca88ab0c9c105442b85ea27ca209c2f508250fde56b80ca87c306b4177c8f705950b76184845707f6261a065c0cb006e1592065c0cb097a034416e81cd01ed032e04882dd019612f406888028197024425e82dd015608f40b881cd063603440be8035061a360c24180ca85bb0bbc01b82dd07ed0bbe17782dd85ba0bf404880b5007e01241b584b113550b7601b82dd07c20fde1af900d09ae195c3bd804d03790f8616e82ef81ea12f216ec30905de085410b8037016a246c0238049097a0344043864f0562169426042b1847a05c418d805904aa124426d820884cf22ec134893c824310ac46e403789f600dc17e85ff0bfa0c0c7da801904ce048425e4267847a05c418d853d0a2e13d4493412185fa3ed4008892500323b4404b85fd0c0a10d44348307060617fc27d823d02e20c6c001821b00b2041c10484910a2e099c0908fe709ae3f7a133c99f13fd048639b844904ce25da01bc51f0a7a3e8c01b812105f609be7f381ef8a0626d412681ef04ca22ec61888e483df23744f584c513f1048601b84fb0a4212e425d812081d303040744121936a048413288e5119a0ac445d4121816623741f28455193e1a7c66d403781a200dc17d81cd10d203da01bc51f04de0d7c5cd86571df2018c5b08ed90a7a15a430b861909f6148425a84b9092e152c25d809706120ba410a830905ba143406f823d02e201fc213802706720c34090811107ee0b3c1f5803712fe27fc50a844d07c100de0f784a10c0600da137c51f0a7a15a431984fb0a4212d425c84970a9612ec137432186d60d1c26689ad12c62b3c56584491e4a1c9c4d88abe84df03d47288427008a0c2417482a9059e00a406f850d06120b74266823d06d60d1c0f789ff143a24ec19086db0e1e412c50741ef83de296c4bb41ef9abe07bc137450d930a28144a08a250562287a281ca0504ca239a280c8e104d2286a0ddc1bf0376238227ac059020e124410441d383a60b6c15d803489db35246a283b91a8d138e05883fb0315039607280e718b6088c62e44d9850a0bca26ac4f7099f1794185401b801e006a262c1c91a4512ee25b8b6c89633f9c78044a3834a1052250c9b31f8107be35a86bb0d6e1af43758695068207bc6ad8d3d185633da140c28105e617a418541838306074a24ac2ed02fa0c22248c5b50b660c2a246c3650379051e0a38586890f0f8c1f284048903381c1188d4488ff0bf47f3447799a608bc6a4447184360942237c021026908966908225194511b66a482231b3d11ae6a782231b45025e17680971f69119e183851e88cb1a7c66e44638bfa17fc02c41b18a82032a0d1c1a3036203e2121c9f313b6260450d8243144501762df849b00b9118632b81bc88bf02645a1445d91ae2e1a22cc5b703b51156132809f12ed114e26d87ae889f1924043856286ef07d40c3811d0582076c185437188ae0ddc5e641578412055c18680348037006c1b8443f809214f457684298162394405a442186ba403220cc1350069105e02480b0881311e424184a28807074407b43f380a6132c5d943f191fa27e21f6c1af01610f564bb825912e109861308de88793057c21943c18bfa05a21dfc1a3036203da1ddc377085d0eb630c86270acd0e563128434871f17346ec437f9a6a365c1158dee86c312a45dd4197984a065a173cf85013a0b9c69882291b290cde1bb843485bf) (q (ReplayFast.packedGroup 6 0x10b42094153808a021c32e876700c3011400080871d5a2d1c25e806105b60a141ae856705c618644da815702a6093461241579ffa399a030c045010e2d1c576806502a212f400083691d5a00241ae83630ace0b8c32489b50a0602cc0c48657088e144c0304153863609fc12380590c92212424a81b282a30544132893482a3011445d40ff8c9a23aa064c18f094502ae26c830880d712b43588eed0bfe26ac18a806a808b00041b4804501e901ae06486b0808b000403580450156021c2168f5515da2d52022c06b15ae02ac03580450636021c4d582db1eaa0af413f864f00b102ae035831b01a2172477c8f490122000426980450ad602ac13f853d123603fc229864900b102ae0e6817d015605dc0ab40ff80d60c6c02280010a7a3d2413f8ef909a6172406882cf013a246c104889308a6115402c8309092a18cc14d821709d20c2c2c4815106ba2e6c7518337099a143407f89fd13fe40fc4fc415187ea115a07fc4a10a2607fc4bf40c987823b6a054c07d1f01019e7b5802700ce054a035c06b1a3a074402280011d5a0b6418082f50606021c83486b102a2065c4b580ff034d01ae0358045019202a40c4817d015600040e68561095a0c0418382b51b4e0b6c52a8ae914261484186831909ee13e40ed875b1ece169c12183f0828f135404282b905e503260648303000201ac2b0831516c212b4290848b008a049e16c8458819300040358561201212b402282b505b60a1418c827112363dac27380c9057e0862064c2cd0d921884192826e811327c42e98a1e80d7002c3508089008a0004043806b0ace0a142698f73128a19242cc81cd04dd01ae6d380870ace0a1457486330c3207140354089808a2c948348eb509060ba43b3856715d218cc30c82fb0da204fc035cda714aa0b6c167800109be0b34044884b0cd901160228ad700020114343842d164a07447db861b02a205e43588ead184a01ac0c282630e0d01ae00083690002011434381790d6210b45928fb70c2e16640f98263051a0bcc093404580d6034418d82b5000201140e680a902fa02ac064825503623af2022c001008a12b403581471eaa3d24736414780d601144d08001095a1474022827f00d6268400084ad01a214f42b0891b056101160a3806b00023ab40228f2d09ae3092022c14700023ab404880b5008a26ac269800109d610b4257818d043d051e0358f4904fe0004756800109d2139c15a8f491d0e1924184821706160ba430c859d04460aa2064c4d30652055a044c9d704b227ea035cd1d056a0004756806b008a0614044828d016a246c0488093054a3dac06483f109ce13a40a382690bfa1454192827d044710042c44147810e0ad40008ead0446051c3ba406b9b4e347415a80011d5a027403581cd015206240be8ae9046215842af84ad2012139c0a88a5507e22d0c19b8279142617f428a827d04e6016213ecd1d15d20ad4248807707ae11b213cc1c5048618342bb42438c7e071422d800109be093c12183130a6a0ef44fe4243a07e29ca118cd1d00d602ac05481cd1b4e0ad40008ead09ce021c09f856702a218641f8836f04c601dc10e895106ba13b42408231048501ae68e82b500023ab404e806b0ac2157c80484e704e209a41928211023a09ce0d1836703f109a668e800109ce12b42af8561056a0c2429085e9010a0bcc245826884e335a42cc42699a3a000427382770b6d01ae6d3806b04c700047568369001101ae68e86a1056a00047568091164a41a475a821d05da0ba405a848308f6159c064803f0c32192457484cd07e219b41648a1306ba0dc403b82a909da3df42c5823100d617ea12ec13b0ca9051e16282c7061a188424880930a0d002600482230276051a121c3b91c15021618b8059010a133a10cc0f303b60a72035c9b300d6086412c844d134d08be1c38ce4806f17ac6ac4001800200dc11785650cb9088e1218da104463532121c231055d08be01b800104d2000401b851f0253021c7d18b46806f00dc2b281290002347418080011a3a0bd4093c243024e097428789de834f07cc5108a2313e6276c4f28981141218d418781490ba604ac2d781b90d2104a600083031a3900de04380370bfe0c0c0944141835e02d2094c0010ad2347201bc1a7006e1a1c28f4127848609740a04037800200dc03f81a714aa369c0438d1d15d215a430f81270dae18640788129043a13ec6b182c9097624c42724129800229540948d6f05c9049e0009009006e03b4077835f1a3a2e6c1f88a130a1201cc5b0813f15f600d4093801713a60f5c131894b0b7e2e0a0d3c087034e3e8c28f41a7810e00dc03f807d0002347415a82db038215a4142861901fa0b342048f7281fb0c640d381ad0dae0014804826e806f00dc2b2822f000203f4134c303168d08be01b800101fa09a45a34225803211ba094c953044a16fc0944225844a088c1178cb484df0bcc18442199596096454940fd806e159407a82190156249410c80ab060e14640e680f9067603f4000817d16c2068c336833306023de41f88185154240240b3835506d60ff42068111050a09e43ba84ed08d6088c254828919f909a63268fa312aa13ba10cc0370aca03d401b8219010e3e8a10cc03703aa000480480370612284c1ea81c10b320bcc13882770002369c52a877515d21b2c6af89e083ab) (ReplayFast.packedGroup 6 0x24aa022ccbd1b7a0e7c6db401186ca004403e827102ee070407680ef007e0244097861b0c5e14f401a8135008a14640028e4b01fa09dc0fd4135812204bc008853b154203bc13880ed0c5e00d403e817906021df409a412f802201f41388177038203b4077803f012200047d185690c3e192401a851902f601dc16d8dbd1b6e0e1c1cd8dbb025e36fa0bdc30d000a2bb4184827701f905e6000807705b605e20b1c3871b7500461b280110dae14f4495862705de004429b853d0002058c2018e410baa0084173416386be05ea022c17703a900461af809102ee0f1436b8fa30ad219240b184b708f601fc03e8b610a3201140008b9b02f60bbc7b980d112860014008418f9986372c1d48de482f72e6c03b82e505b6195c272416396c214845b689a11ee6058a0bbc09102ee05ec18a84ad0a42122c06a80f30ac22d847db82d90b6d05ee0bb82b3012212b4000817b0312148427c8363029d05ee04882b302ee0da42cc8309095a000406f80d50a422d845b680ab05e6268409f8277051e01dc63b8d291ae623e46e2417786060c1c0bb41799b7a36ec1c38db682ef0acc048860504e217f42af8561118e05dc0d1816900b20364192857f086607a400082db00ee36fc6de83891b7505de1598091118e1df448d800106ce18141cc814e82c70bbc1724153800232fc69582291b1d0246048856482a3127c4654147861209dc179411f800235c468740e5893e00bc4e24075805a01d2048c35d17360d8c000809105663ab469c8de909ce037c6e8832f09560e6c32b8def1e92062409f8f3f01c902461ae8b9b023e139c15980911e9204fa048c4e7056600040488657065e04fc0248367085104f6728813e823f0d8c08f412f83123cf208fc2b31d5a047c097839d014904be097811f05663ab4000839d1a5504be08f8ef9043a0da406f839d0716321c4648d84823f0acc75681971df20874000832e823b0c241428036814b0004052410986320c2c248811d148903fe50f8883140902960528dd081cf000447d40e59a7235f44658c7e81c30d541b54045a0da011206cc5150a2e0c4405640d58bfa13dc29040a580021aca04ac649014901ae000813c80cb192428b8372808b00045e0900b16390086198839f070e330200cc95f1592412c55e401185ba053a004c4a511d10006000800900d600041b4801900420b6400840218002002400884ad06062e7400084e700220c54004856100c9006600c8011004200040048561008a0cac0d0835d1d82025417380e502f5025600080090022139c2568303173a0252061c2d511b102560088001051600640048561065606847978eb1001e3dac0b1831500cb12b4022801508b20c2a00cc0090002004425683150186019404b83270366025400c8fb48187019400484fb00220c54000855f0ac212b402280151752067c0d08e6709a60c2c08e80c309220b22061c01100ca000400484ad09f6006409740658012004400084ad1f4a006617c8b6c80230024000855f0ac212b4022801501ce0044273829900323cbc73a81a9035a03642be810906ee0b2431082f3023e0c2200cc0010022039c004855f008a006400d8eea8033002427d80970002039c25680d500ca07d4000815100320044150811301ce0c6c01087750afa11dc6308329018606dc095875920490356000801106c60544004856101ce157c0228015095a139c00c82a10226008426f8471010a169c248824f0eea11dc630890b208e26d2061c04511b10046000836301ce008400480010abe15842568045002a139c0a880111e5e39d40d481a1035a035406c857d06ee04240618369009e09d4140811109c60c22061c045002a00040738f2f01b239d42be80090ac2157c27384ad06ee06b479680190042137c14b80f10592169c12788dd13f2028c07083db18c5004600084e701ce0c6c004855f0ac212b4022801509f60c2c08e818f00220aa416d806582122db2008c001001212b475880111f6a0bf45b64061895a1482010c0090002157c256804501fe2bb420b806502a600847d6856100c20c6c2af84ad002a05dc6fd8f2f1cea2ea40d480d9066e15f42298109028e03cc0ed80c30bd9018626884d300c1054e000804501fe0c6c27380090abe2bb403284171f5a1584256801502f2076c0a94179808a005407f8009000212b42b0855f1f5a0c6c576841700ca139c0bb8e751e5e03642be837702120d7417181a90c420bcc0f7417789f6054e064830a80c301840da40ff81ce011468940c3862a030c0c7841481cf01145a3406184fe39d2010c4f90481006602289a511c9002e18d81d700220064010857d075d002600480ff008a00041b48c6500c21dec073800b06ba4034486406180c2072c005412f843e249c269894c81ff021c030800b000212cc75882f50022072c2168eed14c5018600480ff008a00041b48c65001612f40a8835d0ef60b8c073806081ff002c02284bd02a200240008297173e0a841ae82e3008a26d4030826501c2048463182331921038607080e719a604ec6494061808a26d447288dd049a30c2005c0450cba002c5a34009800201140438061062a054c004832701fe094409782d90af903fe03081530002072c0bb4009808a021c0a98aed00ca018400083691d5a03fc731800903422ea413340ff8002018402280ff02ef)))) (q (q (ReplayFast.packedGroup 6 0xcba07bc1e1057603da0a9c073003600fc0768153029a002c183851f02aa1dd46e08dbd1b86153c62541558016001441388210f6e20440c7880c82a7059c00582db063200140f2829b0462082c41388210f6e2044406855503dd053618c877517a10206040801a81e312f47338b4680c7018c75e40cb86320c341c2803502aa115a056c0871eaa079a03fccdb072e3862028c98b07ca0f8c471404d9b9608d46984043885a24ca010c2390439006e1b2804d06be010c00d802100a201cc0de8087015a01fc03e8fb715ae100c06589690c320874066847b01d220d426b8228815b0d7c1808303037a05ac000865d010e1b14360900d128610b429985bf138e272411389cc809b067c021c22300430084056835f009a01440a94021815a0d7c026802100a2010c0a6825e815b01340cf4091863202b2026c0f100430144010809106be01320a9c08703ce3d540a6d00d08c100860a6802106be006c028808703ce05e44b489468043014400d80210a3e080c022809b02a505360a6801b00a212f4101c51f004201145a1847f048a054e2ac815305ce0e7c1cd86051989032e4f484028037090c000801b05b201441b48247037a14cc0658ad7040608744e489b90aa2155c1308daa8197021c0a6865d047625940658942848f088c00d42438036088c0cf404d837a12f402681e6847728a4806404da01a195c026401b80a208ec1af82db0632021c0f384bd1356006c7aa845312d21184120c1ff0a3d08ee14b809180a2067c010851f05fa3b44048418f8c8a07ba048c605031e02447a0839b02a5087e49e821f140108e68068656846f189c3118589069508661fa83ba8087010c10c825e846725bc4e389cd02ba26f2118cdcf1b6a37d40198d06845f0d2c1e9422985ce240a111c05116bd087e16b8a2084333b8478b420b9b9636c46f580331a05081616b893680c74154031820301a2094a0ffc00308c504a6005812883f700041bf41f380020e3a0f7c2d71a21075e000876483ab000411d403380760c72006c0330019074e0008238836b000411b41b3837e3a020d8c03d2065055e2e4801481fb145c28a800b002a0c2a074cebb0671025e1e8853880a3002c0a68c5906ca0da4005814d00a23e8c29d84fd01d1014604b805101d3021c010405180a2025c07482db06d20f1420d800b0366055c13b847080a3025c07482db06d2070420d800b029a142407e82b70ad219245b08f7303623cbc0d482f30042000402889cc83630b6c18c800b1f6a091c17d82ed03a5025e005814d08362d0c07483690a7615a43248b61012e0b6c1e2835f07c23b0204bc00b05b60c6420d8f7305c603740cc8fe705f6025c0e940e986ca0da4005814d00e606c4326832b1f46073c29d84fd01d106c6005814d036214ec29e84fd03672d1c01041b188360da42b4864916c2002c0a6835f03622d0c0bc41b1878a002c56d8ec105c606b41038b4705961dd402240e9804200044e588d5138e27044b7863f01d105e6272802100021562010c0210662376c1c98cc2810300fc628808082ef05e40bb41ab874e37920d3c2c91d760c3203bc0111c6233a41c98e1e802301dc008419f833e332479d8cc2833f067c6e583ab1bd1067e1d2839f1ba105e60bc839b074238120bdc9ff143a0b5c49d40a9815236720bcce111c020e9c70640a99bfa02a46bf412b825e04ac1d18cce82ef384c701839d1c1905261d58b1c825704bc70141078c7631343b64095834a0eea00fcbcd08ad00460bb8ec9045d002e008800b13761ffc0838095003d002e008892d1396002c34389bf0386041c26f82d2820f075400f40a9847e09b200fc00b0d0e00444df892d139a272c36a89c6801704ac0e880a903a2193400f81e1020e114c7a4853d01a23c84105800a8257007c09581e103aa025416d410783ea061c4a28f6b0382041a095c01f03ea061c0f082cf00220b6c4b681cd015204ac0688e5100fe0012095c01f1ed625145b08564803f04ac00f830305b600443ff80958632000c32484e701b2025200fc011003e24b416c89bf139604ac16789c712da0734482883282570754095801e81ef0c6407b8005028104ae00889cd0aca142416782d9137e271c6af805105f625ba00fcef9002226e400882db003e0c0c46989c0803f004449689bb02560c4c4e582db0b5e0bd41818301137a27344b785d30c6a06e40a4801e82630fec20581308123271c468844708922734183896e80a3271c4df89bd0c720142008c091002212e441a41779c3e3b2466e415f82be10c209fc1ab072904f621d844912f904d62238178815f0a940fc407787460e241cd8cd880bf017c20c4019942a110c4bf401180ee00440bb8019063203d41e285990cda10fc19982ef01220e4409f8a270ad1006603b80190c9a392a00cc077002205dc1b583470122142400083c501ea19b404e82ef0a72137409e8f21086e3d2426683090c660834174823905921aac35786ad059e1c3c39586dd063e0c8400c8447015d01de008817700ee024409a8b610c9a234c0e88b4b0a320dcc05484b701c105e6226897e80ef0b6c03b801102ee00042a580df18ee3704694849f005e03941f98db91b3635ca09ac303002205dc16d864900ee00042a580df18ee3704694849f005e0fcc21b8569040a35ca097c56d1c1a0e7c66a40fd8a7a) (q (ReplayFast.packedGroup 6 0x82013cfad052e013c0c182db06d60054184831916c200dc22b82dd03f63abc0b2809b0196009a026cb4b0c9a00547d1830106e614ec04380b30972063c02641fb823a115a0f7cd011b5e22fc6954037806e0c220f2c3690021078e2208ac0839f10ec56241cb826a072c4c24121824226cc4db8441135d072e2248a1e837b0d4411741b386d614e400840d9863203620d7c33303bd0676000891e803b000400e4121889204820bbc4ff02ed064600a800b1041019e186806681b3192406c406580ca15920bcc5270a521cc2019cdcd1a0a00cc6d9404d809a05146614177849639020b5cf5303a5055e0ab83e307ca23c20abc8ef07ce296209fc92f13ba0b5c4e94121889a048204ac485027e025206dc3d10a72036a0a9c5ad025a0a1c20e412f80b62f7205cc0b90492356c24d8d568243110c570410b944a2874225898281b70f3c1e680db0721016e243805a821312244908cbf0736330a079cc6718f231d40198c8080b7016c48883d90809035e06b83ee81870f4c06b8382803304f400c40b9849212a424f8e2a8153056c21840a3a01a366c0a0403788ae0fec01b401d8392007203dc63f1dde18fc2e0407593fe27c450a8a1d11c2190444483b71ee900de01b821d130d01ae2df849b00e901162d18e8280430f940e484690e4a1ca437b8523076a064420f836d01721bd2008c011008a002c03585590002008409780a3198e317c654807b197d0086022806b02f60084005812f1e46156400083e5010b34c4039c69f1b9501ae010850902ae004401080010c9a0cac0d08e67039e1424022800b078a0dac7d1882f068e14ec06140218aca004602280210abe12b42b084e700d6004400580150eea01cc73a810909f205e2008c30106560c0c0ce801080e7002c00a84fb010a086a035c0210a12011403581570ab101ae2738561095a157c0058015000201ac3ba8fad015239d403940a9a012078c4344073821213e40a7406b8ac2002c4754021808a139c27483ad06ba00840398001033d00861d6804500e6000402283ad1d5601cc0058021032e02947d6839b03f500860358dcb004238ca039c5591f661934417406b875a002c00a80730eea05ec163827b02423b8c03540738c9a072c7e1404580e6002c0a9804500022352039c073021602a473a800b016604a46db8dbd07360e1c6df8dbb08a207a2054c0730216002c2a59009047a3fac0c781e480e705ac0398e75001602a45a380448153042c256807302d603541ae815309be002c2a5831501e6169c0228001015223cc45e88ef0ada315a0b5c0731cea042c2b0800b1f5a02cc0c0832b168e13ca039c10b095a05ac5b9807282d713ec256800b10d202cc17f852082bb237472188e0825726a446e410b82d6002c7d68176803f119465040118a4213dc27c801f0021030e181810b05ea0c0c09580c30366027c0de81af02ba27b20d9c98305aa25ca0d7c3df1f8e19ac29186fb0e5206bc2cb81b313bd07967078e011b02320c24e869c837b0c0c17a81bc8187030c472402780d2009a0f1c2170122124417882c68107020c3cd41bd93be27dc4738a0d145e287a0d7c9790b2e25c20c8c41f1f8e02fc4ea4121825e04841ef82051415063e12688cf11c105f678689c882c7271c46a896f139a26f40accf870365055e180830305ea08ca0aac3d301b63daa0a9cc6110c236f20a6c303043d051605380a3119905062a38140810b1244042414181ba095a097c8bb11ca0b5c46e412b93c60b5450e411f8d3e31aa085c001127622ec491894114c224da07bc4d30a1503be02c81e30b6d03a62588538812f025c78040b583861f0a047c34712b102061a5819480ff0ca47b5407d81a2390203bc511189501ce095812f1c0101ae1a583cc80c73b441e8405b87ce214a008c01100ee016c03f405f87ba293202dc3a9125100161b48004807f047c6be401b80160d240f34017830205f401a400586ca001400d808100fa017c04780ed01de002c01f8017062a0c0c085805b0542018c0138225035d018e1ad806a802f006c031800b0eea079c00b406381da03bc18d810b00c5005e00d8db7030a058a002c01b010203bc076805f0632016c03e808f0016001456b83031f6e1864150828d1d7629141cc886f08160cbc0008152800b006c02f808101da03bc03e83190216002c00280871cc6079a002c073000a203441387b70322005a002c01b010203b418c807d007e00140a68081003603bc076805f0632016c03e83990016147c302814e811f0a6402fc08100e602d41af805f0002002c04389690289017e02f801b010202d403e803f01ee000400581e706060c047db86190c2e03a40478093003e147c21a81410546054e6aa869f0aa627220a0c415165a056415440f7810201f400d803f01da0c640ab8005016a021c213405f8036020405a80ed01de01f401f829701ee0b6c180801b013a07e407680ef007e2bec3be805e81ef002c16c80f7135501ae3ff88270f6e201c16a806a816b050400d803f0602054c05a8093065d054e111814182aa020403e8153003605043ba8db702c736f401f8f3d02c505060aa808100fa054c0a0814d80361df44638399065d05060a6801b01de00fc791800b0282147c0ff82c304210556040807d05b6006c01f80ef0632054c005877d0282231c1cc82bf0482) (ReplayFast.packedGroup 6 0x31fc63e838b18f500ee252849f1be500d60118001007600fc01a8053007a35f201fc00101be00fc01e88cb1af100fe01780df0a9e0fcc068821d000200f41c58d76807b01f424181a1014500ee011807d090600040d0803500a6028c6bd403581be230a011c00101da034c06881a101be065c073802303ae00d40518539090607cc02a803b005e039403c854f0cc2194c5558ea31bc100ee01a81a10146120c0cb800101a6033469c838b070234ba01ac0ed01ce065c01181d70002002c06f803b03b2132c01a8d391a2e0e742a78499176e13c4052882303220fcc39d80490e620cec0168cf5051a043469385791a6500d606f81508047001c07680e7032e000406980d1019a06840d4800b01be01fc01d8053006a0d640f98023007a00bc03c86610ca60d346c9822b1bc100f604d8d388077000401f40358002034c066800b065e008e2168380800f00f40038bd106320c5416d400780462f941b18006804700d45e7828f006a2f3c0878bdf030e132c5f485bf0ade008a01ac187006a01745f44035881a001e0c3803b006a015c5e8808b05062c740038bcf011a2d3414f82a317d1022e0f680350171015e01a81ed052e015c05c8b1c80af027407b403580ae027404681f9052e00ec26f86250c3e18ac18a808b166600d2045c00b00ae2be4000803b030e0c6c0458bc3047e2ffc2ab8a2c80af189430f862b062a015c1df803481170c5400083190115015e01d84df166500ee01e80af00ae07b45a6803b020a2c7414181f915f22f3c151829717822fa45cf8bd1094e41ac2de8afc820b07b405cc39f17b902be02b808d015e2c740828be7017207b41d4839317c22f6430282de820b07b402b80af011a0522057c08d077e189430f862b062a00d40c381f50532079202bcbe5007b061c0fa831b062a0442003c187099607b414180af00ae07e401e874b011a1a4c59f8b211cae0ab400340f7811a07e2056c0550159001e239800703f9028e0518944812b121423e8218812305144b780a111a9018e74e84ad09f2002c2af8015000a003c048801100c6255c07b406382d212b400a830b0abe00440d28091012a3b4c8218062808703c402140ef83363a7419e8194810312dc08f8080819712dc08240c99d3e0de204ac5e3012a069422f8432811b04a40c280c906360c5412f862f1f06023409740c98c5e187c2b480b9830e07d418c831506d20d8c16d80108147034406540978092310203aca5111d901360e3831f0dbe19bc07580c1009a108c2208ad0809b2b4c21d8ad8806710ec2208a1e80530f340bb83ce804f000c06a401f8ab222e200bc17b07c6087a001cf2300060c1c302834515f6002c08f8f35024e246c005819b096e147424780a3161600141aa800b01be135c00c8074800717fc2fe809d024e18142f7800501be005c0018303060e0bf414c8297050a21a40fc84150172020c16d81ff01920aac2da804d0b32007c21a8f3d005200cc7858026803f07a41fc81950ee5005e17e8127013a1424002800b1616066c04b836b068e007c00b84b901460c1c48d8354802f002c58588690172037c75381a30b3219b40cc8083035e0d543ad81b7002e2404005817b043e04fc1098558812f049c002836b03ea061c0f0800b033617fc2fe8f01014612e404b89610796118c07782c10551007e0b887ff1012204441387b7041e007c8254129800a068a093c00b0085028e00580a2823f13e416840c381862eb2088c01b168d03ce3258649097903c60058363001d03a61ab83cc81c7040c01684c90ca61c0c0bc873116060f0c1ba8e5b078d035e3a786df0cde1c0458d80ea81ab001407a40cb800a03e2058c0b10c863292058ca1b0c7a287203bc07702f902b603c87410d71028e28e84f90101013605c804c813302646f3409b871634ba04ccd3118fa244c6ea404d809a005c487869f1226371a031c0630145020e00580ac80eb38e46478e2f12263582038c099070101a60be82328013002469c84991a6d019e33e870f1ed20d3c8254065835a044406b405987363742026cd370d3e373a01bc605021100d6043825f06360162013c69f1a4e3c4c69d4021888e073a00fc70d0d52074a00bc11f18f1004e0f88430801f004c007860506060c1c25e80b30211004e28f800f8536001400780150026139c2af80d905b60c0c0074013801e192400a836b086e01942b4853906060b6c36481330761003e002800f06ba003c273801705b20c64009828505320a5c2af8561095a137c167806116da035427c81db1cea0f342d382bf168e007c0b3820b087a020c48a401f802a0c240a380b303520584027807100cd005e2b082db00c22d2c00b40138abe15840098060802f0c54093401383ea061c27d81db057a03da007c299004210540098167009a0b6c155836b16c2003c14282fb003e077c43483b106aa02340588029002e0504094820b004e0e6c019c1ef1ba5009e0198df0802f0c6415d85391d5e005a00fc2db0f9a007c1e282ee803f03a41b540138042013414b80b3145614340a28135003d003e5a58b61124a12e40078013166214841aa83f909f213dc7f14021809a0b6c14b8299050a060c7d6804f004e05fc17d831906d601a40b38439059e142400a845102620ec45b0835501ae25d401a836d1da20aec0a080f1025601d410580f301c6))) (q (q (ReplayFast.packedGroup 6 0x2892017c02d07ca2392016c00b07c62882011c02301e9001e27c85210a3a17fc003400d803600260068d0308020022006c00518fa00b409d8dbd052e0034698836300e500360028c7d005a04ec6de8139026e00241f58bdb1bce0a5c698803d005e19d46ea8035107a02640fb86930ca6419c581903b01821c4438a852300e20034075402f86ae0212016c02d1a6200241fe8072805b00e433a800518fa00b40178293023604046d8402f800a31f40168deb0226010401786ed0cd200c40308de6808337ac0028357052e0d8c6de8de70b7e026a01cc039007b1ba434b800518fa34c401e883d00b900f60d88dca80731ba4332800518fa00b41518deb005e0d5c14b8dd5008236f2017c0c71b95002600280091bd610340188de7005e0d7463e84111a0636f409d8de3020600b449f893b127200e42d6866500f619d40df8118805f0a5c0028c7d001237ac2088d03005a103401780571bcd00be0048deb082210340028d31011601346814009801200bc698803d081e0d84681403d810a00be2c58005005e0d8c002840f0b160122004c58b000a002401e840f06c6012614b8048807b00242c58005005f00c46f3803d0096340a004c6990dd6162c6988009005e00f4681840b021225840a7402f8952001463e802f0d2e1d1434c86770d261c0c6f1856f081e101c68181eb1bc900260028c7d1bce1de46e5840f080e0022030c35d007300e463e405d86c6379a004c0091bc900c66e58c7d0062015e6e580571a061a7c69882971b7a01746f582931b62040460b800518f901762df806280af372c24e83410d3e1ba4698874505220a9c6d88deb0ae20a5c5fb8dbc809b0a6c01ecdeb06d2372c01e82970d3e34c201ecdcb1bc6040c63e84251b7900e64ae8dd4803f007c20383fd06ae0d8c1a2834300723b0451a853b035200f40618564807b2b6c0058015079239840648b61104900e600f80298016063a010ccc5071a377200fc3570042016c0158003081a0ff42078345068600540ab8029045a007c1e981a90516019200fc05b002a007a015c11f0d860f32010c00306ca03d200fc28b046d000e1b280028013378c6f58d310072340a001c0031f5a0d8c00f856507fa00ac0e08008803f000c04b803d07fa002621783570006007c010840d06c6103c02b8033060e0022024cd031b7a379c63e8deb00d6378a01ec40f00060d5c31183cd00b61034010836307fa015c0048307015200ca004c015009208840af80188007012400184bf016d000e1b1835700060c1c00580df00362cac3f0803c800700841b1840d0006002c06f8357003601dc0048dc3014634e46f98dd918fe00bc0564003881a000a010c407009a00841ab859907fa10cc2188623012625a40f8404d80420d5c1b1829704b6002c06f801b007b135c04c401382b6004a019c03300fe2862010c049004202cc0c0803c80430d5c1fe8407016606b4167809d060e006c04b80a9079e007c1808de502ba03fc026802080af342c7068e37191e38e40358e3c803f063c51a805080270d5c1fe83430ab608bc00940038016000a00dc01f0a96006c000830306020bd4034401f8002007c4e683030035007e000801b1392002c2f7830105ea058a00dc07d003e0f8c00080570016018400d81f51496297402e81dd1471017602b800b000201f42ac800503ce39444b78a4b1abe297c52e80d5013a166400d8083056a080402e8fc102da11ec2828439066e295a030c0011259017648480d480af000400f8075097a015c2b28421168d015e25e8b47056a017403080f3086e0d4c02b406196c2017600f84bd168e0ad4043800100c2036402e80cb07a201d202ec00f00b9018600f8b47000208ec03a405d897a01742b080f3003e2d1c00084091696252405283d080bb12f45a38087000215a402e830701660d8c04689470ab2139202ec4bd010e15a400088d5137e071c25e856109be018402e85a70ab21e6c4e5401f8002007a052c0fd009d028e6fb85bf1be5026e6818c7d1bd6379c6ea813b005a126c76a408d81e200ea045cdbd18fa340c6e5825d1bc501fe2238a14807300e41b086990cee1a4c38184c31336111473b407192d61a3202cc0711bd201646f7407180e2372c1d08dcc80e30e740d5404f800a032c27c852100c22d84038804e804300840f1404f86d6002c007801100de12e427c807f078a07041038209128e3f9c796821505da255c17481a7009e10cc200818c809f3eb4205804e80e3002c29e855f0196003c00281b2800f13e400580150a2e001c29d832306fa01c41ff40078bfa18142b48363000d01fe25a898c80fb00044e34063894e031c75286e708ea1cf2001c0030a3d00ee1ae836300760792011c02301f10156047900c804b071409685ad0c7a285c4ac8f190e4e1c8c02a875f0df604b42d681c512b20a5431e90190e3e009478c856f09c200b4071903c800f001c0314079800e118a02ec00703b5015e003816880a709ac1f48882808f001c27a403f838e09ac29580c101ae0b8201ec00707d900a6806821d005100ee29d900d02a900d66f384c91ba9008e0118047019e03b406980b708f212fc25980e08047002c01a8023085a01f201ac0230002027401a8d311a7234dc2a780d1041a0004069800b036a1a9c4ed85d9141100d6000803b01a203b4011821d006a) (ReplayFast.packedGroup 5 0x1c7c825849b11fe1cfc5d240239392009c50081d1000a009401140278036286c0098ee6801f003c012c00b004e147a00cc01b1dcd004e00c830700320c040188447141e00c4223802f11c210e400c89ff0066004c016817b002a071c01a80390182281c05f89d905c60d1c49d801d0c7600942f88152807323847cf89c6806b05ec00e89ff09be20dc507402d887200640178031088e00cc00989ff11c2071c0ad8015031e0e84507802509ce13a40644025927627fc31d815b006a00941a181a1005a032201ac01d13fe24ec0bd803500ce1b6a009ca1b002a23840288ae5024a00744ff826b038e24ec0bd80b500721d3c36d8a070c1e14b438789d9007a0374054837b020e162c0098414806300bc00c830111ce287c1f28a051c86250450282d7003900be00c800b005e287c51183e30602006c07f402f8066006421c84470602002c50d863712762b940e689ff004b056c00e80350db61b643878755007a410c04485f50b1604940c58003082900660e58439004a00bc00c8303127627fc01f88e1014206ec40e88190062286c0288f5704d63d740c980bb017a1b7c36c86850d5205bc08b81150ca2168c34989c7016607541b08cca8063177c02285df1036145c0068007031e00c41a58fe2807f0c0c49d81b90016286c4ff801b138e3d7405385110db61b7c38786850df200fc0a1816f0226168c00e803d16e210541b6833f003e0eca01fc00b1436006c7ae86db0e1e24ec730801d007b0fac81d8a0e805f25fc012c439089204f42ef8923005e0074022898107c600f401282d7060625da012c01d12461f643ee802512f500f62d1803c805f00bc00588cd00360f94004402f924626041f1803f12f6260428481c50fb604b401789790036017a017c0050a12006c0cd802f01de22441b58611011d00fe4c083e30a12248c0e288cd003602444b78671018a25e44b8897b025a06743088054807b181c741864b1302014c4bb403987b200fa016c479005900d60e186fe8063124c04a402f80160202013c601004d00b624281bc803b28744e5802d0062042c5128983006a288400588e5005e00745d1819302461c9201ac031144a00b44c1801b1cf500c64e5802d1306112401a8031016228840168983037e00e43978f2480731b8426382f9140500d64fa8031144200b44c1883b139500c600588e507ca272c01689830892027c00d81bf00623eac0754031805a260c0c988de805b00d4501801b005a00c4472402d806a280c00d802d060e01b4512403593960bdc18289f5144a174c31c8513088e17e43b7872b006a2394016893f038a05ca01ac1c907ca3dba018c3070846)) (q (ReplayFast.packedGroup 4 0x2cc002c017000a006c00380d503120082005c00700b1001600980050046002c00c80d5013a003400d83e313fe25fc50f86450aba0bf44f840238bde072c0128005801a00140058022804b1334012820d0016006406a809d002e0b3c00683e30bde27fc4e380fb02d61db2012c00d000a002c012802380463a62012c5ef01aa027400b82cf099a00944ff897f0eda1b7c342833502ea27c40a1814b142a17ac0554025801600641f1800c802f001407a802703a20034012800b0006006c00b8548804f0034002800b1ef2135a011c0d309ad00860018058801f0044012800e803b00442b240158a3e0046008802900190046008853b146a02342b48649009d0046003801506be0d5c7808010802b0d7c00a800706ae004402780da802b002c00a80070a2e192428a8357003a14ec1af801100de1c6c023401d86ae001c780835f0021003e02d83570055001e0068043003a001c0078025031e14ec18380cb01d100762338007804a0144012800f096e02cc00d80070a76063a003c3c5000e3e8c03c8b6d023a048422b80208033006450d801d1446009c01188e302b210aa00cc027003a288c5008a1b08960062013c01d1446286c01188e300361bbc2118a00803b24f40118051003a17bc0a6802311c6286c42887270e1e07245088867052a) (ReplayFast.packedGroup 2 0x1000a0032000c007002a002400980090006000402c40098002002a003c009060e0004003800b8016067a004c3070002002400380368013003c004400b803e0022002c0051292007401d801b06c6002c008819e8017006c00380030312002a002c00502ad004e0028fac800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24869 : (runProg 6 (evenMask 217) (s24869,get4 s24869 0) p24869).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h84 h86 h88 h90 h94 h100 h102 h104 h106 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24869 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4191 u20 20) u84 84) u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z961,(R (R Z5265 u20 20) u84 84),Z961,Z961⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6468 u104 104),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u94 Z3221 94),(R Z7645 u104 104),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4524,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1280,Z5485,Z1280,Z1280⟩,⟨(R u113 Z2529 113),(R Z6805 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3451⟩,⟨⟨(R u1 Z414 1),Z4835,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z5996,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u113 Z2743 113),(R Z7085 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3686⟩,⟨⟨(R u94 Z711 94),(R (R Z5070 u20 20) u84 84),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1920 u102 102),Z6204,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2953 113),(R Z7336 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z3898 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4242 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1075,(R (R (R Z5310 u20 20) u84 84) u124 124),Z1075,Z1075⟩,⟨Z2300,Z6572,Z2300,Z2300⟩,⟨(R u127 Z3253 127),(R Z7751 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u38 Z262 38),Z4648,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z5607,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u49 Z2546 49),Z6913,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3501⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R Z4903 u124 124),(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨(R Z1629 u30 30),Z6050,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7199,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3756⟩,⟨⟨(R u79 Z744 79),(R Z5100 u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1938 38),Z6246,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u90 Z3009 90),Z7432,(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z4017⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4282 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1135,(R Z5360 u86 86),Z1135,Z1135⟩,⟨(R u38 Z2356 38),(R Z6644 u104 104),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3271 63),(R Z7832 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4740 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1382,(R Z5743 u112 112),Z1382,Z1382⟩,⟨Z2593,(R Z6951 u88 88),Z2593,Z2593⟩,Z3560⟩,⟨⟨(R Z590 u44 44),(R (R (R Z4936 u20 20) u76 76) u84 84),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1736 u36 36) u42 42),Z6100,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u127 Z2847 127),Z7225,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3799⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5200 u20 20) u84 84) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1990,(R Z6294 u88 88),Z1990,Z1990⟩,⟨(R Z3092 u44 44),(R Z7509 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4354 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1191,Z5431,Z1191,Z1191⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6719,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3351⟩,⟨⟨Z365,(R (R (R Z4780 u20 20) u84 84) u112 112),Z365,Z365⟩,⟨Z1465,(R Z5865 u112 112),Z1465,Z1465⟩,⟨Z2658,Z6999,Z2658,Z2658⟩,Z3619⟩,⟨⟨(R u79 Z658 79),(R Z5009 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u100 Z1854 100),Z6154,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2896,(R Z7274 u104 104),Z2896,Z2896⟩,Z3861⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5236 u20 20) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2040,(R Z6386 u88 88),Z2040,Z2040⟩,⟨(R u127 Z3154 127),(R Z7544 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4126 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4206 u20 20) u84 84),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z967 u84 84),(R (R Z5289 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6536,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u63 Z3232 63),(R Z7660 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4538 u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u90 Z1318 90),(R (R Z5495 u107 107) u112 112),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u113 Z2533 113),(R Z6841 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3460⟩,⟨⟨(R u65 Z437 65),(R Z4847 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z6008,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨Z2753,(R Z7093 u88 88),Z2753,Z2753⟩,Z3706⟩,⟨⟨(R u94 Z717 94),(R Z5076 u86 86),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u38 Z1926 38),Z6212,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2961,(R Z7380 u104 104),Z2961,Z2961⟩,(R Z3950 u107 107)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4248 u20 20) u84 84) u124 124),Z35,Z35⟩,⟨Z1082,(R Z5316 u86 86),Z1082,Z1082⟩,⟨Z2318,Z6596,Z2318,Z2318⟩,⟨(R u127 Z3258 127),Z7766,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z275,(R Z4696 u112 112),Z275,Z275⟩,⟨(R u90 Z1338 90),Z5660,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u49 Z2550 49),(R Z6918 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3528⟩,⟨⟨(R u15 Z513 15),(R (R Z4917 u76 76) u112 112),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u94 Z1645 94),Z6064,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u63 Z2811 63),(R Z7203 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3761⟩,⟨⟨(R u79 Z748 79),Z5145,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1942 38),Z6260,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u63 Z3019 63),(R Z7471 u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z4034 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4298 u86 86) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1168,(R (R Z5369 u86 86) u112 112),Z1168,Z1168⟩,⟨(R u38 Z2363 38),Z6660,(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z318 15),(R (R Z4749 u76 76) u124 124),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1390,(R (R Z5748 u112 112) u124 124),Z1390,Z1390⟩,⟨(R u49 Z2597 49),(R Z6957 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3578⟩,⟨⟨(R u15 Z621 15),(R (R Z4944 u76 76) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1782,Z6108,Z1782,Z1782⟩,⟨Z2855,(R Z7231 u104 104),Z2855,Z2855⟩,Z3829⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5205 u20 20) u84 84) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2002,Z6320,Z2002,Z2002⟩,⟨(R Z3097 u44 44),(R Z7523 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4362 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1198,Z5446,Z1198,Z1198⟩,⟨(R Z2476 u44 44),Z6749,(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3359⟩,⟨⟨Z375,(R Z4784 u86 86),Z375,Z375⟩,⟨(R u94 Z1478 94),Z5890,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u100 Z2685 100),(R Z7018 u104 104),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3637⟩,⟨⟨Z676,(R (R Z5044 u76 76) u107 107),Z676,Z676⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6170,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R (R Z2910 u88 88) u104 104),Z7288,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3873⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z5246 u20 20) u84 84),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2050,(R Z6398 u88 88),Z2050,Z2050⟩,⟨(R u127 Z3165 127),(R (R Z7550 u88 88) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4230 u20 20) u84 84) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1046,(R (R (R Z5300 u20 20) u84 84) u107 107),Z1046,Z1046⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z6544 u104 104),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u63 Z3241 63),(R Z7671 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4550,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1322 90),(R (R Z5504 u112 112) u124 124),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u113 Z2537 113),(R Z6867 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3467⟩,⟨⟨Z455,(R Z4879 u112 112),Z455,Z455⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6028,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u38 Z2769 38),Z7176,(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3721⟩,⟨⟨(R u15 Z731 15),(R Z5083 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1930 38),Z6228,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2987 u26 26),(R Z7402 u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3980⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4256 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1089,(R Z5341 u86 86),Z1089,Z1089⟩,⟨Z2343,Z6614,Z2343,Z2343⟩,⟨(R u127 Z3263 127),(R Z7799 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4716 u112 112) u124 124),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1356,(R Z5698 u112 112),Z1356,Z1356⟩,⟨(R u113 Z2570 113),Z6934,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3536⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4924 u20 20) u76 76) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6080,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2821 63),(R (R Z7208 u88 88) u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3765⟩,⟨⟨(R u79 Z754 79),Z5184,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1946 38),Z6272,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u63 Z3037 63),(R (R Z7494 u88 88) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4044 u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4308 u86 86) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1177 u88 88),(R (R Z5393 u86 86) u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u106 Z2381 106),Z6694,(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3317⟩,⟨⟨(R u79 Z334 79),Z4765,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1400,(R Z5828 u112 112),Z1400,Z1400⟩,⟨(R u113 Z2622 113),Z6974,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3595⟩,⟨⟨(R u15 Z632 15),(R Z4953 u76 76),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u100 Z1797 100),Z6120,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2872,Z7249,Z2872,Z2872⟩,Z3842⟩,⟨⟨(R u79 Z792 79),(R (R Z5210 u20 20) u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2027 u104 104),(R Z6354 u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3127 63),(R Z7529 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4108 u76 76) u112 112)⟩⟩,⟨⟨⟨Z139,(R Z4448 u107 107),Z139,Z139⟩,⟨Z1235,Z5456,Z1235,Z1235⟩,⟨(R u49 Z2509 49),(R Z6779 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3399⟩,⟨⟨(R Z400 u88 88),(R Z4796 u86 86),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1491,Z5938,Z1491,Z1491⟩,⟨(R u49 Z2707 49),Z7034,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3644⟩,⟨⟨Z693,(R (R Z5058 u20 20) u84 84),Z693,Z693⟩,⟨(R u38 Z1874 38),(R Z6178 u88 88),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2921 49),(R Z7293 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3879⟩,⟨⟨(R Z889 u26 26),(R (R (R Z5254 u20 20) u84 84) u112 112),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z2107 u42 42),(R Z6424 u104 104),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3194,(R Z7563 u88 88),Z3194,Z3194⟩,(R Z4168 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4237 u20 20) u84 84) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1070 u86 86),(R (R Z5306 u20 20) u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2204,Z6562,Z2204,Z2204⟩,⟨(R u127 Z3249 127),(R Z7741 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4634 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5508 u124 124),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u49 Z2542 49),(R Z6903 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3495⟩,⟨⟨(R Z481 u42 42),(R Z4898 u112 112),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6038,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2800 u102 102),Z7189,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3735⟩,⟨⟨(R u15 Z738 15),Z5091,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u38 Z1934 38),(R Z6238 u88 88),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u106 Z2997 106),(R Z7408 u88 88),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z4001⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4268 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1100 u30 30),(R Z5349 u86 86),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2348,Z6624,Z2348,Z2348⟩,⟨(R u63 Z3267 63),(R Z7827 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z300,(R Z4733 u76 76),Z300,Z300⟩,⟨Z1371,Z5731,Z1371,Z1371⟩,⟨(R u113 Z2574 113),Z6945,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3547⟩,⟨⟨Z576,(R (R (R (R Z4931 u20 20) u76 76) u84 84) u107 107),Z576,Z576⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6093,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2837 127),(R Z7213 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3774⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5193 u20 20) u84 84) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1978,Z6286,Z1978,Z1978⟩,⟨Z3073,(R Z7503 u88 88),Z3073,Z3073⟩,(R (R (R Z4056 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4328,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1184,(R (R Z5412 u86 86) u112 112),Z1184,Z1184⟩,⟨Z2401,Z6712,Z2401,Z2401⟩,Z3324⟩,⟨⟨(R u79 Z343 79),(R (R Z4771 u20 20) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1421 90),(R Z5834 u112 112),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2634 113),Z6993,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3615⟩,⟨⟨(R u79 Z647 79),(R Z4965 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u100 Z1847 100),Z6136,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2880,Z7255,Z2880,Z2880⟩,Z3849⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5218 u20 20) u84 84) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z2033 38),(R Z6370 u88 88),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u63 Z3140 63),(R Z7537 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4121 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4484,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u90 Z1264 90),(R Z5462 u124 124),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u113 Z2525 113),(R Z6796 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3420⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4809 u112 112),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u94 Z1530 94),Z5966,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2732 113),(R Z7046 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3677⟩,⟨⟨(R Z697 u30 30),(R (R Z5065 u20 20) u84 84),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1911,Z6194,Z1911,Z1911⟩,⟨(R u49 Z2932 49),(R (R Z7313 u88 88) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3883⟩,⟨⟨(R Z939 u20 20),(R (R Z5260 u20 20) u84 84),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z2135 u107 107),Z6454,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R Z3201 u30 30),Z7589,(R Z3201 u30 30),(R Z3201 u30 30)⟩,(R Z4184 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4192 u20 20) u84 84) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z964 u84 84),(R (R (R Z5266 u20 20) u84 84) u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u106 Z2168 106),Z6472,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u94 Z3222 94),Z7648,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4531 u107 107),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1287,(R Z5486 u124 124),Z1287,Z1287⟩,⟨(R u113 Z2530 113),(R Z6822 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3452⟩,⟨⟨(R u1 Z415 1),Z4837,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 (R u90 Z1539 90) 94),Z5998,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u113 Z2744 113),(R (R Z7088 u88 88) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3697⟩,⟨⟨(R u94 Z713 94),(R (R (R Z5071 u20 20) u84 84) u124 124),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1922 u102 102),(R Z6206 u104 104),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2955 113),Z7341,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3902⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4243 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1077,(R (R Z5311 u20 20) u84 84),Z1077,Z1077⟩,⟨Z2302,(R Z6576 u104 104),Z2302,Z2302⟩,⟨(R u127 Z3254 127),(R Z7752 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4676 u107 107),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u94 (R u90 Z1332 90) 94),Z5629,(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨(R u49 Z2547 49),Z6914,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3505⟩,⟨⟨(R u90 Z502 90),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R Z1630 u30 30),Z6052,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R (R Z2805 u86 86) u102 102),Z7200,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3758⟩,⟨⟨(R u79 Z745 79),Z5124,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1939 38),Z6248,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u106 (R u90 Z3010 90) 106),Z7433,(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4284 u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1148,(R Z5365 u86 86),Z1148,Z1148⟩,⟨(R u38 Z2357 38),(R Z6648 u104 104),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3272 63),Z7852,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4743 u76 76),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1383,(R Z5745 u124 124),Z1383,Z1383⟩,⟨Z2594,(R (R Z6952 u88 88) u104 104),Z2594,Z2594⟩,Z3561⟩,⟨⟨Z618,(R (R Z4939 u76 76) u86 86),Z618,Z618⟩,⟨(R u106 (R u100 Z1752 100) 106),Z6102,(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R u127 Z2849 127),Z7228,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3800⟩,⟨⟨(R u15 Z764 15),(R (R (R (R Z5202 u20 20) u84 84) u86 86) u107 107),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1996,Z6302,Z1996,Z1996⟩,⟨(R Z3094 u44 44),(R Z7510 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4356 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1192,(R Z5439 u112 112),Z1192,Z1192⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6724 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3352⟩,⟨⟨Z366,(R (R Z4781 u20 20) u84 84),Z366,Z366⟩,⟨(R Z1469 u30 30),(R (R Z5869 u112 112) u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z7009 u104 104),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3620⟩,⟨⟨(R u79 Z659 79),(R Z5011 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6156,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R Z2907 u88 88),(R Z7275 u104 104),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3863⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5243 u20 20) u84 84) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z2044 38),(R Z6388 u88 88),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z3162 127),(R (R Z7546 u88 88) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4128 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4208 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z969,(R (R (R Z5290 u20 20) u84 84) u124 124),Z969,Z969⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6537,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u63 Z3233 63),Z7665,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4540 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z5499 u112 112),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u113 Z2534 113),(R Z6856 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3462⟩,⟨⟨(R u65 Z440 65),(R Z4853 u107 107),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1553,Z6014,Z1553,Z1553⟩,⟨(R u38 Z2761 38),(R Z7154 u104 104),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3716⟩,⟨⟨Z719,(R Z5077 u86 86),Z719,Z719⟩,⟨(R u38 Z1927 38),Z6218,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2965,(R Z7381 u104 104),Z2965,Z2965⟩,Z3954⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4250 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1083,(R (R Z5323 u86 86) u112 112),Z1083,Z1083⟩,⟨Z2319,Z6600,Z2319,Z2319⟩,⟨(R u127 Z3259 127),Z7767,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z284,(R Z4704 u124 124),Z284,Z284⟩,⟨Z1341,(R Z5661 u124 124),Z1341,Z1341⟩,⟨(R u49 Z2551 49),(R Z6925 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3530⟩,⟨⟨(R u15 Z518 15),(R Z4918 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1657 u88 88),Z6068,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u63 Z2814 63),(R Z7205 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3762⟩,⟨⟨(R u79 Z749 79),(R Z5146 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1943 38),Z6262,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z3023 63),(R Z7472 u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R Z4036 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4300 u86 86) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1171,(R Z5370 u86 86),Z1171,Z1171⟩,⟨Z2364,Z6668,Z2364,Z2364⟩,(R u127 Z3294 127)⟩,⟨⟨(R u15 Z320 15),(R Z4750 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1392,(R Z5749 u112 112),Z1392,Z1392⟩,⟨(R u49 Z2598 49),(R Z6958 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3579⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4948 u76 76) u86 86) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1783,Z6112,Z1783,Z1783⟩,⟨Z2859,Z7235,Z2859,Z2859⟩,Z3830⟩,⟨⟨(R u15 Z768 15),(R (R (R (R Z5206 u20 20) u84 84) u86 86) u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2015,Z6336,Z2015,Z2015⟩,⟨Z3124,(R (R Z7524 u88 88) u104 104),Z3124,Z3124⟩,(R (R Z4098 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4364 u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1202,(R Z5450 u112 112),Z1202,Z1202⟩,⟨(R Z2477 u44 44),(R Z6750 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3392⟩,⟨⟨Z377,(R Z4788 u86 86),Z377,Z377⟩,⟨(R u94 Z1480 94),Z5891,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z7019 u104 104),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,Z3639⟩,⟨⟨Z678,(R Z5048 u76 76),Z678,Z678⟩,⟨(R (R u100 Z1867 100) u104 104),Z6172,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R (R Z2911 u88 88) u104 104),Z7290,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z3874⟩,⟨⟨(R (R Z886 u20 20) u26 26),(R (R Z5247 u20 20) u84 84),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z2083,Z6410,Z2083,Z2083⟩,⟨(R u127 Z3166 127),(R (R Z7551 u88 88) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4232 u20 20) u84 84) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1048,(R (R (R Z5302 u20 20) u84 84) u107 107),Z1048,Z1048⟩,⟨(R u106 Z2180 106),Z6548,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3243 63),Z7683,(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4551,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1323 90),(R Z5505 u112 112),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u113 Z2538 113),(R Z6894 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3488⟩,⟨⟨Z459,Z4880,Z459,Z459⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6032,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u38 Z2773 38),(R Z7181 u104 104),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3722⟩,⟨⟨(R u15 Z732 15),(R (R Z5084 u86 86) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1931 38),Z6230,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z7403 u88 88),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,(R (R Z3982 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4262 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1092,(R Z5344 u86 86),Z1092,Z1092⟩,⟨Z2344,Z6616,Z2344,Z2344⟩,⟨Z3264,(R Z7801 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4720 u112 112),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1364,(R Z5702 u112 112),Z1364,Z1364⟩,⟨(R u113 Z2571 113),(R Z6939 u104 104),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3538⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6086,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2824 63),(R Z7209 u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3767⟩,⟨⟨(R u79 Z755 79),Z5186,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1947 38),Z6278,(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R u127 Z3057 127),(R Z7497 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4048⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4320,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1179 u88 88),(R Z5394 u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2384,Z6696,Z2384,Z2384⟩,Z3318⟩,⟨⟨(R u79 Z335 79),(R Z4766 u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1401,Z5831,Z1401,Z1401⟩,⟨(R u113 Z2624 113),(R Z6975 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3596⟩,⟨⟨(R u15 Z634 15),(R Z4954 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u100 Z1798 100),Z6124,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2875,(R Z7250 u104 104),Z2875,Z2875⟩,Z3843⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z5211 u20 20) u84 84),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z2028 u104 104),(R Z6362 u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3128 63),(R Z7530 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4464 u124 124),Z141,Z141⟩,⟨(R Z1259 u26 26),Z5459,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2511 49),Z6791,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3412⟩,⟨⟨(R Z401 u104 104),(R (R Z4797 u86 86) u124 124),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1499,Z5956,Z1499,Z1499⟩,⟨(R u49 Z2719 49),Z7038,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3647⟩,⟨⟨(R Z694 u30 30),(R (R Z5060 u20 20) u84 84),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u38 Z1879 38),Z6182,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u49 Z2926 49),(R Z7308 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3880⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R Z5255 u20 20) u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z2108 u42 42),Z6434,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3198,(R Z7564 u88 88),Z3198,Z3198⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4238 u20 20) u84 84) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1071 u86 86),(R (R (R Z5307 u20 20) u84 84) u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2212 u44 44),Z6564,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3250 127),Z7744,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4636 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 (R u90 Z1327 90) 94),Z5587,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u49 Z2543 49),Z6905,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3496⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R Z4899 u112 112) u124 124),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6040,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2801 u86 86),Z7190,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3737⟩,⟨⟨(R u15 Z741 15),Z5094,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1935 38),(R Z6240 u88 88),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u90 Z2998 90),(R Z7409 u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z4003⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4270 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1102 u30 30),(R (R Z5350 u86 86) u124 124),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u38 Z2350 38),Z6628,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3268 63),(R Z7828 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z302 15),(R (R (R Z4734 u20 20) u76 76) u84 84),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1375,(R Z5738 u107 107),Z1375,Z1375⟩,⟨(R u113 Z2575 113),(R Z6946 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3550⟩,⟨⟨Z579,(R (R (R (R Z4933 u20 20) u76 76) u84 84) u112 112),Z579,Z579⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6095,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2840 127),(R Z7214 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3793⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5195 u20 20) u84 84) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1983,Z6288,Z1983,Z1983⟩,⟨Z3082,(R Z7504 u88 88),Z3082,Z3082⟩,(R (R Z4058 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4338,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1185,(R (R Z5414 u86 86) u112 112),Z1185,Z1185⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6714,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3325⟩,⟨⟨(R u79 Z344 79),(R (R Z4772 u20 20) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5835 u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2635 113),(R Z6994 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3616⟩,⟨⟨(R u79 Z648 79),(R Z4988 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u100 Z1848 100),Z6140,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2881,Z7256,Z2881,Z2881⟩,Z3854⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5219 u20 20) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z2034 38),(R (R Z6373 u88 88) u104 104),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z3151 127),(R (R Z7539 u88 88) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R Z4122 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4496,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u90 Z1265 90),Z5463,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 Z2526 113),(R Z6798 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3432⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4810,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5968,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u113 Z2733 113),Z7051,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3680⟩,⟨⟨Z702,(R (R (R Z5067 u20 20) u84 84) u107 107),Z702,Z702⟩,⟨Z1912,Z6196,Z1912,Z1912⟩,⟨(R u113 Z2940 113),(R Z7317 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3885⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5262 u20 20) u84 84) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6456,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R Z3203 u30 30),Z7630,(R Z3203 u30 30),(R Z3203 u30 30)⟩,Z4188⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4194 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z965 u84 84),(R (R Z5267 u20 20) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u106 Z2171 106),Z6478,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u94 Z3223 94),Z7650,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u1 Z201 1),Z4534,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z5487,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u113 Z2531 113),Z6827,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3456⟩,⟨⟨(R u1 Z426 1),Z4841,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1542 94),Z6000,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2745 113),(R Z7091 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3703⟩,⟨⟨(R u94 Z714 94),(R (R Z5072 u20 20) u84 84),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1923,(R Z6208 u104 104),Z1923,Z1923⟩,⟨(R u113 Z2956 113),Z7354,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z3907 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4244 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1079,(R (R (R Z5312 u20 20) u84 84) u124 124),Z1079,Z1079⟩,⟨Z2316,Z6580,Z2316,Z2316⟩,⟨(R u127 Z3256 127),(R Z7753 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u38 Z265 38),(R (R Z4688 u107 107) u124 124),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z5651,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u49 Z2548 49),Z6915,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3517⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R (R Z4905 u76 76) u86 86),(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨Z1631,Z6056,Z1631,Z1631⟩,⟨Z2806,Z7201,Z2806,Z2806⟩,Z3759⟩,⟨⟨(R u79 Z746 79),(R Z5134 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1940 38),Z6254,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u106 (R u90 Z3011 90) 106),Z7451,(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩,Z4020⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4292 u86 86) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1153,(R (R Z5367 u86 86) u107 107),Z1153,Z1153⟩,⟨Z2358,(R Z6652 u104 104),Z2358,Z2358⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z315 15),(R (R Z4747 u76 76) u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1388,Z5746,Z1388,Z1388⟩,⟨(R u49 Z2595 49),(R Z6955 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3572⟩,⟨⟨(R u15 Z619 15),(R (R Z4940 u76 76) u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u106 (R u100 Z1753 100) 106),Z6104,(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨(R u127 Z2850 127),Z7229,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3823⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5203 u20 20) u84 84) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1998,Z6310,Z1998,Z1998⟩,⟨(R Z3095 u44 44),(R Z7511 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4358,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1196,Z5442,Z1196,Z1196⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6729,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3355⟩,⟨⟨Z369,(R (R (R Z4782 u20 20) u84 84) u124 124),Z369,Z369⟩,⟨(R Z1470 u30 30),(R Z5870 u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2671 u20 20) u36 36),Z7012,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3632⟩,⟨⟨(R u79 Z660 79),(R (R Z5032 u76 76) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6164,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7276 u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3866⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5244 u20 20) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z2045 38),(R Z6390 u88 88),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z3163 127),(R (R Z7548 u88 88) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4210 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R (R Z5291 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6538,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u63 Z3237 63),(R Z7669 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z221 65),Z4544,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5501 u124 124),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u113 Z2535 113),Z6861,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3463⟩,⟨⟨(R u65 Z441 65),Z4856,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6016,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u38 Z2767 38),Z7170,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3718⟩,⟨⟨(R u15 Z726 15),(R Z5080 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1928 38),Z6220,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2966,(R Z7399 u88 88),Z2966,Z2966⟩,Z3970⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4252 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1086,(R Z5324 u86 86),Z1086,Z1086⟩,⟨Z2326,(R Z6604 u104 104),Z2326,Z2326⟩,⟨(R u127 Z3260 127),Z7768,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4708,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1343,Z5662,Z1343,Z1343⟩,⟨(R u113 Z2568 113),Z6930,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3531⟩,⟨⟨(R u15 Z519 15),(R (R (R (R Z4921 u20 20) u76 76) u84 84) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1659,Z6072,Z1659,Z1659⟩,⟨(R u63 Z2815 63),(R Z7206 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3763⟩,⟨⟨(R u79 Z751 79),Z5147,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1944 38),(R Z6266 u104 104),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z3024 63),Z7484,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4304 u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1174,(R (R Z5371 u86 86) u124 124),Z1174,Z1174⟩,⟨(R u38 Z2368 38),Z6690,(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z328 79),(R (R Z4751 u20 20) u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1393,(R Z5750 u124 124),Z1393,Z1393⟩,⟨(R u49 Z2610 49),Z6969,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3589⟩,⟨⟨(R u15 Z630 15),(R (R Z4949 u76 76) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1788 u36 36),(R Z6114 u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2866,Z7236,Z2866,Z2866⟩,Z3831⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5207 u20 20) u84 84) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2024 u104 104),Z6344,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3125 63),(R Z7527 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R (R Z4100 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4368,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1205 u20 20),Z5451,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2478,(R Z6757 u104 104),Z2478,Z2478⟩,Z3395⟩,⟨⟨Z380,(R Z4791 u86 86),Z380,Z380⟩,⟨(R u94 Z1481 94),Z5918,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2700,(R Z7020 u104 104),Z2700,Z2700⟩,Z3641⟩,⟨⟨Z684,(R (R Z5051 u76 76) u112 112),Z684,Z684⟩,⟨Z1871,Z6174,Z1871,Z1871⟩,⟨Z2912,Z7291,Z2912,Z2912⟩,Z3875⟩,⟨⟨(R Z887 u20 20),(R (R Z5250 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2095,Z6412,Z2095,Z2095⟩,⟨Z3175,(R Z7561 u88 88),Z3175,Z3175⟩,Z4148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4234 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1063,(R (R (R Z5303 u20 20) u84 84) u112 112),Z1063,Z1063⟩,⟨(R u106 Z2187 106),Z6556,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3247 63),Z7685,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4552,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1324 90),(R Z5506 u124 124),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2540 113),Z6901,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3489⟩,⟨⟨Z460,(R Z4881 u124 124),Z460,Z460⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6034,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2781,Z7186,Z2781,Z2781⟩,Z3724⟩,⟨⟨(R u15 Z733 15),(R Z5085 u86 86),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u38 Z1932 38),Z6232,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R Z7404 u88 88) u104 104),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,(R Z3988 u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4264 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,(R (R Z5346 u86 86) u107 107),Z1095,Z1095⟩,⟨Z2345,Z6618,Z2345,Z2345⟩,⟨(R u63 Z3265 63),Z7813,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4724 u124 124),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1366,(R Z5728 u112 112),Z1366,Z1366⟩,⟨(R u113 Z2572 113),Z6943,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3545⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R (R (R Z4926 u20 20) u76 76) u84 84),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6088,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2826 63),(R Z7211 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3771⟩,⟨⟨(R u79 Z757 79),(R Z5187 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1948 38),Z6280,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u127 Z3062 127),(R Z7498 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4324,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1180 u88 88),(R (R Z5408 u86 86) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u106 Z2393 106),Z6700,(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3319⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4768 u20 20) u84 84) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1404,(R Z5832 u112 112),Z1404,Z1404⟩,⟨(R u113 Z2632 113),Z6978,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3613⟩,⟨⟨(R u79 Z645 79),(R Z4955 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1817 u107 107),Z6130,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2876,Z7253,Z2876,Z2876⟩,Z3847⟩,⟨⟨Z811,(R (R Z5214 u20 20) u84 84),Z811,Z811⟩,⟨Z2029,(R Z6364 u88 88),Z2029,Z2029⟩,⟨(R u63 Z3136 63),(R (R Z7532 u88 88) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R (R Z4116 u76 76) u124 124)⟩⟩,⟨⟨⟨Z146,Z4470,Z146,Z146⟩,⟨(R Z1260 u26 26),(R Z5460 u112 112),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2515 49),(R Z6793 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3417⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4800,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5960,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u113 Z2727 113),(R Z7039 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3649⟩,⟨⟨(R Z695 u30 30),(R (R Z5061 u20 20) u84 84),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1885,Z6184,Z1885,Z1885⟩,⟨(R u49 Z2929 49),(R Z7310 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3881⟩,⟨⟨Z917,(R (R (R Z5256 u20 20) u84 84) u124 124),Z917,Z917⟩,⟨(R u106 Z2115 106),Z6436,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3199 u30 30),(R Z7565 u88 88),(R Z3199 u30 30),(R Z3199 u30 30)⟩,(R Z4176 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4239 u20 20) u84 84) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1072 u86 86),(R (R (R (R Z5308 u20 20) u84 84) u112 112) u124 124),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2214 u44 44),Z6566,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3251 127),Z7746,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z247,Z4638,Z247,Z247⟩,⟨(R u90 Z1328 90),Z5595,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u49 Z2544 49),Z6909,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3498⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4901 u124 124),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1606,(R Z6046 u88 88),Z1606,Z1606⟩,⟨(R (R Z2802 u86 86) u102 102),Z7192,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3739⟩,⟨⟨(R u79 Z742 79),(R Z5098 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1936 38),Z6242,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u106 (R u90 Z3001 90) 106),Z7424,(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩,Z4004⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4271 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1129,(R Z5352 u86 86),Z1129,Z1129⟩,⟨Z2351,(R Z6632 u104 104),Z2351,Z2351⟩,⟨(R u63 Z3269 63),(R Z7829 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4735 u76 76) u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1376,(R (R Z5739 u107 107) u112 112),Z1376,Z1376⟩,⟨(R u113 Z2576 113),(R Z6947 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3553⟩,⟨⟨(R Z587 u44 44),(R (R (R Z4934 u20 20) u76 76) u84 84),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6096,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2841 127),Z7217,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3794⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5196 u20 20) u84 84) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1984,Z6290,Z1984,Z1984⟩,⟨Z3084,(R (R Z7505 u88 88) u104 104),Z3084,Z3084⟩,(R (R Z4060 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4340,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1186,(R (R Z5415 u86 86) u124 124),Z1186,Z1186⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6716,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3326⟩,⟨⟨(R u79 Z346 79),(R (R Z4773 u20 20) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1447,(R (R Z5853 u107 107) u112 112),Z1447,Z1447⟩,⟨(R u113 Z2636 113),Z6997,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3617⟩,⟨⟨(R u79 Z656 79),(R Z4991 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z6144 u104 104),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2883,Z7268,Z2883,Z2883⟩,Z3858⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5220 u20 20) u84 84) u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2038,(R (R Z6374 u88 88) u104 104),Z2038,Z2038⟩,⟨(R u127 Z3152 127),(R Z7542 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4123 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4508 u124 124),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u90 Z1268 90),Z5483,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u113 Z2527 113),(R (R Z6799 u88 88) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3434⟩,⟨⟨Z406,Z4826,Z406,Z406⟩,⟨(R u94 (R u90 Z1533 90) 94),(R Z5974 u88 88),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2738 113),Z7070,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3682⟩,⟨⟨(R u94 Z705 94),(R (R Z5068 u20 20) u84 84),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z1918 u102 102),Z6200,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2943 113),(R Z7318 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3886⟩,⟨⟨(R Z941 u20 20),(R (R Z5263 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6460,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u94 Z3212 94),Z7643,(R u94 Z3212 94),(R u94 Z3212 94)⟩,(R (R (R Z4189 u20 20) u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4202 u20 20) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5288 u20 20) u84 84) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6492,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3224,Z7658,Z3224,Z3224⟩⟩,⟨⟨(R u1 Z206 1),Z4536,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1316 90),(R Z5494 u107 107),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u113 Z2532 113),Z6840,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3458⟩,⟨⟨(R u65 Z434 65),Z4846,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 (R u90 Z1545 90) 94),(R Z6004 u104 104),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨Z2750,(R Z7092 u88 88),Z2750,Z2750⟩,Z3704⟩,⟨⟨Z715,(R Z5075 u86 86),Z715,Z715⟩,⟨(R u38 Z1925 38),Z6210,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2958 113),(R Z7363 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3922⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4246 u20 20) u84 84) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1080,(R Z5314 u86 86),Z1080,Z1080⟩,⟨Z2317,Z6588,Z2317,Z2317⟩,⟨(R u127 Z3257 127),Z7764,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4692 u107 107),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u90 Z1334 90),(R Z5659 u112 112),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u49 Z2549 49),Z6916,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3527⟩,⟨⟨Z512,(R Z4910 u76 76),Z512,Z512⟩,⟨(R u94 Z1644 94),Z6062,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u63 Z2808 63),(R Z7202 u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3760⟩,⟨⟨(R u79 Z747 79),(R Z5144 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1941 38),Z6256,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z3018,Z7466,Z3018,Z3018⟩,Z4032⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4296 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1167,(R Z5368 u86 86),Z1167,Z1167⟩,⟨(R u38 Z2362 38),Z6658,(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z317 15),(R Z4748 u76 76),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1389,(R Z5747 u112 112),Z1389,Z1389⟩,⟨(R u49 Z2596 49),(R Z6956 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3575⟩,⟨⟨(R u15 Z620 15),(R (R Z4941 u76 76) u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1765,Z6106,Z1765,Z1765⟩,⟨(R u127 Z2852 127),Z7230,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3827⟩,⟨⟨(R u15 Z766 15),(R (R (R (R Z5204 u20 20) u84 84) u86 86) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2001,Z6316,Z2001,Z2001⟩,⟨(R Z3096 u44 44),(R Z7522 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4360,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1197,Z5443,Z1197,Z1197⟩,⟨(R Z2475 u44 44),(R Z6734 u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3357⟩,⟨⟨Z372,(R (R Z4783 u20 20) u84 84),Z372,Z372⟩,⟨(R Z1471 u30 30),Z5886,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u100 Z2679 100),Z7014,(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3633⟩,⟨⟨Z671,(R Z5033 u76 76),Z671,Z671⟩,⟨(R u100 Z1860 100),Z6168,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7277 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3868⟩,⟨⟨Z864,(R (R (R Z5245 u20 20) u84 84) u124 124),Z864,Z864⟩,⟨(R u38 Z2046 38),(R Z6394 u88 88),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z3164 127),(R (R Z7549 u88 88) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4212 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1025,(R (R (R (R Z5299 u20 20) u84 84) u107 107) u112 112),Z1025,Z1025⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6540,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u63 Z3238 63),(R Z7670 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4548 u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z5503 u112 112),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u113 Z2536 113),(R Z6865 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3465⟩,⟨⟨(R u65 Z452 65),(R Z4857 u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6024,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2768,(R Z7174 u88 88),Z2768,Z2768⟩,Z3719⟩,⟨⟨(R u15 Z728 15),(R (R Z5082 u86 86) u107 107),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1929 38),Z6226,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2976,(R Z7401 u88 88),Z2976,Z2976⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4254 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1088,(R Z5340 u86 86),Z1088,Z1088⟩,⟨Z2342,Z6608,Z2342,Z2342⟩,⟨(R u127 Z3261 127),(R Z7778 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4712 u112 112),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1345,(R Z5683 u112 112),Z1345,Z1345⟩,⟨(R u113 Z2569 113),(R Z6932 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3533⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4922 u20 20) u76 76) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6076 u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2820 63),(R Z7207 u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3764⟩,⟨⟨(R u79 Z753 79),(R Z5183 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1945 38),Z6270,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u63 Z3025 63),(R Z7491 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4040⟩⟩,⟨⟨⟨Z87,(R (R Z4306 u86 86) u124 124),Z87,Z87⟩,⟨(R Z1176 u88 88),(R Z5372 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u106 Z2380 106),Z6692,(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R (R Z3316 u112 112) u124 124)⟩,⟨⟨(R u79 Z331 79),Z4755,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1394,(R Z5752 u124 124),Z1394,Z1394⟩,⟨(R u113 Z2621 113),Z6972,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3591⟩,⟨⟨(R u15 Z631 15),(R (R (R Z4950 u76 76) u86 86) u124 124),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1789 u36 36),(R Z6116 u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2871,Z7237,Z2871,Z2871⟩,Z3832⟩,⟨⟨(R u79 Z787 79),(R (R Z5209 u20 20) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2025 u104 104),(R Z6350 u88 88),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3126 63),(R Z7528 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4428,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1207 u20 20),(R Z5452 u124 124),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2479 u44 44),Z6762,(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3397⟩,⟨⟨Z390,(R (R Z4795 u86 86) u112 112),Z390,Z390⟩,⟨(R u94 Z1482 94),(R Z5926 u104 104),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2706 49),Z7032,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3642⟩,⟨⟨(R Z692 u30 30),(R (R (R Z5057 u20 20) u84 84) u86 86),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u38 Z1873 38),Z6176,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2920 49),Z7292,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3878⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z5253 u20 20) u84 84),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2096,Z6416,Z2096,Z2096⟩,⟨Z3177,(R Z7562 u88 88),Z3177,Z3177⟩,Z4160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4236 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1064,(R (R Z5304 u20 20) u84 84),Z1064,Z1064⟩,⟨Z2203,Z6560,Z2203,Z2203⟩,⟨(R u127 Z3248 127),Z7733,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4632,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z5507,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2541,Z6902,Z2541,Z2541⟩,Z3493⟩,⟨⟨Z470,(R Z4891 u107 107),Z470,Z470⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6036,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2790,(R Z7188 u88 88),Z2790,Z2790⟩,Z3733⟩,⟨⟨(R u15 Z736 15),Z5089,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u38 Z1933 38),Z6234,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z7407 u88 88),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,Z3992⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4266 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1097 u30 30),(R (R Z5348 u86 86) u112 112),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2347,Z6620,Z2347,Z2347⟩,⟨(R u63 Z3266 63),(R Z7819 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4732 u124 124),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1369,Z5729,Z1369,Z1369⟩,⟨(R u113 Z2573 113),Z6944,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3546⟩,⟨⟨Z567,(R (R (R Z4929 u20 20) u76 76) u84 84),Z567,Z567⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6092,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2834 127),(R Z7212 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3773⟩,⟨⟨Z758,(R Z5189 u112 112),Z758,Z758⟩,⟨(R u38 Z1950 38),Z6282,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R (R Z3068 u107 107) u124 124),(R Z7502 u88 88),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩,(R (R (R Z4054 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4326,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1181,(R Z5409 u86 86),Z1181,Z1181⟩,⟨(R (R Z2398 u102 102) u112 112),Z6704,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3320⟩,⟨⟨(R u79 Z341 79),(R (R Z4769 u20 20) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1413,(R (R Z5833 u112 112) u124 124),Z1413,Z1413⟩,⟨(R u113 Z2633 113),Z6980,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3614⟩,⟨⟨(R u79 Z646 79),(R (R Z4960 u76 76) u107 107),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6132,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2878,Z7254,Z2878,Z2878⟩,Z3848⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5216 u20 20) u84 84) u107 107),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z2032 38),(R Z6368 u88 88),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u63 Z3138 63),(R Z7535 u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨Z152,Z4472,Z152,Z152⟩,⟨(R u90 Z1262 90),Z5461,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u49 Z2524 49),(R Z6794 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3418⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4802,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u94 Z1529 94),Z5964,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2731 113),Z7043,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3672⟩,⟨⟨(R Z696 u30 30),(R (R Z5062 u20 20) u84 84),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1886,Z6186,Z1886,Z1886⟩,⟨(R u49 Z2930 49),(R Z7312 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3882⟩,⟨⟨Z935,(R (R Z5257 u20 20) u84 84),Z935,Z935⟩,⟨(R u106 Z2116 106),Z6444,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z3200 u30 30),(R Z7566 u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩,Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4240 u20 20) u84 84) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1074 u86 86),(R (R (R Z5309 u20 20) u84 84) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2295,Z6568,Z2295,Z2295⟩,⟨(R u127 Z3252 127),(R Z7750 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z261,(R Z4644 u124 124),Z261,Z261⟩,⟨(R u90 Z1329 90),Z5603,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u49 Z2545 49),(R Z6910 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3500⟩,⟨⟨(R u90 Z491 90),Z4902,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R Z1627 u30 30),(R Z6048 u88 88),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z7195 u104 104),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3741⟩,⟨⟨(R u79 Z743 79),Z5099,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1937 38),Z6244,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u106 Z3008 106),(R Z7427 u104 104),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4272 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1130,(R (R Z5359 u86 86) u112 112),Z1130,Z1130⟩,⟨Z2352,(R Z6640 u104 104),Z2352,Z2352⟩,⟨(R u63 Z3270 63),(R Z7830 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4739 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1377,(R Z5742 u107 107),Z1377,Z1377⟩,⟨(R u113 Z2577 113),(R Z6949 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3555⟩,⟨⟨(R Z588 u44 44),(R (R (R (R Z4935 u20 20) u76 76) u84 84) u124 124),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1712,Z6098,Z1712,Z1712⟩,⟨(R u127 Z2846 127),(R Z7220 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3797⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5197 u20 20) u84 84) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1989,Z6292,Z1989,Z1989⟩,⟨Z3086,(R Z7508 u88 88),Z3086,Z3086⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4352,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1190,(R Z5416 u86 86),Z1190,Z1190⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6717 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3327⟩,⟨⟨Z353,(R (R Z4776 u20 20) u84 84),Z353,Z353⟩,⟨Z1464,(R Z5863 u112 112),Z1464,Z1464⟩,⟨Z2647,Z6998,Z2647,Z2647⟩,Z3618⟩,⟨⟨(R u79 Z657 79),(R (R Z5008 u76 76) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6148,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2886,Z7270,Z2886,Z2886⟩,Z3860⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5221 u20 20) u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2039,(R Z6378 u88 88),Z2039,Z2039⟩,⟨(R u127 Z3153 127),(R Z7543 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4124 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4512,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1273,(R Z5484 u112 112),Z1273,Z1273⟩,⟨(R u113 Z2528 113),(R Z6804 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3437⟩,⟨⟨(R u1 Z411 1),Z4830,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 Z1536 94),Z5992,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2739 113),Z7080,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3684⟩,⟨⟨(R u94 Z707 94),(R (R (R Z5069 u20 20) u84 84) u112 112),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z1919 u102 102),Z6202,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2952 113),Z7333,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3894⟩,⟨⟨Z960,(R (R (R Z5264 u20 20) u84 84) u112 112),Z960,Z960⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6466 u104 104),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u94 Z3218 94),Z7644,(R u94 Z3218 94),(R u94 Z3218 94)⟩,(R (R (R Z4190 u20 20) u84 84) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24869 ok24869)
