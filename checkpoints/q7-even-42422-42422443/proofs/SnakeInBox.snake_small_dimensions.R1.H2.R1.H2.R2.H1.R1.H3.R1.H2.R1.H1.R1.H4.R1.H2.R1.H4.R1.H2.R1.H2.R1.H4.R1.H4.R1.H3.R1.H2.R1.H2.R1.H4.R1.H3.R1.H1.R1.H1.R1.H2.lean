import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s35653 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424537) (lf 12348489764) (lf 57349)) (node (lf 990878240020267148) (lf 11544101027) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14430036103) (lf 819738702581776408) (lf 14430036103) (lf 14430036103)) (node (lf 16846266603) (lf 122608834625599) (lf 16846266603) (lf 16846266603))) (node (node (lf 92919001325703) (lf 3162439) (lf 115460666966066) (lf 92919001325703)) (node (lf 8486285992611741450374) (lf 864786790463569966) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 120410953392339) (lf 9150404801462079504412) (lf 120410953392339) (lf 120410953392339)) (node (lf 13724936103172250681444) (lf 1004410480183771174) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 82814444134824463330082835) (lf 3309941) (lf 972885277557686332) (lf 82814444134824463330082835)) (node (lf 16308986035) (lf 14227996707) (lf 16308986035) (lf 16308986035)) (node (lf 16711885015) (lf 136353670299768) (lf 16711885015) (lf 16711885015)) (node (lf 141303956283609) (lf 1004423676470984774) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 84628054252200188107210772) (lf 138549404860432) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 67623924949035) (lf 116559909863440) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925315) (lf 116559910125614) (lf 1925315) (lf 1925315)) (node (lf 14093889000144529899582) (lf 990868890009763852) (lf 14093889000144529899582) (lf 14093889000144529899582)))) (node (node (node (lf 1204363) (lf 3326245) (lf 972878680487821348) (lf 1204363)) (node (lf 1564823) (lf 14228676776) (lf 1564823) (lf 1564823)) (node (lf 15638143173) (lf 1116976278525296664) (lf 15638143173) (lf 15638143173)) (node (lf 139104127639725) (lf 1004413776705437704) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624254603) (lf 3277139) (lf 14496235580) (lf 13624254603)) (node (lf 10994736874783047434250) (lf 837769597188259894) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510330785989) (lf 9150566931048665137180) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712114405) (lf 13153894463) (lf 16712114405) (lf 16712114405))) (node (node (lf 1243006692703223812) (lf 3539325) (lf 9002902928456405270596) (lf 1243006692703223812)) (node (lf 65424633258023) (lf 136350381572208) (lf 65424633258023) (lf 65424633258023)) (node (lf 120410684874907) (lf 864791195556511798) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615675) (lf 1099008066416705644) (lf 8389615675) (lf 8389615675))) (node (node (lf 7969822190145161576596) (lf 837759151089598488) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 532543) (lf 138552693194768) (lf 532543) (lf 532543)) (node (lf 16443580645) (lf 1117009268035223606) (lf 16443580645) (lf 16443580645)) (node (lf 2105473) (lf 972854491232043020) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630814725) (lf 3162419) (lf 1098987168514752548) (lf 4630814725)) (node (lf 12953329821) (lf 95669054717987) (lf 12953329821) (lf 12953329821)) (node (lf 1053962173196812426) (lf 94569275555868) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911023) (lf 122605478903828) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537246853) (lf 3440993) (lf 129755660517446) (lf 10537246853)) (node (lf 130303739125901) (lf 107214866595898) (lf 130303739125901) (lf 130303739125901)) (node (lf 9003002018649834406084) (lf 864786797241565230) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130803) (lf 16376127604) (lf 16712130803) (lf 16712130803))) (node (node (lf 14295408773) (lf 13087146019) (lf 14295408773) (lf 14295408773)) (node (lf 35737953558553) (lf 83570400100368) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103053766813) (lf 1135012670757371968) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727732084845) (lf 972852292208590856) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550627475) (lf 1135014318682636312) (lf 12550627475) (lf 12550627475)) (node (lf 1153027620231119008) (lf 819747501359153176) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040911047) (lf 963886881375436864) (lf 16040911047) (lf 16040911047)) (node (lf 3187075) (lf 990873288056274964) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 3178813) (lf 107763280150566) (lf 11208302727)) (node (lf 1368103) (lf 119858310889539) (lf 1368103) (lf 1368103)) (node (lf 14832672909) (lf 116559776546844) (lf 14832672909) (lf 14832672909)) (node (lf 8255332435) (lf 122607492284452) (lf 8255332435) (lf 8255332435))) (node (node (lf 9346855575561) (lf 3342697) (lf 134156257230956) (lf 9346855575561)) (node (lf 96218744414351) (lf 107215269527616) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104419557713690646) (lf 1116994973444538426) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 66528306077785) (lf 122608700391484) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14429642899) (lf 102265520603152) (lf 14429642899) (lf 14429642899)) (node (lf 12953526441) (lf 117659019165712) (lf 12953526441) (lf 12953526441)) (node (lf 876647) (lf 1135043457082949752) (lf 876647) (lf 876647)) (node (lf 141304224719085) (lf 8117450172732132589576) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127537679366701088780) (lf 878307490923020316) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1459221259480481796) (lf 963864888458526744) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15638257833) (lf 981902380738756694) (lf 15638257833) (lf 15638257833)) (node (lf 3244301) (lf 972858889278554132) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 90119) (lf 3490077) (lf 13556596772) (lf 90119)) (node (lf 221199) (lf 107214062026798) (lf 221199) (lf 221199)) (node (lf 14564253893) (lf 954865385784950808) (lf 14564253893) (lf 14564253893)) (node (lf 16040943787) (lf 860264503768612872) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268778629) (lf 3342663) (lf 12348522552) (lf 10268778629)) (node (lf 128105521160359) (lf 116561320198190) (lf 128105521160359) (lf 128105521160359)) (node (lf 120410819158163) (lf 954868684588318748) (lf 120410819158163) (lf 120410819158163)) (node (lf 1675407238955417700) (lf 1004421475300212774) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 14161191059) (lf 3375481) (lf 1098986069003108412) (lf 14161191059)) (node (lf 16443138197) (lf 136353670520952) (lf 16443138197) (lf 16443138197)) (node (lf 14564368537) (lf 1135024765116842070) (lf 14564368537) (lf 14564368537)) (node (lf 136905641107641) (lf 1004421477716131914) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 101715094462601) (lf 92369177567256) (lf 101715094462601) (lf 101715094462601)) (node (lf 102816351084699) (lf 963870381587218448) (lf 102816351084699) (lf 102816351084699)) (node (lf 8929278100447367282850) (lf 116559910404142) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105567) (lf 101164465455116) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1597587) (lf 3260711) (lf 107756703416356) (lf 1597587)) (node (lf 1318945) (lf 11275206691) (lf 1318945) (lf 1318945)) (node (lf 1777801) (lf 1117009266021957656) (lf 1777801) (lf 1777801)) (node (lf 15906676909) (lf 122604942032908) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624500363) (lf 3408215) (lf 16375513148) (lf 13624500363)) (node (lf 129204361732267) (lf 107214598160438) (lf 129204361732267) (lf 129204361732267)) (node (lf 117112149942421) (lf 100067102228534) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980549845) (lf 13557555274) (lf 16980549845) (lf 16980549845))) (node (node (lf 10268876947) (lf 3473791) (lf 7969939303522319876164) (lf 10268876947)) (node (lf 101717107957927) (lf 1135043456478969976) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 1135007173199233078) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255135803) (lf 630578718649188360) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269787) (lf 107212584894488) (lf 1269787) (lf 1269787)) (node (lf 1581247) (lf 6420169582758764707864) (lf 1581247) (lf 1581247)) (node (lf 1099008067021611204) (lf 1116992771199991862) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8658067521) (lf 8117450174931155845132) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 10000375941) (lf 3309875) (lf 1098993765584617508) (lf 10000375941)) (node (lf 303139) (lf 100067102187574) (lf 303139) (lf 303139)) (node (lf 1663117) (lf 864783497901375516) (lf 1663117) (lf 1663117)) (node (lf 13577380161132323242088) (lf 1004400583371014164) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1171471) (lf 3539297) (lf 118761349382226) (lf 1171471)) (node (lf 129753983303820) (lf 102265521045562) (lf 129753983303820) (lf 129753983303820)) (node (lf 9003002018649834291348) (lf 1135002774884286510) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577880279) (lf 1004413779524010034) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677910023) (lf 107212584452112) (lf 1677910023) (lf 1677910023)) (node (lf 1405189058732695606) (lf 94568469200912) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 16980353181) (lf 117661972660310) (lf 16980353181) (lf 16980353181)) (node (lf 68727731888189) (lf 101164197019656) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 14698373275) (lf 107213659275292) (lf 14698373275) (lf 14698373275)) (node (lf 565315) (lf 116559508078616) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 1135023667215827008) (lf 15503777959) (lf 15503777959)) (node (lf 3285391) (lf 9932603412) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208417415) (lf 3408193) (lf 11408998442) (lf 11208417415)) (node (lf 10847144912192639614982) (lf 136350985904248) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 43435743043599) (lf 1116987276057837596) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846332147) (lf 122608700391460) (lf 16846332147) (lf 16846332147))) (node (node (lf 1224988445433233416) (lf 3260781) (lf 909828284765143096) (lf 1224988445433233416)) (node (lf 1071961176664260774) (lf 1135014321366990912) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061571222) (lf 963875884648546368) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66527500640313) (lf 122610311200828) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7896026202252887867526) (lf 10939383824) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711622825) (lf 95669054717968) (lf 16711622825) (lf 16711622825)) (node (lf 942115) (lf 819750797209681966) (lf 942115) (lf 942115)) (node (lf 9445872513900345131228) (lf 81373255860236) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 85837127663781805736230924) (lf 116561320050716) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1613957) (lf 1135001674298916888) (lf 1613957) (lf 1613957)) (node (lf 16712016041) (lf 119860995424346) (lf 16712016041) (lf 16712016041)) (node (lf 3440913) (lf 7969876226739257507860) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1106053) (lf 3440927) (lf 15570108452) (lf 1106053)) (node (lf 1319055) (lf 107214867333178) (lf 1319055) (lf 1319055)) (node (lf 1908935) (lf 9297996766251510611992) (lf 1908935) (lf 1908935)) (node (lf 1941613) (lf 1004393985495842824) (lf 1941613) (lf 1941613))) (node (node (lf 1812045835) (lf 3260747) (lf 118759604551736) (lf 1812045835)) (node (lf 127555698237606) (lf 95665028186147) (lf 127555698237606) (lf 127555698237606)) (node (lf 8929206034056162730178) (lf 1116978477548552220) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712114419) (lf 14966669354) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161240211) (lf 3539321) (lf 990902974870536252) (lf 14161240211)) (node (lf 134152768077972) (lf 117660831318102) (lf 134152768077972) (lf 134152768077972)) (node (lf 1794139) (lf 1135043456814514296) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812360888) (lf 1004421478253002834) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 119307817394325) (lf 94568200822808) (lf 119307817394325) (lf 119307817394325)) (node (lf 1126004372998078618) (lf 1135009369000722448) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7047258149) (lf 1116988373153480750) (lf 7047258149) (lf 7047258149)) (node (lf 2056415) (lf 118756651761676) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1409359877) (lf 3195179) (lf 891820483057057828) (lf 1409359877)) (node (lf 270365) (lf 136350717116451) (lf 270365) (lf 270365)) (node (lf 1663051) (lf 9150548914451132366872) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 1004400582834143244) (lf 7584211047) (lf 7584211047))) (node (node (lf 15944059559941) (lf 3211609) (lf 118760409858116) (lf 15944059559941)) (node (lf 102816082649227) (lf 100066497790006) (lf 102816082649227) (lf 102816082649227)) (node (lf 121510599237781) (lf 14228488360) (lf 121510599237781) (lf 121510599237781)) (node (lf 8121147507) (lf 14497079384) (lf 8121147507) (lf 8121147507))) (node (node (lf 86321931657349) (lf 107212852977692) (lf 8707836088069808390212) (lf 86321931657349)) (node (lf 100617327796375) (lf 94568200732688) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869853) (lf 102266125025338) (lf 6241869853) (lf 6241869853)) (node (lf 16980598971) (lf 81372987424776) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959644179) (lf 963859940656201752) (lf 3959644179) (lf 3959644179)) (node (lf 1581121) (lf 954848893110288408) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 9150449853951027707962) (lf 7047274535) (lf 7047274535)) (node (lf 1056881) (lf 9932406804) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1006706695) (lf 3506487) (lf 1098997064119549988) (lf 1006706695)) (node (lf 1368227) (lf 102266124656698) (lf 1368227) (lf 1368227)) (node (lf 14832722061) (lf 981877088213221404) (lf 14832722061) (lf 14832722061)) (node (lf 1657395039200723048) (lf 1004411578487455764) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 3154239499) (lf 3260771) (lf 127557845188696) (lf 3154239499)) (node (lf 25841409253391) (lf 1135009371618508858) (lf 25841409253391) (lf 25841409253391)) (node (lf 48934106587159) (lf 963870387090407478) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577650871) (lf 1062972119552196658) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838659603) (lf 13087604752) (lf 5838659603) (lf 5838659603)) (node (lf 12416639129) (lf 116558701756432) (lf 12416639129) (lf 12416639129)) (node (lf 193522637176920) (lf 138552693588092) (lf 193522637176920) (lf 193522637176920)) (node (lf 68726792364093) (lf 120955406614536) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 33537051025421) (lf 783712100156727324) (lf 33537051025421) (lf 33537051025421)) (node (lf 1614019) (lf 1116985076766146584) (lf 1614019) (lf 1614019)) (node (lf 66528037642341) (lf 1135012667536048192) (lf 66528037642341) (lf 66528037642341)) (node (lf 3350935) (lf 129752305074196) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3522881) (lf 118758665027626) (lf 1122313)) (node (lf 100616656707719) (lf 138550008840259) (lf 100616656707719) (lf 100616656707719)) (node (lf 1504262753983479822) (lf 7084333436405832597532) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16577880243) (lf 122610042732580) (lf 16577880243) (lf 16577880243))) (node (node (lf 1204243) (lf 3441009) (lf 8117450199120411656248) (lf 1204243)) (node (lf 1466419) (lf 10939662414) (lf 1466419) (lf 1466419)) (node (lf 8120901719) (lf 1135012670488936512) (lf 8120901719) (lf 8120901719)) (node (lf 113643491687329514818043960) (lf 1004418178778546244) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 48929945346057) (lf 117658683621392) (lf 48929945346057) (lf 48929945346057)) (node (lf 136902151184537) (lf 14228488208) (lf 136902151184537) (lf 136902151184537)) (node (lf 1990885) (lf 954865387261345838) (lf 1990885) (lf 1990885)) (node (lf 1139548161054703836) (lf 8559955859918876213260) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88521223348365) (lf 981891931620196380) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630279) (lf 954858788715085848) (lf 1630279) (lf 1630279)) (node (lf 8255283307) (lf 138552693194864) (lf 8255283307) (lf 8255283307)) (node (lf 3391763) (lf 8117540251321749930004) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 972875381952888868) (lf 1597573)) (node (lf 1269903) (lf 107215269986368) (lf 1269903) (lf 1269903)) (node (lf 15637995657) (lf 9150449835259330035736) (lf 15637995657) (lf 15637995657)) (node (lf 1639378441600868458) (lf 882810539452432392) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 5033517067) (lf 3490127) (lf 134152767569976) (lf 5033517067)) (node (lf 127555698237576) (lf 1116988376039227438) (lf 127555698237576) (lf 127555698237576)) (node (lf 8929206034056095482002) (lf 1117009266290393116) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028069) (lf 12819300408) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15944596496403) (lf 3391869) (lf 1044956066809086012) (lf 15944596496403)) (node (lf 1499191) (lf 119857707090010) (lf 1499191) (lf 1499191)) (node (lf 51133398212635) (lf 116559910895662) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445854496202495295672) (lf 1099000918718709842) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 101715631349897) (lf 783715955561054232) (lf 101715631349897) (lf 101715631349897)) (node (lf 68723839311931) (lf 117661971955728) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564549) (lf 954868686333149238) (lf 7852564549) (lf 7852564549)) (node (lf 2023615) (lf 828739301277106188) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2483134469) (lf 3326251) (lf 1062957271447273508) (lf 2483134469)) (node (lf 4362346513) (lf 138549740404771) (lf 4362346513) (lf 4362346513)) (node (lf 12175328519691862294538) (lf 9298140881439586730008) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449960495) (lf 1004418175020449804) (lf 7449960495) (lf 7449960495))) (node (node (lf 95118293049483) (lf 3490139) (lf 134153572876356) (lf 95118293049483)) (node (lf 8633913991695816810658) (lf 1135007172595253302) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 134705007206597) (lf 136350985945208) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986896951) (lf 15570821224) (lf 7986896951) (lf 7986896951))) (node (node (lf 14295441557) (lf 107214061027363) (lf 8707908145663846449220) (lf 14295441557)) (node (lf 9076653869361651925142) (lf 864774695634010128) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053766869) (lf 116561118855232) (lf 139103053766869) (lf 139103053766869)) (node (lf 16846250171) (lf 9127100424) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361555) (lf 107212585173016) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705601568) (lf 9150287705672744402968) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040927463) (lf 9150548933142830039098) (lf 16040927463) (lf 16040927463)) (node (lf 17249050817) (lf 891794094777729044) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4764917767) (lf 3359035) (lf 1099005860212703268) (lf 4764917767)) (node (lf 160535408844834) (lf 11544059982) (lf 160535408844834) (lf 160535408844834)) (node (lf 1941725) (lf 783720903631814684) (lf 1941725) (lf 1941725)) (node (lf 8255348851) (lf 122606955348004) (lf 8255348851) (lf 8255348851))) (node (node (lf 5301985295) (lf 3211625) (lf 129757136912476) (lf 5301985295)) (node (lf 11142112669538808283150) (lf 963875884313002048) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 65426781003847) (lf 864793394311331898) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440295513) (lf 1004413779926663224) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10268893319) (lf 95668450738192) (lf 10268893319) (lf 10268893319)) (node (lf 136902151184567) (lf 100066832859152) (lf 136902151184567) (lf 136902151184567)) (node (lf 193522637144096) (lf 119858311069786) (lf 193522637144096) (lf 193522637144096)) (node (lf 114852675792889672121417788) (lf 7969822176946659196936) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51129237020685) (lf 878301993364799516) (lf 51129237020685) (lf 51129237020685)) (node (lf 1613893) (lf 837764098891923480) (lf 1613893) (lf 1613893)) (node (lf 1621361844068098150) (lf 14227996750) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3293449) (lf 882786895388966932) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1188959098322862084) (lf 3227973) (lf 8117450191423830261802) (lf 1188959098322862084)) (node (lf 127005875364007) (lf 837765199141748782) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033618214931) (lf 783712104586002460) (lf 50033618214931) (lf 50033618214931)) (node (lf 9224480056519836713138) (lf 12819152934) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570207763) (lf 3539313) (lf 8560262128882793775160) (lf 5570207763)) (node (lf 12550856883) (lf 117661972848726) (lf 12550856883) (lf 12550856883)) (node (lf 1549304248486510616) (lf 138549740404814) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 136905775554777) (lf 1099000917779185732) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 31338296188937) (lf 10939662352) (lf 31338296188937) (lf 31338296188937)) (node (lf 33539064487979) (lf 136350985551888) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990887) (lf 954868685796278318) (lf 1990887) (lf 1990887)) (node (lf 1007727) (lf 882782497342259212) (lf 1007727) (lf 1007727))) (node (node (lf 720662262378037388) (lf 1116999920441557020) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027664488512300269574) (lf 9297942723055982067736) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8255266891) (lf 9298276023513268551766) (lf 8255266891) (lf 8255266891)) (node (lf 3277077) (lf 11408850980) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90117) (lf 3490073) (lf 491556) (lf 90117)) (node (lf 990879889489035404) (lf 11544100931) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15503777927) (lf 9150404799263056248856) (lf 15503777927) (lf 15503777927)) (node (lf 15906726091) (lf 122609103093823) (lf 15906726091) (lf 15906726091))) (node (node (lf 10268778631) (lf 3227975) (lf 118759201898546) (lf 10268778631)) (node (lf 8486322021408760414342) (lf 878307492130979886) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 133605092925651) (lf 954865386053386268) (lf 133605092925651) (lf 133605092925651)) (node (lf 13724936103172250681444) (lf 1004411579695415334) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10134659219) (lf 3342709) (lf 990899676335603772) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 14228414576) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14564384921) (lf 138552693555324) (lf 14564384921) (lf 14564384921)) (node (lf 141303956283577) (lf 1062972120894373958) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 84628054252200188107210760) (lf 138551552344080) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 67623924883483) (lf 1116988373152940048) (lf 67623924883483) (lf 67623924883483)) (node (lf 1925283) (lf 1116988373153202222) (lf 1925283) (lf 1925283)) (node (lf 2105595) (lf 1098955282677268492) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1335435) (lf 3162407) (lf 990893079265738788) (lf 1335435)) (node (lf 1826967) (lf 117660831776854) (lf 1826967) (lf 1826967)) (node (lf 14564237449) (lf 963886878691082264) (lf 14564237449) (lf 14564237449)) (node (lf 15906726061) (lf 1004418174752014344) (lf 15906726061) (lf 15906726061))) (node (node (lf 11476787339) (lf 3293523) (lf 14764703804) (lf 11476787339)) (node (lf 10994736881380117200906) (lf 878304194132918326) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 134705007206611) (lf 1134992876326748188) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712114389) (lf 13154902084) (lf 16712114389) (lf 16712114389))) (node (node (lf 1243008891726479364) (lf 3359103) (lf 7748542345840383574084) (lf 1243008891726479364)) (node (lf 65424633258007) (lf 136352529055856) (lf 65424633258007) (lf 65424633258007)) (node (lf 9224371956933029675210) (lf 116560447766582) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255332443) (lf 5460866824533992112136) (lf 8255332443) (lf 8255332443))) (node (node (lf 7969822186296669536392) (lf 878304192119652376) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 516155) (lf 1117010363385823248) (lf 516155) (lf 516155)) (node (lf 16443613413) (lf 1135023666544738358) (lf 16443613413) (lf 16443613413)) (node (lf 8658067577) (lf 7305793435686459179020) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 9463472261) (lf 3195187) (lf 945866977925742628) (lf 9463472261)) (node (lf 12953329817) (lf 95669055676462) (lf 12953329817) (lf 12953329817)) (node (lf 1663173) (lf 783718704608559132) (lf 1663173) (lf 1663173)) (node (lf 131407344877742) (lf 1004393986301149204) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 11610988677) (lf 3473761) (lf 118760812511306) (lf 11610988677)) (node (lf 11611226252) (lf 116561320296506) (lf 11611226252) (lf 11611226252)) (node (lf 8117540287063797563540) (lf 116559910862894) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712130791) (lf 16376389748) (lf 16712130791) (lf 16712130791))) (node (node (lf 7822122132367603810436) (lf 136352529055779) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 66524816023607) (lf 1116976278524854288) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353237) (lf 14228488270) (lf 16980353237) (lf 16980353237)) (node (lf 68727732084797) (lf 990866690986508296) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14698111123) (lf 92369446002716) (lf 14698111123) (lf 14698111123)) (node (lf 140750441922720) (lf 837761899868667928) (lf 140750441922720) (lf 140750441922720)) (node (lf 16040911015) (lf 981901279884951616) (lf 16040911015) (lf 16040911015)) (node (lf 3195139) (lf 93468420816916) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3277117) (lf 108862791794726) (lf 13355786375)) (node (lf 30239724199943) (lf 119859855065178) (lf 30239724199943) (lf 30239724199943)) (node (lf 15906414733) (lf 963864888726962204) (lf 15906414733) (lf 15906414733)) (node (lf 8255332403) (lf 122607894986788) (lf 8255332403) (lf 8255332403))) (node (node (lf 18143082815497) (lf 3506539) (lf 882803388063383602) (lf 18143082815497)) (node (lf 131403384971431) (lf 1116998271643877440) (lf 131403384971431) (lf 131403384971431)) (node (lf 118211661586583) (lf 1135009371954053178) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528306077753) (lf 108856349286460) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159239) (lf 107214866432016) (lf 12282159239) (lf 12282159239)) (node (lf 12953526425) (lf 11275206672) (lf 12953526425) (lf 12953526425)) (node (lf 942183) (lf 6863008546213539004462) (lf 942183) (lf 942183)) (node (lf 141304224719069) (lf 8560172030501967134728) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127663781805736280084) (lf 89620667285532) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1459221259480481796) (lf 981879286968041496) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16712016101) (lf 117661972168790) (lf 16712016101) (lf 16712016101)) (node (lf 3293453) (lf 990873288056471572) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 155655) (lf 3522845) (lf 14093533220) (lf 155655)) (node (lf 10551816850932691550222) (lf 100066833752118) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 15637995717) (lf 7896044216647034552344) (lf 15637995717) (lf 15637995717)) (node (lf 16846250155) (lf 1004384089891045384) (lf 16846250155) (lf 16846250155))) (node (node (lf 11342520453) (lf 3162443) (lf 107764488110136) (lf 11342520453)) (node (lf 128104447402121) (lf 963877534318641198) (lf 128104447402121) (lf 128104447402121)) (node (lf 133605361377491) (lf 864776897878818844) (lf 133605361377491) (lf 133605361377491)) (node (lf 1675407239156768868) (lf 1004423674323501094) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 12013723795) (lf 3424633) (lf 909835981346619452) (lf 12013723795)) (node (lf 16443187349) (lf 138552693776508) (lf 16443187349) (lf 16443187349)) (node (lf 136903762026649) (lf 1135026964140097626) (lf 136903762026649) (lf 136903762026649)) (node (lf 141303956185273) (lf 1004423676739420234) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 119307280507017) (lf 92369916723224) (lf 119307280507017) (lf 119307280507017)) (node (lf 138001260109995) (lf 1116992771199516688) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315726437) (lf 1117009267498352686) (lf 7315726437) (lf 7315726437)) (node (lf 2105535) (lf 9395732492) (lf 2105535) (lf 2105535)))) (node (node (node (lf 7158066364012550996100) (lf 3309863) (lf 118753161871396) (lf 7158066364012550996100)) (node (lf 2214830105) (lf 11275624560) (lf 2214830105) (lf 2214830105)) (node (lf 1908873) (lf 1135023664531472408) (lf 1908873) (lf 1908873)) (node (lf 16980484269) (lf 1004393985764278284) (lf 16980484269) (lf 16980484269))) (node (node (lf 7453250302387237781643) (lf 3424599) (lf 108864805060676) (lf 7453250302387237781643)) (node (lf 102815948431499) (lf 116561320263734) (lf 102815948431499) (lf 102815948431499)) (node (lf 134704470319253) (lf 102266125484090) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443547861) (lf 14966931530) (lf 16443547861) (lf 16443547861))) (node (node (lf 10537312403) (lf 3506559) (lf 9002956971651933814852) (lf 10537312403)) (node (lf 101717107957911) (lf 1135043458626453624) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956382669815962) (lf 864793394579767354) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599027) (lf 7231754255613330292744) (lf 16980599027) (lf 16980599027))) (node (node (lf 1946378259) (lf 116558433378328) (lf 1946378259) (lf 1946378259)) (node (lf 1564859) (lf 6715317487938654404632) (lf 1564859) (lf 1564859)) (node (lf 1892455) (lf 9298276005921082507318) (lf 1892455) (lf 1892455)) (node (lf 8658034801) (lf 8560172032700990390284) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13221601413) (lf 3326259) (lf 990910671452045348) (lf 13221601413)) (node (lf 319523) (lf 107214598930486) (lf 319523) (lf 319523)) (node (lf 15906463941) (lf 92369446354972) (lf 15906463941) (lf 15906463941)) (node (lf 13577380161132323242088) (lf 81368088805396) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1140973575) (lf 3162467) (lf 120960372670546) (lf 1140973575)) (node (lf 129753983303820) (lf 107214866874426) (lf 129753983303820) (lf 129753983303820)) (node (lf 1761367) (lf 837769597523804214) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 1004418177570586674) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691192343) (lf 89620666875920) (lf 3691192343) (lf 3691192343)) (node (lf 1405189058262908952) (lf 783712100156669968) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1135028616763703452) (lf 119860995915866) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 68727329366109) (lf 9127297032) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8043618171440365453450) (lf 94568469258268) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 581699) (lf 963862689435271192) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 9150548936441364922432) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293443) (lf 107762072190996) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355901063) (lf 3440961) (lf 107763548586026) (lf 13355901063)) (node (lf 100617059377319) (lf 136352529481848) (lf 100617059377319) (lf 100617059377319)) (node (lf 61028197523471) (lf 1135001674567352348) (lf 61028197523471) (lf 61028197523471)) (node (lf 16443662547) (lf 122608834625572) (lf 16443662547) (lf 16443662547))) (node (node (lf 1224996691971784716) (lf 3309933) (lf 945857082320977976) (lf 1224996691971784716)) (node (lf 1071961176664260750) (lf 14228676686) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798002144061472918) (lf 981890283158061120) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445950943320) (lf 1004411581708681284) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1253401) (lf 13086867472) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 100067101294608) (lf 16711622809) (lf 16711622809)) (node (lf 106994141370981130044981282) (lf 9150404811357684154414) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1153060609606975724) (lf 6789068428839538032652) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 86322065875085) (lf 963859940924637212) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369543813) (lf 6715398552731947221016) (lf 15369543813) (lf 15369543813)) (node (lf 1117020816129425576) (lf 1117012568583372890) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3457297) (lf 8117450179329202356244) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138821) (lf 3490079) (lf 15838576676) (lf 1138821)) (node (lf 1564833) (lf 105564391079971) (lf 1564833) (lf 1564833)) (node (lf 1630345) (lf 954868684319883288) (lf 1630345) (lf 1630345)) (node (lf 68727060930667) (lf 12818907144) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 2885787659) (lf 3293515) (lf 120958627840056) (lf 2885787659)) (node (lf 127554691580040) (lf 95668451278894) (lf 127554691580040) (lf 127554691580040)) (node (lf 8043744303020015894674) (lf 963886878959517724) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104664576213) (lf 1004410480452206634) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14161436819) (lf 3187075) (lf 990907372917112892) (lf 14161436819)) (node (lf 134152768077972) (lf 1117010366271782998) (lf 134152768077972) (lf 134152768077972)) (node (lf 51133398278219) (lf 819750801236213806) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302812229816) (lf 1004423677276291154) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 101715094446217) (lf 94568939978776) (lf 101715094446217) (lf 101715094446217)) (node (lf 1126004372998013082) (lf 116561117970448) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7852630117) (lf 9298276001523035996206) (lf 7852630117) (lf 7852630117)) (node (lf 2056383) (lf 120955675049996) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483101701) (lf 3244331) (lf 945863679390810148) (lf 2483101701)) (node (lf 2214797329) (lf 136350717468792) (lf 2214797329) (lf 2214797329)) (node (lf 58829979639883) (lf 9298122867041077215256) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211023) (lf 1004410478438940684) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887580933094851559428) (lf 3277145) (lf 120959433146436) (lf 9887580933094851559428)) (node (lf 129205167055019) (lf 107214598438966) (lf 129205167055019) (lf 129205167055019)) (node (lf 134704738771141) (lf 117659288272982) (lf 134704738771141) (lf 134704738771141)) (node (lf 8121147495) (lf 14967046232) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537345173) (lf 13087604771) (lf 9002983993249698086980) (lf 10537345173)) (node (lf 135801968418983) (lf 783709901133381648) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605853) (lf 1116994973712973882) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315739) (lf 666607515668217864) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107127827) (lf 963877532842246168) (lf 6107127827) (lf 6107127827)) (node (lf 11806208975238779568160) (lf 7895909108658213191704) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7449927751) (lf 963886880972783674) (lf 7449927751) (lf 7449927751)) (node (lf 8657969217) (lf 828743699055018004) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1543577607) (lf 3522871) (lf 1044956066809085988) (lf 1543577607)) (node (lf 1400995) (lf 107214867365946) (lf 1400995) (lf 1400995)) (node (lf 1810629) (lf 92369446633500) (lf 1810629) (lf 1810629)) (node (lf 1657395039200706664) (lf 1004418175557320724) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5301723147) (lf 3309923) (lf 129756868477016) (lf 5301723147)) (node (lf 61026049810471) (lf 1135014320964337722) (lf 61026049810471) (lf 61026049810471)) (node (lf 65426915254343) (lf 100066833334326) (lf 65426915254343) (lf 65426915254343)) (node (lf 9150697582724241866934) (lf 1099000916571226162) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838659591) (lf 11544059920) (lf 5838659591) (lf 5838659591)) (node (lf 16711622839) (lf 1134992876326060048) (lf 16711622839) (lf 16711622839)) (node (lf 193520221224992) (lf 117659287814230) (lf 193520221224992) (lf 193520221224992)) (node (lf 114852675792889672658419804) (lf 129751499767816) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51129237069837) (lf 783715955829489692) (lf 51129237069837) (lf 51129237069837)) (node (lf 1630403) (lf 1134999475275661336) (lf 1630403) (lf 1630403)) (node (lf 13282196226605860044900) (lf 9298276011418640646208) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178761) (lf 828743699323617300) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13745036271623) (lf 3547567) (lf 120957688315946) (lf 13745036271623)) (node (lf 127005875314855) (lf 138551552737404) (lf 127005875314855) (lf 127005875314855)) (node (lf 1504262753983447054) (lf 783712102304301084) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16846315731) (lf 122610311200804) (lf 16846315731) (lf 16846315731))) (node (node (lf 1543675923) (lf 3457393) (lf 8707746009480191049784) (lf 1543675923)) (node (lf 63225878437907) (lf 13087146062) (lf 63225878437907) (lf 63225878437907)) (node (lf 5973401625) (lf 14228455502) (lf 5973401625) (lf 5973401625)) (node (lf 113643749955258445145505848) (lf 1004421477313478724) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 31337759285257) (lf 117660831105040) (lf 31337759285257) (lf 31337759285257)) (node (lf 136901614182553) (lf 117659287601168) (lf 136901614182553) (lf 136901614182553)) (node (lf 1876163) (lf 837765195719196718) (lf 1876163) (lf 1876163)) (node (lf 1153060609204256988) (lf 9395535884) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 121506840682645) (lf 89620667564060) (lf 121506840682645) (lf 121506840682645)) (node (lf 56630687948871) (lf 7895990173451506008088) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315742795) (lf 1135043459767304312) (lf 7315742795) (lf 7315742795)) (node (lf 3178773) (lf 8707836061681529323540) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138823) (lf 3227941) (lf 101159096746020) (lf 1138823)) (node (lf 1564827) (lf 13087604814) (lf 1564827) (lf 1564827)) (node (lf 1777861) (lf 9298023787849274884120) (lf 1777861) (lf 1777861)) (node (lf 1639378441399517284) (lf 1004410478170505224) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 9597722763) (lf 3539279) (lf 13153894460) (lf 9597722763)) (node (lf 1400875) (lf 1116999921649516590) (lf 1400875) (lf 1400875)) (node (lf 121510599237843) (lf 1135023664799907868) (lf 121510599237843) (lf 121510599237843)) (node (lf 139104933028053) (lf 14966784056) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 15944596496389) (lf 3416479) (lf 7453376426261984362564) (lf 15944596496389)) (node (lf 31339772796967) (lf 119859854573658) (lf 31339772796967) (lf 31339772796967)) (node (lf 50033349713947) (lf 95669055258670) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056315) (lf 1004423677678944344) (lf 2056315) (lf 2056315))) (node (node (lf 119309428007049) (lf 878297595049787416) (lf 119309428007049) (lf 119309428007049)) (node (lf 68723570860061) (lf 119860995244048) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564517) (lf 864791191529979958) (lf 7852564517) (lf 7852564517)) (node (lf 1958111) (lf 7231952416195958210572) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630618117) (lf 3359023) (lf 1098986069003108388) (lf 4630618117)) (node (lf 270353) (lf 138549740724348) (lf 270353) (lf 270353)) (node (lf 99740291233317385788735498) (lf 1116976278525575192) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449927727) (lf 1004421473555382284) (lf 7449927727) (lf 7449927727))) (node (node (lf 10537246859) (lf 3318163) (lf 115462009143366) (lf 10537246859)) (node (lf 8633859947400709554314) (lf 1135014320695902262) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510330671253) (lf 138550009200764) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986798647) (lf 15571083368) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537312389) (lf 107215269134371) (lf 9003074065242245660740) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 116558433288208) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733455517) (lf 963875884916981824) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846119099) (lf 828737101985251336) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361547) (lf 1116982327987077144) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705568800) (lf 9297861658262689251352) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577798375) (lf 1135009369001164858) (lf 16577798375) (lf 16577798375)) (node (lf 17249018049) (lf 909808493555646484) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4765048839) (lf 3391803) (lf 1099008059235991588) (lf 4765048839)) (node (lf 1315106069256880132) (lf 13087637582) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1810573) (lf 819749700650844188) (lf 1810573) (lf 1810573)) (node (lf 7852679251) (lf 516132) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222795) (lf 3228009) (lf 134155183489116) (lf 11745222795)) (node (lf 11142328850567594852390) (lf 963877535526600768) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 47834326425623) (lf 102265856311354) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440295481) (lf 972878680487878712) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12282175639) (lf 107214061027344) (lf 12282175639) (lf 12282175639)) (node (lf 101717107875993) (lf 102265856147472) (lf 101717107875993) (lf 101717107875993)) (node (lf 843877) (lf 1135026964408533082) (lf 843877) (lf 843877)) (node (lf 114852675792886373586534460) (lf 882780298319200264) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51131384569877) (lf 837759151358033948) (lf 51131384569877) (lf 51131384569877)) (node (lf 178127595151426) (lf 864785696656195608) (lf 178127595151426) (lf 178127595151426)) (node (lf 1621361844068098148) (lf 136353669906510) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3326217) (lf 891794094777925652) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1188963496369373188) (lf 3260741) (lf 101167015591986) (lf 1188963496369373188)) (node (lf 127005338427527) (lf 878304193596047406) (lf 127005338427527) (lf 127005338427527)) (node (lf 63227757748243) (lf 9150368772665060474908) (lf 63227757748243) (lf 63227757748243)) (node (lf 2007157) (lf 14966636582) (lf 2007157) (lf 2007157))) (node (node (lf 5570224147) (lf 3178869) (lf 8707836081472738623544) (lf 5570224147)) (node (lf 12282388627) (lf 119860995244067) (lf 12282388627) (lf 12282388627)) (node (lf 14564384981) (lf 117661972627542) (lf 14564384981) (lf 14564384981)) (node (lf 136905775554745) (lf 1004413780866187334) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 48932092846089) (lf 13087146000) (lf 48932092846089) (lf 48932092846089)) (node (lf 67624059232299) (lf 138550008840208) (lf 67624059232299) (lf 67624059232299)) (node (lf 1892547) (lf 864786793483468846) (lf 1892547) (lf 1892547)) (node (lf 1007679) (lf 891789696731217932) (lf 1007679) (lf 1007679))) (node (node (lf 8117288054694580748428) (lf 1134996726765027356) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027736546106338197510) (lf 6863008534118911098904) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7181262891) (lf 9298276025712291807322) (lf 7181262891) (lf 7181262891)) (node (lf 3293461) (lf 972870983906312228) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 155653) (lf 3375389) (lf 13153894436) (lf 155653)) (node (lf 270363) (lf 13087637672) (lf 270363) (lf 270363)) (node (lf 1035945575395639430) (lf 9297978751853001097240) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726059) (lf 122610042732607) (lf 15906726059) (lf 15906726059))) (node (node (lf 11342520455) (lf 3260743) (lf 120958225186866) (lf 11342520455)) (node (lf 8486322024707295297670) (lf 107214061289518) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118211795902611) (lf 837755300114546716) (lf 118211795902611) (lf 118211795902611)) (node (lf 1675407239156768882) (lf 1004413778718703654) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 10403094675) (lf 3252619) (lf 1044942872669356092) (lf 10403094675)) (node (lf 12416606357) (lf 14227996739) (lf 12416606357) (lf 12416606357)) (node (lf 136903762043033) (lf 117659019378774) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905641238745) (lf 1099000917913403462) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 84122774184073) (lf 734172511369134104) (lf 84122774184073) (lf 84122774184073)) (node (lf 94905178124558541550665754) (lf 864791188308672528) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990851) (lf 963886880167477294) (lf 1990851) (lf 1990851)) (node (lf 2105591) (lf 93467883945996) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1597579) (lf 3211559) (lf 1062950674377408548) (lf 1597579)) (node (lf 1826959) (lf 119858043052122) (lf 1826959) (lf 1826959)) (node (lf 15637979273) (lf 981901277200597016) (lf 15637979273) (lf 15637979273)) (node (lf 16980484325) (lf 1004423672310235144) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476885643) (lf 3342675) (lf 15570108476) (lf 11476885643)) (node (lf 102816082665643) (lf 864791194952532022) (lf 102816082665643) (lf 102816082665643)) (node (lf 121510330785941) (lf 9298275991627431346204) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104664461525) (lf 14966882372) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1243008891927830532) (lf 3383707) (lf 7969903274725300846660) (lf 1243008891927830532)) (node (lf 93696104730989123407855638) (lf 138549404860528) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191345281055680184474) (lf 100067101769782) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255332411) (lf 630578717038575624) (lf 8255332411) (lf 8255332411))) (node (node (lf 7969822190145161576584) (lf 864780748853870616) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 516151) (lf 756690509505986584) (lf 516151) (lf 516151)) (node (lf 15906676933) (lf 9150548930943806783542) (lf 15906676933) (lf 15906676933)) (node (lf 8658067569) (lf 7748515293456293724172) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 10000343173) (lf 3227955) (lf 972888576092618788) (lf 10000343173)) (node (lf 105563922071704) (lf 95669054890030) (lf 105563922071704) (lf 105563922071704)) (node (lf 1810635) (lf 819747501627588636) (lf 1810635) (lf 1810635)) (node (lf 62129856946281) (lf 12819005460) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11611119757) (lf 3490145) (lf 129755928952906) (lf 11611119757)) (node (lf 15839109290) (lf 963877535123947578) (lf 15839109290) (lf 15839109290)) (node (lf 9002984002601856041108) (lf 981880387553411118) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130775) (lf 1004410480989077554) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237015) (lf 138551552344099) (lf 1237015) (lf 1237015)) (node (lf 66524279136281) (lf 1134990677302771728) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832803997) (lf 11543642190) (lf 14832803997) (lf 14832803997)) (node (lf 68727732019293) (lf 93467615510536) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12550627467) (lf 92369916755996) (lf 12550627467) (lf 12550627467)) (node (lf 1153027620231119008) (lf 864783497632940056) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577781959) (lf 116561118363712) (lf 16577781959) (lf 16577781959)) (node (lf 3219847) (lf 97866467393556) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 118758396592166) (lf 11208351879)) (node (lf 56628540203047) (lf 11543642147) (lf 56628540203047) (lf 56628540203047)) (node (lf 1062970471896088716) (lf 981879287236476956) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7718199347) (lf 12818284580) (lf 7718199347) (lf 7718199347))) (node (node (lf 10035172900632860393480) (lf 3178861) (lf 7969876243231931924530) (lf 10035172900632860393480)) (node (lf 131403384971407) (lf 1116999922857476160) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798002144061571270) (lf 105564391194688) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528305946681) (lf 122608834625596) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14429642887) (lf 105564055535632) (lf 14429642887) (lf 14429642887)) (node (lf 16711688377) (lf 136350717116432) (lf 16711688377) (lf 16711688377)) (node (lf 942187) (lf 7084369475098456277038) (lf 942187) (lf 942187)) (node (lf 141304224653533) (lf 8707745983091911983112) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85837127663781805736280076) (lf 107212853329948) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1745093) (lf 94568201453592) (lf 1745093) (lf 1745093)) (node (lf 136904835899561) (lf 1117010369560117334) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326221) (lf 7305793440084505690132) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155659) (lf 3359007) (lf 14496235556) (lf 155659)) (node (lf 1319067) (lf 107214598897718) (lf 1319067) (lf 1319067)) (node (lf 13356277897) (lf 837753101091291160) (lf 13356277897) (lf 13356277897)) (node (lf 15772246187) (lf 105012487553032) (lf 15772246187) (lf 15772246187))) (node (node (lf 11342651529) (lf 3195211) (lf 108863999754296) (lf 11342651529)) (node (lf 128105521160329) (lf 981880387217866798) (lf 128105521160329) (lf 128105521160329)) (node (lf 120410953375891) (lf 9150449837458353291292) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028083) (lf 1099000915765919782) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161207443) (lf 3449251) (lf 1098987168514752572) (lf 14161207443)) (node (lf 12349489300) (lf 981902379597906006) (lf 12349489300) (lf 12349489300)) (node (lf 16711884953) (lf 136350717116528) (lf 16711884953) (lf 16711884953)) (node (lf 136904835801273) (lf 1062972121162809418) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88520954912905) (lf 92369177829400) (lf 88520954912905) (lf 88520954912905)) (node (lf 855786745484361882) (lf 864793387331960848) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7852597349) (lf 1135023666007867438) (lf 7852597349) (lf 7852597349)) (node (lf 2056439) (lf 107761535320076) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1089541) (lf 3326247) (lf 120952453562404) (lf 1089541)) (node (lf 2214830097) (lf 11275206723) (lf 2214830097) (lf 2214830097)) (node (lf 15638143113) (lf 8043744270026546003992) (lf 15638143113) (lf 15638143113)) (node (lf 1135037413930598572) (lf 12818939916) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1155085) (lf 3473751) (lf 111063828348996) (lf 1155085)) (node (lf 129205167038635) (lf 963877534855512118) (lf 129205167038635) (lf 129205167038635)) (node (lf 121510599237829) (lf 105564660367424) (lf 121510599237829) (lf 121510599237829)) (node (lf 9298276040563618513108) (lf 14094426194) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 117108525670547) (lf 3539327) (lf 8117540277710028996676) (lf 117108525670547)) (node (lf 101717107859607) (lf 702645106632753168) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 116560716202042) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 8117197971152999383048) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959660571) (lf 116558433640472) (lf 3959660571) (lf 3959660571)) (node (lf 1564855) (lf 6862891440528599253016) (lf 1564855) (lf 1564855)) (node (lf 7449944167) (lf 954868686601584698) (lf 7449944167) (lf 7449944167)) (node (lf 1056889) (lf 9002893890470824935436) (lf 1056889) (lf 1056889)))) (node (node (node (lf 882786900221427845) (lf 3359031) (lf 1044953867785797668) (lf 882786900221427845)) (node (lf 352291) (lf 102266124582947) (lf 352291) (lf 352291)) (node (lf 13624713357) (lf 116559508111388) (lf 13624713357) (lf 13624713357)) (node (lf 1657386792662171752) (lf 122605479100436) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 3154255887) (lf 3195235) (lf 129756465823826) (lf 3154255887)) (node (lf 15839109260) (lf 1116994973108994106) (lf 15839109260) (lf 15839109260)) (node (lf 48934106587207) (lf 864791195288076342) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781975) (lf 1004421476105519154) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838675991) (lf 107212852920336) (lf 5838675991) (lf 5838675991)) (node (lf 12953526455) (lf 837755296490422288) (lf 12953526455) (lf 12953526455)) (node (lf 1827035) (lf 14228488304) (lf 1827035) (lf 1827035)) (node (lf 68727329366077) (lf 107761266884616) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1286173) (lf 94568940011548) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 981877087944785944) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 9150566950839874437184) (lf 1908841) (lf 1908841)) (node (lf 3318163) (lf 118757188632596) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13356032135) (lf 3473729) (lf 111062083518506) (lf 13356032135)) (node (lf 96218610196615) (lf 138550008840227) (lf 96218610196615) (lf 96218610196615)) (node (lf 1504262753983479878) (lf 6715398554930970476572) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 16443662515) (lf 122609103093796) (lf 16443662515) (lf 16443662515))) (node (node (lf 1224996691971784712) (lf 3285391) (lf 990893079265771576) (lf 1224996691971784712)) (node (lf 1071961176664227982) (lf 117660831105102) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798001593970114710) (lf 105564391473216) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943288) (lf 1004413780731969604) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13745439023113) (lf 14228414480) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288604825) (lf 102266124582928) (lf 106115288604825) (lf 106115288604825)) (node (lf 1892581) (lf 9297978763947629002798) (lf 1892581) (lf 1892581)) (node (lf 1153060609606975708) (lf 7231790286609372577804) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 121506572230805) (lf 963877533110681628) (lf 121506572230805) (lf 121506572230805)) (node (lf 15369674949) (lf 6862972505321892069400) (lf 15369674949) (lf 15369674949)) (node (lf 1925227) (lf 1135026967092887642) (lf 1925227) (lf 1925227)) (node (lf 3490065) (lf 8560172037099036901396) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204357) (lf 3522847) (lf 16375513124) (lf 1204357)) (node (lf 1826977) (lf 105564391891008) (lf 1826977) (lf 1826977)) (node (lf 15638143175) (lf 7896071238244798824472) (lf 15638143175) (lf 15638143175)) (node (lf 68727060930661) (lf 14966390792) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5033271307) (lf 3359055) (lf 127555697705016) (lf 5033271307)) (node (lf 1044936279962468488) (lf 95665028358190) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8929188018558074372242) (lf 981901277469032476) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980549875) (lf 12819251250) (lf 16980549875) (lf 16980549875))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 1062964968028782652) (lf 7748434236364146507923)) (node (lf 16376021140) (lf 1117010368419266646) (lf 16376021140) (lf 16376021140)) (node (lf 51133398278171) (lf 837765199745728558) (lf 51133398278171) (lf 51133398278171)) (node (lf 9187586568371679461560) (lf 1062972121699680338) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 119307280490633) (lf 94568201084952) (lf 119307280490633) (lf 119307280490633)) (node (lf 9224227823600260169882) (lf 1116998268757737488) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693637) (lf 7084387493895012302902) (lf 7315693637) (lf 7315693637)) (node (lf 2023663) (lf 129751768203276) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630585349) (lf 3260715) (lf 972885277557686308) (lf 4630585349)) (node (lf 4362346521) (lf 136350717116483) (lf 4362346521) (lf 4362346521)) (node (lf 58829979607051) (lf 981868289167409176) (lf 58829979607051) (lf 58829979607051)) (node (lf 7584210991) (lf 1004411577950584844) (lf 7584210991) (lf 7584210991))) (node (node (lf 1206973497100812292) (lf 3359067) (lf 127556503011396) (lf 1206973497100812292)) (node (lf 129204361715851) (lf 1116992774085738550) (lf 129204361715851) (lf 129204361715851)) (node (lf 119311307415701) (lf 119858311528538) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147479) (lf 14765514844) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108525703317) (lf 11275624515) (lf 8560280149878373056580) (lf 117108525703317)) (node (lf 7010591510958326464662) (lf 819738698689216528) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369885) (lf 1135009372222488634) (lf 8389369885) (lf 8389369885)) (node (lf 16846315707) (lf 7231790284410349322248) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959644171) (lf 981891931351760920) (lf 3959644171) (lf 3959644171)) (node (lf 11806492703664705601592) (lf 8043483061248158040088) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7986798663) (lf 116560715710522) (lf 7986798663) (lf 7986798663)) (node (lf 1056833) (lf 81367887282196) (lf 1056833) (lf 1056833)))) (node (node (node (lf 2617319431) (lf 3211577) (lf 1098999263142838308) (lf 2617319431)) (node (lf 1466531) (lf 105564660326464) (lf 1466531) (lf 1466531)) (node (lf 1941701) (lf 1116985077034582044) (lf 1941701) (lf 1941701)) (node (lf 1990771) (lf 1099000914557960212) (lf 1990771) (lf 1990771))) (node (node (lf 3154239495) (lf 3342691) (lf 134154915053656) (lf 3154239495)) (node (lf 61026049810447) (lf 107215269249088) (lf 61026049810447) (lf 61026049810447)) (node (lf 48934106488855) (lf 1116992774421282870) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 1004410481391730744) (lf 2039929) (lf 2039929))) (node (node (lf 5838921751) (lf 11543273488) (lf 5838921751) (lf 5838921751)) (node (lf 106115288719529) (lf 11544100880) (lf 106115288719529) (lf 106115288719529)) (node (lf 1585337443753328672) (lf 1117010366875762774) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 114852675792889672658419772) (lf 134149546344456) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51129505521677) (lf 878297595318222876) (lf 51129505521677) (lf 51129505521677)) (node (lf 1663171) (lf 783720903363379224) (lf 1663171) (lf 1663171)) (node (lf 1621357445551800420) (lf 117661971955790) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3211529) (lf 7231952420594004721684) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13745036271621) (lf 3178821) (lf 129753781469226) (lf 13745036271621)) (node (lf 127004935774343) (lf 819750800632234030) (lf 127004935774343) (lf 127004935774343)) (node (lf 1728595) (lf 954858788983521308) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 129757338239012) (lf 16846315699) (lf 16846315699))) (node (node (lf 1812111379) (lf 3482023) (lf 9002893914660080746552) (lf 1812111379)) (node (lf 11289920813158002606098) (lf 136352529055822) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 66526426882073) (lf 117659019165774) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643749955257345633878072) (lf 1004423676336767044) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 48929945329673) (lf 119857706909712) (lf 48929945329673) (lf 48929945329673)) (node (lf 9150449853405433495704) (lf 119858310889488) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1876131) (lf 9150422825756193669166) (lf 1876131) (lf 1876131)) (node (lf 1056887) (lf 828739301008506892) (lf 1056887) (lf 1056887))) (node (node (lf 121506840682637) (lf 107212853608476) (lf 121506840682637) (lf 121506840682637)) (node (lf 47834057990151) (lf 783709905562746904) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742763) (lf 9150566962934502342742) (lf 7315742763) (lf 7315742763)) (node (lf 3195157) (lf 8560280123490093989908) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204359) (lf 3260709) (lf 882806686598234148) (lf 1204359)) (node (lf 1826971) (lf 14228455459) (lf 1826971) (lf 1826971)) (node (lf 1908933) (lf 116558433730584) (lf 1908933) (lf 1908933)) (node (lf 1639378441600868452) (lf 891817738707189768) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 10403029131) (lf 3162451) (lf 13288128572) (lf 10403029131)) (node (lf 32438747488267) (lf 1135002774548742190) (lf 32438747488267) (lf 32438747488267)) (node (lf 134704738771155) (lf 8043744272225569259548) (lf 134704738771155) (lf 134704738771155)) (node (lf 16980582645) (lf 1564732) (lf 16980582645) (lf 16980582645))) (node (node (lf 10182728842672787832836) (lf 3441021) (lf 7748524331441874059332) (lf 10182728842672787832836)) (node (lf 31339772796951) (lf 1117012567442522202) (lf 31339772796951) (lf 31339772796951)) (node (lf 12765696388745191374874) (lf 1116988376643207214) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 8389615731) (lf 1062972122102333528) (lf 8389615731) (lf 8389615731))) (node (node (lf 6789122479188201341064) (lf 819744752580083736) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723839311901) (lf 14227996688) (lf 68723839311901) (lf 68723839311901)) (node (lf 6778560549) (lf 9298023804341949300790) (lf 6778560549) (lf 6778560549)) (node (lf 1958079) (lf 8117396131735627300876) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2483200005) (lf 3506479) (lf 909835981346619428) (lf 2483200005)) (node (lf 532513) (lf 138549740404803) (lf 532513) (lf 532513)) (node (lf 15772377291) (lf 1134990677303492632) (lf 15772377291) (lf 15772377291)) (node (lf 7449731119) (lf 1004423672578670604) (lf 7449731119) (lf 7449731119))) (node (node (lf 11610988683) (lf 3375457) (lf 118760544075846) (lf 11610988683)) (node (lf 8633913990596238000266) (lf 864793393975787578) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 134705007206549) (lf 819750800967778350) (lf 134705007206549) (lf 134705007206549)) (node (lf 7986667575) (lf 15839256684) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108525670533) (lf 117660831105059) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 963853888912556048) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353243) (lf 105564659908672) (lf 16980353243) (lf 16980353243)) (node (lf 9298289549712696230074) (lf 74770817515528) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550643867) (lf 1116999920173121560) (lf 12550643867) (lf 12550643867)) (node (lf 106115624272032) (lf 94569275523096) (lf 106115624272032) (lf 106115624272032)) (node (lf 15638257863) (lf 9298276008120105762874) (lf 15638257863) (lf 15638257863)) (node (lf 141304157634752) (lf 945837291111481364) (lf 141304157634752) (lf 141304157634752)))) (node (node (node (lf 9597689991) (lf 3506491) (lf 101166210285606) (lf 9597689991)) (node (lf 1315106069256880132) (lf 14228676780) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1941645) (lf 864785696924631068) (lf 1941645) (lf 1941645)) (node (lf 7852679219) (lf 1564708) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222791) (lf 3260777) (lf 129757942218856) (lf 11745222791)) (node (lf 11142328850567594852366) (lf 981891934036115520) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 65426781003799) (lf 116560716169274) (lf 65426781003799) (lf 65426781003799)) (node (lf 70926621122665) (lf 1004421476508172344) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14429659287) (lf 100066497314832) (lf 14429659287) (lf 14429659287)) (node (lf 136901614297257) (lf 105564391079952) (lf 136901614297257) (lf 136901614297257)) (node (lf 876645) (lf 136350985551984) (lf 876645) (lf 876645)) (node (lf 139105067245805) (lf 990866690986704904) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51131384569869) (lf 878304192388087836) (lf 51131384569869) (lf 51131384569869)) (node (lf 178125514752004) (lf 94568201175064) (lf 178125514752004) (lf 178125514752004)) (node (lf 16712016103) (lf 138552693194830) (lf 16712016103) (lf 16712016103)) (node (lf 3178765) (lf 909808493555843092) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1188963496839159814) (lf 3293509) (lf 11945869362) (lf 1188963496839159814)) (node (lf 6715398561535624495238) (lf 864786790262095907) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12470512451469747699730) (lf 7084369465202851627036) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727597867123) (lf 1004400584578973734) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5570256915) (lf 3195253) (lf 891820483057057852) (lf 5570256915)) (node (lf 16308953267) (lf 119860995842138) (lf 16308953267) (lf 16308953267)) (node (lf 136903762043093) (lf 119860995883098) (lf 136903762043093) (lf 136903762043093)) (node (lf 136905775456441) (lf 1004418178912763974) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 84626873552489231146975240) (lf 136350381572112) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 67624059232283) (lf 819750793317302288) (lf 67624059232283) (lf 67624059232283)) (node (lf 1892515) (lf 9150449847353957941294) (lf 1892515) (lf 1892515)) (node (lf 974959) (lf 945832893064970252) (lf 974959) (lf 974959))) (node (node (lf 990879889489084564) (lf 1135014318951071772) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12027736550504384708614) (lf 954863186761662488) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 109412288176133265261412394) (lf 1135043453861691504) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3326229) (lf 990885382684229668) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 286725) (lf 3391773) (lf 13288128548) (lf 286725)) (node (lf 270351) (lf 95668787241006) (lf 270351) (lf 270351)) (node (lf 1630405) (lf 7084387477402337886232) (lf 1630405) (lf 1630405)) (node (lf 16040943819) (lf 134155384815679) (lf 16040943819) (lf 16040943819))) (node (node (lf 92919001325701) (lf 3293511) (lf 129754318340146) (lf 92919001325701)) (node (lf 101716168335497) (lf 116559910821934) (lf 101716168335497) (lf 101716168335497)) (node (lf 133605361361107) (lf 9150422815860589019164) (lf 133605361361107) (lf 133605361361107)) (node (lf 1675405039932162148) (lf 1004418176765280294) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 12013707411) (lf 3277175) (lf 1062957271447273532) (lf 12013707411)) (node (lf 16443187379) (lf 14228676720) (lf 16443187379) (lf 16443187379)) (node (lf 16711885013) (lf 1117010366607327318) (lf 16711885013) (lf 16711885013)) (node (lf 136905641238713) (lf 1004418179181199434) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 119307280507029) (lf 878287699444989976) (lf 119307280507029) (lf 119307280507029)) (node (lf 94905178124558541550600218) (lf 116560446799888) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990819) (lf 981901278676992046) (lf 1990819) (lf 1990819)) (node (lf 2105583) (lf 97865930522636) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1335443) (lf 3227943) (lf 1098979471933243428) (lf 1335443)) (node (lf 8191210140627507527822) (lf 119859855032410) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1908953) (lf 116558434009112) (lf 1908953) (lf 1908953)) (node (lf 139104127590573) (lf 1099000913752653832) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624369291) (lf 3359063) (lf 15838576700) (lf 13624369291)) (node (lf 96218878664843) (lf 878307492667850806) (lf 96218878664843) (lf 96218878664843)) (node (lf 134704470319301) (lf 95669055717422) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980549861) (lf 14966898758) (lf 16980549861) (lf 16980549861))) (node (node (lf 86321931657363) (lf 3441023) (lf 9002920942854914785348) (lf 86321931657363)) (node (lf 93696104730989123407757334) (lf 138551552344176) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675162) (lf 1116992774689718326) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255266907) (lf 76974940848136) (lf 8255266907) (lf 8255266907))) (node (node (lf 7969822190145161560200) (lf 878307490654584856) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 516143) (lf 774704908015468568) (lf 516143) (lf 516143)) (node (lf 16443547845) (lf 9150566945342316298294) (lf 16443547845) (lf 16443547845)) (node (lf 1056893) (lf 7969876222341210996748) (lf 1056893) (lf 1056893)))) (node (node (node (lf 13221568645) (lf 3277107) (lf 972892974139195428) (lf 13221568645)) (node (lf 1335331) (lf 107214062059566) (lf 1335331) (lf 1335331)) (node (lf 1941707) (lf 837761900137103388) (lf 1941707) (lf 1941707)) (node (lf 70926084186217) (lf 14966489108) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 774704907278172292) (lf 3514795) (lf 134153975529546) (lf 774704907278172292)) (node (lf 129753983303820) (lf 981891933633462330) (lf 129753983303820) (lf 129753983303820)) (node (lf 9003002017000365523092) (lf 1116988376374771758) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130743) (lf 1004411580500721714) (lf 16712130743) (lf 16712130743))) (node (node (lf 1677910035) (lf 89620398407696) (lf 1677910035) (lf 1677910035)) (node (lf 66524816023577) (lf 92369445945360) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103053717661) (lf 136350985551950) (lf 139103053717661) (lf 139103053717661)) (node (lf 68727732019261) (lf 97865662087176) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14698111115) (lf 92369446264860) (lf 14698111115) (lf 14698111115)) (node (lf 1597507) (lf 92369177919512) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 1117009268706312256) (lf 16577781927) (lf 16577781927)) (node (lf 3260675) (lf 101165002326036) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355835527) (lf 3375425) (lf 101166478721066) (lf 13355835527)) (node (lf 10847144907794593103878) (lf 11544060016) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 61028197556295) (lf 94568469889052) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577896691) (lf 14965768228) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035172900632860393480) (lf 3244397) (lf 882806686598266936) (lf 10035172900632860393480)) (node (lf 855780147877691534) (lf 1135012670153392192) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8191327264458147414166) (lf 116561118822464) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 70926621024345) (lf 122609640030268) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 14429905047) (lf 107215269134352) (lf 14429905047) (lf 14429905047)) (node (lf 12416524441) (lf 138549740404752) (lf 12416524441) (lf 12416524441)) (node (lf 876579) (lf 954863188238057518) (lf 876579) (lf 876579)) (node (lf 139104664527069) (lf 666609713080860684) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85837127663780156267462668) (lf 116559172567068) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1876165) (lf 1116987275789402136) (lf 1876165) (lf 1876165)) (node (lf 15638241449) (lf 1135024768069632086) (lf 15638241449) (lf 15638241449)) (node (lf 3375377) (lf 7748515297854340235284) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408159) (lf 14764703780) (lf 77978150488493595035746308)) (node (lf 1319063) (lf 102265857007674) (lf 1319063) (lf 1319063)) (node (lf 1777863) (lf 9150422813661565763608) (lf 1777863) (lf 1777863)) (node (lf 9224444023324234301610) (lf 122604673597448) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 756688309476966532) (lf 3244363) (lf 111063023042616) (lf 756688309476966532)) (node (lf 101166412513416) (lf 981891932828155950) (lf 101166412513416) (lf 101166412513416)) (node (lf 133605092909203) (lf 116558702166044) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905641320661) (lf 12819185706) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12013756563) (lf 3506553) (lf 945866977925742652) (lf 12013756563)) (node (lf 16376070322) (lf 117658683834454) (lf 16376070322) (lf 16376070322)) (node (lf 1117012018962530456) (lf 138549740404848) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 9445854497302812360920) (lf 1099000918181838922) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 101715631349909) (lf 107213659242520) (lf 101715631349909) (lf 101715631349909)) (node (lf 1126004372998078634) (lf 116560715268112) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7047258181) (lf 9150548926545760272430) (lf 7047258181) (lf 7047258181)) (node (lf 2056431) (lf 108861046964236) (lf 2056431) (lf 2056431)))) (node (node (node (lf 872488965) (lf 3162411) (lf 127550328635428) (lf 872488965)) (node (lf 4362346525) (lf 13087604848) (lf 4362346525) (lf 4362346525)) (node (lf 1044953874094915720) (lf 963853890657894424) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1957999) (lf 14966423564) (lf 1957999) (lf 1957999))) (node (node (lf 15944059559947) (lf 3539287) (lf 115461874925636) (lf 15944059559947)) (node (lf 129204227498123) (lf 981891933365026870) (lf 129204227498123) (lf 129204227498123)) (node (lf 134705007239381) (lf 11544100942) (lf 134705007239381) (lf 134705007239381)) (node (lf 2023543) (lf 14966997074) (lf 2023543) (lf 2023543))) (node (node (lf 14295408787) (lf 107212584542232) (lf 8560262135479863541828) (lf 14295408787)) (node (lf 135802102669479) (lf 92369177477136) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369947) (lf 963872586382098490) (lf 8389369947) (lf 8389369947)) (node (lf 16980599003) (lf 666607514057605128) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107144219) (lf 116561320017944) (lf 6107144219) (lf 6107144219)) (node (lf 1564847) (lf 7084252369413516525592) (lf 1564847) (lf 1564847)) (node (lf 7047274567) (lf 864793390553235514) (lf 7047274567) (lf 7047274567)) (node (lf 8658034753) (lf 8117540246923703418892) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1105927) (lf 3424567) (lf 1062968266563715108) (lf 1105927)) (node (lf 417827) (lf 102266125443130) (lf 417827) (lf 417827)) (node (lf 15906611403) (lf 963862689703706652) (lf 15906611403) (lf 15906611403)) (node (lf 1657395039200723052) (lf 1004410478975811604) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5301739535) (lf 3228003) (lf 120960775323736) (lf 5301739535)) (node (lf 1433647) (lf 1116999922454822970) (lf 1433647) (lf 1433647)) (node (lf 65426915254355) (lf 116560447733814) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577781943) (lf 1004423675128807474) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691175955) (lf 11275624464) (lf 3691175955) (lf 3691175955)) (node (lf 12416639145) (lf 864776894657298448) (lf 12416639145) (lf 12416639145)) (node (lf 1827031) (lf 136353670332536) (lf 1827031) (lf 1827031)) (node (lf 68727329235005) (lf 118756383326216) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 33537051025429) (lf 94568469520412) (lf 33537051025429) (lf 33537051025429)) (node (lf 680003) (lf 92369178198040) (lf 680003) (lf 680003)) (node (lf 66528037642343) (lf 1116998268758130752) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326211) (lf 120956211920916) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7305658333200028598407) (lf 3506497) (lf 115460130095146) (lf 7305658333200028598407)) (node (lf 127005338443943) (lf 138550009159804) (lf 127005338443943) (lf 127005338443943)) (node (lf 1504245711217672206) (lf 6862972507520915324956) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 16577880275) (lf 122609640030244) (lf 16577880275) (lf 16577880275))) (node (node (lf 1224996691971768328) (lf 3375473) (lf 7969876246530466807864) (lf 1224996691971768328)) (node (lf 8781505959233624260750) (lf 119859854393422) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1777753) (lf 1116998271979421760) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950812216) (lf 945863679390810175) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 31337759301653) (lf 14228676624) (lf 31337759301653) (lf 31337759301653)) (node (lf 136902151184553) (lf 105564659515408) (lf 136902151184553) (lf 136902151184553)) (node (lf 1925349) (lf 7084387489496965791790) (lf 1925349) (lf 1925349)) (node (lf 1153060609606910172) (lf 7969660049559096819724) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 121506572230797) (lf 981874339434151964) (lf 121506572230797) (lf 121506572230797)) (node (lf 14295801989) (lf 7084333434206809341976) (lf 14295801989) (lf 14295801989)) (node (lf 7449976939) (lf 136353669906544) (lf 7449976939) (lf 7449976939)) (node (lf 3522833) (lf 8560199058696801173524) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 97860561813540) (lf 1335429)) (node (lf 1269911) (lf 105564391104576) (lf 1269911) (lf 1269911)) (node (lf 14564253833) (lf 864774698855563288) (lf 14564253833) (lf 14564253833)) (node (lf 1639371844329750628) (lf 1004400582565707784) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 2885902347) (lf 3457359) (lf 129754720993336) (lf 2885902347)) (node (lf 1044936279962468488) (lf 107214061568046) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8929206032956583854226) (lf 116558702444572) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16443662549) (lf 14966734898) (lf 16443662549) (lf 16443662549))) (node (node (lf 1220629) (lf 3375485) (lf 990910671452045372) (lf 1220629)) (node (lf 16376070292) (lf 1135024766928781398) (lf 16376070292) (lf 16376070292)) (node (lf 67626206978123) (lf 864786797510000686) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445854497302006923448) (lf 1098993765584617535) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 119309428007061) (lf 107213927677976) (lf 119309428007061) (lf 119309428007061)) (node (lf 35738222026781) (lf 1135012667535654928) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693605) (lf 9150422830154240180278) (lf 7315693605) (lf 7315693605)) (node (lf 2023647) (lf 134149814779916) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1409392645) (lf 3309867) (lf 1044942872669356068) (lf 1409392645)) (node (lf 270361) (lf 136352529449080) (lf 270361) (lf 270361)) (node (lf 12175256455500754599946) (lf 9150566928849641881624) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449960527) (lf 1004413776973873164) (lf 7449960527) (lf 7449960527))) (node (node (lf 1206980094170578948) (lf 3391835) (lf 129755526299716) (lf 1206980094170578948)) (node (lf 6862972516324592599178) (lf 1116999922186387510) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 134704738771093) (lf 11544100976) (lf 134704738771093) (lf 134704738771093)) (node (lf 8121147447) (lf 14967079004) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268876933) (lf 11544059971) (lf 9003002007648207601732) (lf 10268876933)) (node (lf 9076653869361651925158) (lf 837753097467133968) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853205) (lf 105564659630144) (lf 14832853205) (lf 14832853205)) (node (lf 16846250203) (lf 8117233999950018412552) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107389979) (lf 89620399128600) (lf 6107389979) (lf 6107389979)) (node (lf 96718788228421268288241696) (lf 702645112269930520) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6912794663) (lf 1135023666813173818) (lf 6912794663) (lf 6912794663)) (node (lf 17249050873) (lf 882786895388770324) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4764803079) (lf 3277113) (lf 1062977062656868388) (lf 4764803079)) (node (lf 160531180961796) (lf 107215270019136) (lf 160531180961796) (lf 160531180961796)) (node (lf 1613965) (lf 1134999475544096796) (lf 1613965) (lf 1613965)) (node (lf 7986913395) (lf 122606686879780) (lf 7986913395) (lf 7986913395))) (node (node (lf 5301723143) (lf 3178857) (lf 127558113624156) (lf 5301723143)) (node (lf 61026049777679) (lf 116561320345664) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426915254295) (lf 1135007172930797622) (lf 65426915254295) (lf 65426915254295)) (node (lf 66528440393833) (lf 1004411580903374904) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10268893331) (lf 13087637520) (lf 10268893331) (lf 10268893331)) (node (lf 106115288719513) (lf 95668786282512) (lf 106115288719513) (lf 106115288719513)) (node (lf 193522637176864) (lf 1135024765385277526) (lf 193522637176864) (lf 193522637176864)) (node (lf 114852675792889672658288700) (lf 7231925392399170682888) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537050976269) (lf 819744752848519196) (lf 33537050976269) (lf 33537050976269)) (node (lf 1728707) (lf 819749700382408728) (lf 1728707) (lf 1728707)) (node (lf 1621361843598311524) (lf 119860995244110) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3227913) (lf 8117396136133673811988) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9739988966106397196292) (lf 3195205) (lf 7969876238833885413418) (lf 9739988966106397196292)) (node (lf 100617059360903) (lf 878301994572759086) (lf 100617059360903) (lf 100617059360903)) (node (lf 63228026216531) (lf 7895990175650529263644) (lf 63228026216531) (lf 63228026216531)) (node (lf 16309182643) (lf 134155384815652) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422724115) (lf 3506545) (lf 7969885253729721565240) (lf 3422724115)) (node (lf 11289920815357025861650) (lf 138551552344142) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8120901657) (lf 119858042454094) (lf 8120901657) (lf 8120901657)) (node (lf 136905775554793) (lf 1062972120760156228) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 48932092846101) (lf 119859854393360) (lf 48932092846101) (lf 48932092846101)) (node (lf 1531963) (lf 11543642128) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 864786791201767470) (lf 1925351) (lf 1925351)) (node (lf 1056879) (lf 76969840771084) (lf 1056879) (lf 1056879))) (node (node (lf 121506572181645) (lf 1116982328255512604) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630687883271) (lf 9150368770466037219352) (lf 56630687883271) (lf 56630687883271)) (node (lf 7449960523) (lf 1117010363386036310) (lf 7449960523) (lf 7449960523)) (node (lf 3227925) (lf 11140382756) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1597575) (lf 3309861) (lf 891813885987192868) (lf 1597575)) (node (lf 1237135) (lf 14228455491) (lf 1237135) (lf 1237135)) (node (lf 1613961) (lf 963853888912998424) (lf 1613961) (lf 1613961)) (node (lf 16980484331) (lf 1004411577682149384) (lf 16980484331) (lf 16980484331))) (node (node (lf 11476770955) (lf 3227987) (lf 14093533244) (lf 11476770955)) (node (lf 58827831894059) (lf 1135014320159031342) (lf 58827831894059) (lf 58827831894059)) (node (lf 119311307530389) (lf 9150548916650155622428) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905641205973) (lf 1826876) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1243008891927830546) (lf 3506557) (lf 8707755023276515573828) (lf 1243008891927830546)) (node (lf 30239992635415) (lf 1135026965952036954) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765696388745191309338) (lf 1135002775152721966) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 8389615707) (lf 1099000919121363032) (lf 8389615707) (lf 8389615707))) (node (node (lf 7969714099905612644488) (lf 878301993096364056) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1423205656064114716) (lf 136353669906448) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 15906709733) (lf 116560447275062) (lf 15906709733) (lf 15906709733)) (node (lf 9445859000902036996286) (lf 882782497342455820) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630683653) (lf 3522863) (lf 945864778902454308) (lf 4630683653)) (node (lf 10805813401) (lf 138551552704636) (lf 10805813401) (lf 10805813401)) (node (lf 14698504331) (lf 9298275989428408090648) (lf 14698504331) (lf 14698504331)) (node (lf 16040943791) (lf 1099000914021089292) (lf 16040943791) (lf 16040943791))) (node (node (lf 95118293049477) (lf 3408225) (lf 120959567364166) (lf 95118293049477)) (node (lf 8633913991695749628042) (lf 878307492936286266) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134704470204565) (lf 837765199477293102) (lf 134704470204565) (lf 134704470204565)) (node (lf 113038991888536552793096246) (lf 15839518828) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14295474325) (lf 119859854393379) (lf 14295474325) (lf 14295474325)) (node (lf 1515577) (lf 981868287690473488) (lf 1515577) (lf 1515577)) (node (lf 14832853149) (lf 1116998272247857216) (lf 14832853149) (lf 14832853149)) (node (lf 2072701) (lf 882780298319003656) (lf 2072701) (lf 2072701))) (node (node (lf 14698127515) (lf 1134996726496591896) (lf 14698127515) (lf 14698127515)) (node (lf 140750441922744) (lf 783718704340123672) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638257831) (lf 963875879145553984) (lf 15638257831) (lf 15638257831)) (node (lf 3162371) (lf 972858889278357524) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134560903) (lf 3522875) (lf 11140562982) (lf 10134560903)) (node (lf 1315106069256880132) (lf 117660831809622) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15906611397) (lf 94568469610524) (lf 15906611397) (lf 15906611397)) (node (lf 7986896979) (lf 1826852) (lf 7986896979) (lf 7986896979))) (node (node (lf 95667109314694) (lf 3309929) (lf 134155988795496) (lf 95667109314694)) (node (lf 11142328850567594819598) (lf 105564055928896) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12618104419557713788950) (lf 102265856589882) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 70926621122649) (lf 1099000916973879352) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 12282159251) (lf 107214597963792) (lf 12282159251) (lf 12282159251)) (node (lf 136901614297241) (lf 14228455440) (lf 136901614297241) (lf 136901614297241)) (node (lf 942181) (lf 138550008840304) (lf 942181) (lf 942181)) (node (lf 139105067245789) (lf 7969876220142187741192) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85835946946058649289785356) (lf 864780749122306076) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1459221259480481796) (lf 116559776514072) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136904835915945) (lf 1117010363385823310) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195149) (lf 945837291111677972) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1188963496839159812) (lf 3342661) (lf 107764085456946) (lf 1188963496839159812)) (node (lf 8486322024707362447522) (lf 864786796906020910) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12470512453668770955282) (lf 954863187030097948) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727597867109) (lf 1004403883113906214) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5570453523) (lf 3277173) (lf 945863679390810172) (lf 5570453523)) (node (lf 12550824083) (lf 119860996104282) (lf 12550824083) (lf 12550824083)) (node (lf 119311441764505) (lf 14228455536) (lf 119311441764505) (lf 119311441764505)) (node (lf 141303956283625) (lf 1004421477447696454) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 84628054144109948558278664) (lf 136352529055760) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 32439015923739) (lf 864786790262095888) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990891) (lf 9298023799943902789678) (lf 1990891) (lf 1990891)) (node (lf 909375) (lf 972854491231846412) (lf 909375) (lf 909375))) (node (node (lf 990879889489084556) (lf 11544100899) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15503909063) (lf 7896026202248525037592) (lf 15503909063) (lf 15503909063)) (node (lf 16040960235) (lf 14965792804) (lf 16040960235) (lf 16040960235)) (node (lf 3375385) (lf 11945787428) (lf 3375385) (lf 3375385)))))))
set_option maxRecDepth 524288 in
private def p35653 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe361d5838c85070944141427f84a209fa142c25105090af612982bc89330f5c24c449387ae124a13ec25104f913b62a784ec89d7153c27544e98a9e13a219ac3ad06690ce61d68338a28f0eac8a3430384aa0c0a15fc253057d10161e98404892f0f5c24b44e58a9e1392273c54f09cd0efe1d483be877b0ea41de452b8a9a14aa293c54d0a4d14962a685248a531534294524f87a6493a924c35f24914916281924489230f5c24851fb84a647ea938c24123a945fe2a7917ea30f0eb48c3461d84a21872937c8fb0d0d49b60c0926b918220064868800a4d3233c14185bf085d499e80a874b201d203e407820aa4cb00fc1f05263824647668ec83e0a4c303e491a47fb91761fec090484f921a213a92fc2a5071949760de81f8a4b71a1c1f0925990fa240292bc0f72469495612083c2a4a7090c1e15251a3b6240238cc0610e31493e03685c90809493612a87310e560c0a925c0dd01b600aa1f0c3c907c149261d686c702b60ce2923c7b50aa93e4e7e790a303ae3e4a24ac3d7092949160ae922ea48708bc1cb9241835a078a91fc2311192078c405c873101548b611e922ca47b1cc41c7523b85660e3a79bc3ad02b60cd2796c8c1121724344854f299e522f141a18bc09e530d1c1a28ccc9e473ca479681db03ba3c8a796cf3703ae3cb2799c5bf0bd53ca67998f2903b23d7291cc061008a023a91bc7850f1a1da291ac3c9007e04848ec83e0892b19dc24a5225a44a2f42919c3d707a21312914d22918d148c60dd80b903f148be2a786cd07fe13aa24ac113092948b63da8555234a0ee2915c3d50c1a1622914cd3f072e34ca1c8c3ab0721489e1068217033920e62fa80930ad60a8446a886510714896677834119a9488e10a822303394886906823f042e07f290fc109092d487600c801f011d486e9089212a43301140a19217803a023a90ac54f0a1d484e0308282892315342a78490a423171c2e1879ea41f0a941c742f5849e0bd2906c23f0339482e398839087831ee41e0520987ae1252903c5af00ae175c03d920591be1f6645d87d8a40709442df827ea2d30ea412183c0907745a441d5201819a0b7a1c9c3ab072547fe1d58731072547f60de81fea3f7183405482bc85db0ebc17651f9875209041de51f78b1e175a8fac2e923e7190431f8588a3e3133427c51ef849a024c15151ed880a10ba8f5cfc71e9205d484851e98f1a1e0c38b51e78f4a1d5a8f2c15d09d10f7e01d83dea3c7083410b819ea3c3093404c82a290fb22ec43e51df841a085c0d251dd8ff204828edc8bb0ff5467e8cf91d990fe1ff643287fca29315dc2bc873c919f17248a448338f721dba3f5c23b0f6218d41d380cd06ee22f4461892511ea203441d89230fd623cc8eb82df01d603b43278651053616c402a8093005e17d42c582a3106e20cc45d89050f96233c413800f0ad609a40a786b904161e040d4871b0725475e31a83a7019a0b728eac7b90785474e3d483b6a3a31ec42ab51cf87920f7e2ca83dea2cb164c8b251cd8b2e17d4126809304be0a848b38816a3970f4c2a784049fab05ec0ba8fd4a3931bf4385879ea38f05d4090513b81320a82420c913108140ee7e581752161069e0d3859b0b2e44ea0d3d0390b2640ea0d1c1a3041e069a8e2c11309310c961d28324a38700d41ef807723831f5443b51a38742468a8dfc03507bd46f643391bb924a20ea8dcc55703c246de45f88079236201a8dac15d034946ce32891b1a2d222528d7c72d0e561622140c251050145261289148878b0ea41e251ad8b421c1c2f551ab835e147a8d4c23d2346469e2ab91a590de231646388c4a34708f41dd435782b6090c1ab81a4a343141c2ee870e84071a6c3b6420184020834101519f81ee048a12ec59104b946762db805b07f9466e052857d0af615dc15f81c10055466603c919790321f5648a87d48e3301b421747158e321e1438a519591ce206a8c9c56b11ca244c465425f849200e412f51918be6185a8c7c23f034146361ef861b231721e4473c90511cd46263a686888f931f2447f8688a30f1b440b383389117222c4898874a30b222c4898816a30706340c2822687c7166401f83e2a30303e4091517f8da2059c274517d8462082c2aa880d124a22f28bdc1230ff3207447687f8a2f3082c45b891b101d45de44589130fb91bde37b86ff0f3d45d640188c7121d45ce108820f05da1e5419d51718e5e149a8b7c09f018d18762df8289065a01a414146198c3a157430c516d8be6186a8b5c739071d20b62c486430cd21e7a003c007000a20b23b9c1050206089a175c3af05d51dc63b887830ee520b632e82f48fa31f44416515d9056221e45d8886905f45744175169924a23ba440c91311151f063e08880a2cf244c41751658e9a186a8b1c15d044d22863e488a0a2c316bc1fd48d98bae1f163e288d8908f1f24423515f8f9a20da8aec91311c9224e3d28650904b245441242e7875e0b9a3e6c7cd1125456e3d586ee9047244c4114845908a45664828832a2af03bc8aac8c322a723d43f5515182c20594015514f82c6057c015514d82b2055c01543c387520f0a8a5c0cd01d945260368282a28f09041e143b987420ee28a2cb9f09e22e628a1c20f042e07fa8a0c211043207fa12dc24904b544fe3c58783037a0e4289ec06500d2089a1eec3c907b9) (ReplayFast.packedGroup 6 0xe129b4c2a300aa4d9e3e58836a6cb175c9b1c7c510ed4d86038935f84c24d762e682968f271e4c3b7533387564cca93cc04524f200aa9add279011d4d669438554a6af21940d7871f0416134428e535582b606829a9c23d25514d460e48390a5b30aec15b860d25b14d3e45588c0a69b22dc45f534ba566468a9a4c80910dd4d1e06780eaa68b4bc41f0523b8c66033c91d5309a61a0a941e1820d04224c229a1c21107854d0645388bd0ab11f1e0a4814705ea211c3e35305835a4c1299fc1b9037600aa982c39b26094cf60a58182a67706fc0ff53398f0a1e343b753378d921e7a99ac63d08e14cce39a8391266319c43cf532f8c7a0b72996c5d726571f1440c53298f0e0bb2993c86f264b23142ac47cd8f9a2042991c73907254c8624085270f1a13a298fc7bf102e096a98ec0cd0c6a48ea8ffc2a525ba08648ff531b835a0e5c0f25319873a1ea41dc5317845a4c4c31dc39b0c754c5606680eaa62714d4988c7a70aad4c3e3dc9252a61b0a943c187870726086496e530b8536475a984d2dd260f1e3c1c953058e420e1a981c6050571458e2a79162a60323b443452ff8262049c01552fd816e175c3efc7c50fbd4a6694c864ea5f71844232526b8ab249ac0c1413d818204f40fd52898f624a2493a52f985ce0bb431f82bca5ef167497ac04125e70f6c12d92f1904221fa977d1550ab14bb607591d725d746ec3f352e9843e0672973d14f06754b9639d852aa5c7090c1b683c48c771c840d683a30a6a1e9c11888bd117e216440388ed070e0e140f181e50eb21d5c8c680930bea197407b861711ca459c420881505420bd435d863b11994b860ad8338a54f18cc95352df87724acc07552db8c6a4b6a96ec2a505d54b6e95c88f90c9d4b660e48528a5af202c49052d587ca1302969c29b058d4b46108821f033d4b3e0ad833aa59b018414052cba512155a964c5bf05014b1e0df8528a58b18cc23852c3835e14cc38f851ea583165c93992bfa32a186a957c231255d4af611f813503f51dde0e4873b0a51194e3ca84ea8c9b194c3bb864ca57708c42ab52b9845e4ade3d983b8a56b033c1dc80ed25671fb443752b18f6a0ee2352c6250d4a1da2236c43107e211b2957d275255b46dc0f252ab918a20f2954c7b5234e0ee2953c0cf08e14a9694c8650a54723cc32852a1a4b20f6a94fd2590d154a76397852891f321c447c529b8f7e21d294cd2950ab14a5e2ab9295918a23da949c63d05bd48969128650a523228443d528f8e3e1472946c0cf0f9d4a2e10f81a4a5131d64943c8ed117d4a1693a9283a2aa03b2940d0150cb6402a93fc3e110fa204293ec7cf117949ee12083c4a4f3017402f8226a4ef1f2c40852698b3e17aa8abd15724e9497e10588d2a47703ac32792258fde23e290dc043018e483e00d808ea403166492d51f58b3e3cca8e9c0bb0055471e38f91aaa387033c07651bfa00a166480a51b98f4e46a629a8554a34305348be518d8eae164c3ac47eb87561faa41cc24d107145ce1e4918ca2c30944934513b875e47d2496c251243524ae11891b892530f248e149278062471a492c59b2311248e1d091a892370eac92f4919875e48ea48ac3a72401244e1d7920e921b3ca491249078742474a482c3c9237d23fe2fd913a91eb084c8b948c78796458212ec24904b922ee36191a084071edc10142578492095a1ddc3a107750b761d382dc8547093415142a1849a0a8221dc3cd087522e611c914a87fb0f2c1fe4327874a0c9a134c24b04d1099e125826685bf0e9c16f42d9874e0b6216dc3a705b50966124825885ef093c17b43b787420eda1dac3a107690ece1d083b290e700fc1ee43db87920f6a23ec3cf08f90fe61e583f887f70f2c1fd480d90e62032438c87310e1217e439885e90a721cc429483f90e620fa3f7c8730fdd082e463820a9013231c4044899918e2262432c8c711711fb646387ec9007231c401400f90ca003a410c86510411f9643287e48fb721943ed484b90ca212a3e5c8bb0f951f8e45d87e2914722ec45148f391ea23ca44bc8f5112d22ae48688aa8203246c08048ed9236246245bc91b116d216e48d885a919b249446647cf924a1f3a45ac9251169229e49288a6912b249444a4859924a2162426c92510991afe47686be91c723b447f48b391da22ca431c8ed10c5215e4768856911f241444747e1920a1f82458c9151161215648a8854902b244c40a47bf92261efa44ec91311391e06494878091ab24b43c048d392561e02468c9270f01233649187808d7f241c35f45fd91c617f22b5c8d10ad5232e466856a902b232c2b5481391aa15aa408c8d30ad5082e409820a901b205410547f19022082a3e7c80d041504063f88100801f1f3c00747cb8f96003a3e3c7c7001d1f0e3e1800e8f7f1efc007438587460e121c3c3a3070d10de1e6843688730f3421c447f879e11fa923c23d248d48f61d5923ca2e315348b843c187520f02909c251242547962a791e4a457094c915520b8756482a90fc3d7243d49d611d91d0a3471ed48d151e18bf647828e2c67723890f8e1e483e2a4e7165c12f519d879646728b5c3ab22d50ba61d782e885df0ebc17742b784a60ada15dc25305750ae612982b88a471534291444187aa110219bc3ad066d0cee1d6833a867b0eb419e439587560e521c7c3ab071d)) (q (ReplayFast.packedGroup 6 0x53663ec949aa9af17d430d54d590e22442474d1f711be21f41ed484b91c623a2409c2f71096204aa69c7af0dde244443883baa9a31ebc1dd54cf873a34d2a66c6110589532e2b794c98afe1ab2a63c42d052153160b98bc087c70f8c475861aa9830154a0b529187c24a4423e43e390fa0f8a8c4c65b231152fe410825a97d70d0c1a38beaa937015403d545b8dc61a1a75ec6550d0d3866020945a9c1b025428984389c13386422b8e0d1c1239742c8825b102e207c40d88810fc6239c75e8e191c12397470685911c5a110c2298ea91d6a4f368b685f327993af675e84551c3139e637485d69c3b1644a2d4e199c123a8c72e8e0d0b220f8443f88211c12397412e8e0c9c1339e47068e5d0066387401c80410b223824a4d825910321f1471694c1297e3a8a704ce5d006600e40208e1908ae3822a61c1770241519e1bc9466a9833a8c2318ebca97f162c2eb8e990dd2106c75854bd8b5e1752a5dc90d1d3138367068eb8a97303e409054b78e9645caa5ac7512329383620e8e0ca5e70eac1d794ac9c1b3a8c72e859d075a39e41d7920305164bcc02080351c1952ce3358588a96315fc15f54af806a0f848e08078a95b0b341618605057d52ae01a887f10ee1f6c3e2807b068a47daa54c7db00f5529e1a283471a41529642787f0915b225c45654a3820e0c0aa50c14d27ae45d68ba8180907750bc41d8914a9330104a4c825aa93f015c03d549d8cd604242559208a9370a1ca1954999032525e3e29446a92b015c0b9807aa927027c15f5481812602d270ed481075a0ebc2d585af050a018470e54918aee0a12a47c03304b9232e46585d6a64b4c944285251a4a2249aa41c58d290552364508884a65b1644996825c97472e8c2798b42a91716343709206a91303641055487966a0d0c59c54858d461c3aa2ac0f728a9520e32e9474a9030eb41d7947f8b9201b4142547d807a05cca2a51958b2e096c8ca916ca79b02549e680b6a8f705ec03d5473812a51caa3cc0990bf610e2a3bc095016d51d63708686900721444018180a8e7207c3f180b68d072074471868297df35941a28beea8e307e423081fca8df19ac356546d87560eb4a35c1130cee0c0aa34c0ad25a5519e00180050546211417b4d9b9b9e0d146cd5465907e2352a31c3ab075e515a693cd3f0682349a424c65d01ee518c17a88491082476c47d8121068e1a1aa31c343068204849288686a8c3024c05b545f86f251762fa91eea8b74d1412e545990fa0f82a2bc09f056d515609087f904b9514e2d7945180ae0ff2a27c08d052951361108213011a10840d2544b807a512609087f904b5511e2d791f6a88b02340d254438cca03fc23e544188461c5aa1fc25b287b1a1ca1dc8e3103950e632e8686a86f19ac90f543586d604e40d05433875a0ebca18c06104f950be31a864ea7eb13d49fa542d87461c84466542b909a219aa14c7b325bf08e496f542784a609441745425891e13b2998c6752661508e3908758a6f300ac9259378a84300f412b541f85d60bb4154826f0b114e162e69385085d4cd606c93348ad722842b5541d82ba067a9cfc23b019e4e7c2ac541b84860ef2a0cc0330b36505e03d9415a32e096aa09c055006a01eca08d1c107b9503e0a687ad281b08dca05c181100223042ac540983921cec29354078f6e1a6c38953978f4e4e5aa02d2b30775500e0d6872107095006367833ca7ff1e9c2978556a68f08ec9a353fd87ca131a9fdc6bd02aa0c9a9fcc2ed25f21e1c8a353f78a6a07929fac14d0d6a137a9f9c2f127e319ec18a53ef8a6a340a9f6c36527d71eec1e2485390a623229f4d14f00560bec19c53e78d6e0d1437653e5846206bc29892ada55a15529e7c345279d4f8e1a2814b27c31adc1934f6f894614aa6adc1db03ba3dba632cc651ab614c46354c658a5e14d463253df8c6623329eec16709d949ae11b926aa7b714bc5dd53d98e3e4b2a0c1c23703054f5e35a86eea79f052c9e753d5837207e29e9c111021a089a9e8c48109c94f3e3d6823709ee49aa9e6c53308714f2e1b1819ca7930eac0de8226a78f06f41c953c5837e10f429453c3847e055c2848135033d49662cc83e124b21a029e0c0c1027608029c8c1552721216e42d8868a77f027c9de5365a6ca0f829dec60505754ac611e92b0a77715243b753b9837a482a0cac19505294ede11c91d70f6646ec43383baa76b033c11693132767455407553b1854a0e4a91dc7b1047648ea9d7c0dd04ee0bb29d6c8a108fd4eae02180c6a753120427453a789e6053493e8558a74b015413453a385ce087c19e53a18e3e1d629bfd37f03c54e7e238939d912e230a9cdc16709d54e660ae84eaa72f15549438756a72b214c46a52cb8f4e4b2a9c9d24b05d94e3e9c784810f1a149a244c3d707aa1492096c1bf0a8a04b424481fb089214928e9c1bd03f9055e2a2821702b2055c95e813d23a54e4635e8324a71f120429284e9087e45429c6c8bd0aad4e2e21f9389838e14a29c3c80d11354e1603880eca7070d541e287850f0e4dca9c0d2d703c94dfe404885ca6fb01248b7537b8092031a9bcc2a705d54dde1d188590f9e0e140a282f10671232e3e288caa6eb14240d1537184d60ba4173879526e11f3623984710b5e1f3421c537384d60bb49b8c21f06754dbe2148f4aa6db12048bf536b8362) (q (ReplayFast.packedGroup 6 0x1b9e740924f1dd5146675b84d91d761e243cb870f0dce3bb477c8ef30dc21f3428c8e81111e3a0477982230a9e1e5c2a68deb1bea2c7426084f3238a30dc762833d0326369c18d8ed4911f16c412586e10b1a0f342898ef12a56225c6488655111d146677c8ef30dc216341e6854f0a9a493c77585af0a32144c77883d7238a54ac44b8ec519221954127888f902a49ba28cc2230a9e1e5c2a68deb1bea2c7426084f3238a225c61b85790326023419c92128a2f146428b925e8f9b3aec3cb87890e1e153c70d802f0f9a3a04927842e8f9b3bcc77c86e10b1a16c402a85d711be23743ec88e300f655d43e684c08dcf1e5c26c87890e1e3adc75d858f00760f8443f88210dce223c370825d1ce1223e64a888e9123153c744924f1dfd1b9e75d86e70b6216bc57d46e79d763c7c01d858f07c221d44408f0f112221dc3e2887f0fb61f041e487970f121c3c44786e70db21ba476f8dd7112e15e46ef83f11c023a34702c42f03260a1c91c4e0189e246726efce0710463aec57d8f05049620542fd85f70bf2235441f91cb0826013c71385d500f2475c1334dd79e3e153c2a684c1193b3c6428984f11bc132562c785630b6216bc57d803b24b52bee2a78e8d249e3c12447c03b0b1e0f24056854f043a15344478f0f1e3e0f8443a888111222bec1eb91c52a563b4c1278815192237d42798c37257a55540ee8e9e9923153c2198ddf0a6213cc64881352a892bee2a684c11e32144c6f548978a9e1534a9748918a9e15342b286551c1a54bc78c488f8076163c2a683e110f6238c44784c11bd614bc345488f8b1e1f362a7854d02123af424c47818a9e16c42d78e8b249e3c0226ccc9d1d76391c26c87810f9a3bd401d858f09223c4c04a83e110ea227444794e5112d223e44784911e260f344488afb01fe225a57dc89d09223c4c23e8665112f0c24767489188f21efc4488f01099a015c78d84291c4922462a7924f1d16104c02a8e24911f092473947cd8f0212443e685131d5d220e302862c8f9b15340568215043a1f340ff8c948f9b02b4abf84648f0312447838eed0b1e00ec1f08875113a19843c094e51d911e063c08f0c8bfb11c444c85fc8f033c2c0568215043a14bc298878103fe326a3c0c0ad042a087431581ff18c1198605692fa89b3124475d87910f12153c2a684550836107c20384d91e0e3c247858efb099a3784297876f2a6913662488eb709b23c547888e231dfa162c01780570b5e1984441878107f9198644786608f031f5c46d807b09ea175a330c7e12799136604a854f0a9a144c6eb8afb1bc22e6c6f4823b019e18cc3d884d91c023c0c77f84730be61344267889b112e38344068781112203f433093ac89b30f3426684d91c0a3c742ac858b0be622f444a88cd0cc21f32abfc54d1a9614d43158decaafb164412f4c9d993a391aabdc51329c9174e3e285d2a79b239c9e64ec986123b22abcc03b07c221d44408e0d1d5d327625584bf1d7632747348e731cde39b42c7803b07c2144c43a889d29ca0c247304c9d9d7612fc25584b7015a153c10a821d0a9a07fcabc8ef31de23bb477a8ee10a26077464e86a32aa955e601c8e1caa4f0f74a93887eaa972284aa555778aca10e2abac4f70a9e13cc6f243fb80b616dc1fd55738a9207f2ab8c4f71bbd55be79686f2aadb127ca95556b8cba1a22ab4c4b12429559e0a6823709e61e9c9368554913f17cc44f88a1111e21ec21c8003239d55960789234aac701543df55618e9637b2aafc4a7092155760cf830b0349556e3e4887aaab303dc0905557815a085410e854d022e07640fd8513192955562a684f1194112a6254952aaaa7153464d85311bd955462ca9172aa9f1534aa6c0a90c1a1102aa5c87b07b9552626d84d92a8f11a4233925e81af006c06340d381a6035c3df554589e23082a9ec54d2a79550e2a7854d2a4930e610a821d0a9a30dc2988bb9187230a2aa0c33906760bf4a9fc2730b1130e609f81fc976b2ed42988535187154f66128531176153fe43994ff10fd54ee06c932eaa7308c494a8556aa6f14bc6f055358a9e379aa99c7b30c6608e4951d2a3077554c63d89275252b4a5432852a3a54621b2980d3010ead5056a0a807eaa5f042424c552da8b2237aa95c54f0a9a54a2248c66b092154a60848492aa4f1ff4091552587ae471271ac31905e938ae71a924f1c551d6e3d3875aaa47326ca90c52f1929547e39d81c9072554761ce839b180d198e331872105ed0dc6121837107894f6e1288290976b4f6c5da551b86b60ceaa8cc4f7174551d62c694749147476c451812109ea11f2a8bc05b04cd54562b2847eaa2711f400583fcaa231cbc291550f83ae45ee8bd825aaa1b1b842e940b5812a02d2048c3cf01fa02443df550b837e14aaa84c5af00ae0feaa83c32905055416398876aaa0716c49d255018b5e175aa7fc7fd024153f68ee9272a9f71e343c294f98d4e1daa9eec6d127b953de01c80331e5553d615581c5071953be07f82f729de096aa79c03d06f203dc151883522ce211c40b82f70abe096aa78c7b50aad53b6a768ea2a9df210440b54eda5ee3972a75c021057d53a698c87cf10cd4afe95f825a9c33167470c54e581fe5392a73c59d0082096aa72c66508fd538ea4488d2a9c305d403d54df801a0bdaa6ec81f10fa536e2ce804107c1) (ReplayFast.packedGroup 6 0x153c37345fd8ff212a2248c0f9298508961f2842e83ab0f9426240b38b5e16c405988911d7a156c97a85fc816716bc2d880b315f607543e682250bf9075624885af0b6202cc57d86e109de1e5c2e687890e1e07543cd8e470f020d9c09c8d008f0330a425d87808f3712442d785b101662bec37084ef0f2e17343c4870f03aa16ac08b879b1c561e042508c288f0330e43c04e2b844608540cf836706a210349098e828f3712442d785b101662bec370855b0ac61a1c48091db1dae17f407c84a8892316c42d7879709de17343c480b30e1e55d457d85fd1d220896370855b0ac63a2a059c1d50b5e16c42ad85630b56153c2a682251dae0f5c8e28e590922129c33580b30f9a126401f80f1003a0f8491a91cb10ea05d47418e1f1d8e21043cd4e118faa1fd2254c03d02410896254847503aa16bc2d8855b0b56088c10e830b060e17f40598115007a03e411294488f3738d47444225807a0f443cd822502ea3a7c20680471d063b94128828700c24b34a87802b1c56027c17544a98f9a0754254855b0ac603e401f923507c221d444e84f308f912a61858e4683ab16c42d784a91dae39fc2e68ebf0bfa391c0078e2b1c22224437487970f121c5c2ad856325ea1f3422681d51d1a2bec76488fb12062274410825b000a11fc28984610f013a361118215097e55d461494451a0112a675f85fd1c8e16c42d78e7f1c222244374855b0ac639642548e8d15f53afe2d885af1cfe384444886e90f2e17343c487170446153c10a854d022e05dc0d089bd1d7e03e407b8ed7238a3b1c9278e7c9d7f088c10a8e11022e06842d785b1112239fc0bb87970b9a1e2438b86e91852156c91a8e9187ca1f32708c5b10b5e39fc70895431d7e3a7c7488ed701f251f42fe4ed78a9e3a1c9278efc9d9f0c247234e919d22391a75fce9101663afc2ad84230f9a4d1475f855b04b617f2764c55b0ac6516a75fc03f08461f32708ce910166384401e85fc9c2338442fe4ebd88361f32708ce91016616c42d78e7f0ab616ac2a7825b103e1f6475f924f082e38440b98ebc9d7f16c42d78e7f0ab6096c40f887d1d2202cc76380f71d7e51f474f4ebf8ab6108c1f087cc9d7b472c027807a9d3f153c70f924f1c213a462d885af0b9a045c2fe800f1c563a4402080330f9a10242118e1e9d23156c12d881f10fa3a4422b87cc9d23156c1f04e8d8f9a3a2e020925a9cff153c76b924f1cfd38ae2a78e2a9d130a1c90945fd8a9e17f2742c09f05753966255952a9ca7153405084409c93394ca928e489ca3114c7194e2f8476455a700c00f08ba38ba007c00f088e3802721c1dd016d380e25184909c03380c700800f2a9e3aec72c84451ce6390c2218e689c8700ec2fa80930b1645cc1f0887f0fca14d405b4e21a6c647da701ce751c03003c75d8e011c06164401c825b103e21f41f084431ded380e7238e030bea003c01c8ebb0b22388475784a92a56223c75284ab1d6e52dc7614e218492164401c854f079e390c753924f1cf616c412d8817103e110ca2c8e209c870f3c2fa85af088611147528eb722e60f843a588751d86205418486651d2d389623b92769c4317d440a86650cb63b141848ef89c07003caa78e909c0300e475d85911c0621fc1f08e009c073aec410957c9c03003c2258ea4801f003c7238e5f08b200e475d859104923aac75f92730be602544478e01097612f47014e1d88a63bda703c6e10b1a496a2e9c5d310ed380e1e68817103e21f41f08ef11df21f3432d88149c03153440f881b0fc6239c05b861b1bd707346efc73f0a95375e2d8805504cd369e1d286b71199327630282bc911f1294a9545fd8b6216bc2b0ce57249e39aa28cc23d0f6a0eec8d2924689b3065cab4400f801e391a059c54f0b6216bc721924f1ca1003e26c8eb7001e02cc20d87890f2e1c3c1f287910f1215346f5852f1be611543b440b39d6e136400780b30952106c1f2854f0a9a146464e8f1e8a333aec3c887890a9a1b84788851308aa1da4ab08f1c8a2b145437186e11db9145678f86e91dbd02ce75d8f0f0a2a02cc37186e11db23c240cb84b5242914563c4879708361c3a059c0b308363c22059c4a91e0e153c2038efb099a0f946f2400f9d6e136475d85192ada3a941e4858f0076003c0598f071e1e196c1f0887503aa20541248e6c83ab153c2d885af1d0a493c77d40b39d76163cab69578801f1464007956d1d5d003e2b28eb709b21464752803b1d76163c1f0887510fe1f0444e87e5111e380c7878ddf1c42003c23f800d001603ec07e85150c6e02cc07180e1295d038e9c38470816700ec0ea80e301651456a848da6801f380c01d858f07c221dc3e2887510461f042b0854f0e4e145400795091df6493c74280552a06099ca0985d7295e175435b863502961b7407080e324bd003e393803b0b1e0f8443a889d0f8221fc2b383c91bae11e400780d3012617f26ebcdd71b4f103c77d400f8a9e11e46d3800f1df601549278e848bfb02b42fe4ddf885214622fec63708ca18442fe4dd78aca1584a894da788f20fd43df488f89b23a9401d8ebb0b1e0f844478e7710fe208401d825c911f3a9401d8ebb1c3a223a64ac87f10420972648c0cf0476237697780ec911f3adc752856500763aec2c783e110ea227492d8ebb0dc655ec73083051cc51f362a785b10b5e)))) (q (q (ReplayFast.packedGroup 6 0xd3c148559f85f2482a78ec2f92416085c19e47c382963c7203cc0790faa1f0a8d3c7b5234e2b9aacec7ad2b31566e35a84e0ab3308dc99255978f621562acac14b03014c969f184f72649564e0b28284ab2316bc996558f89e6378aac6c77302d1562e35b83450de556263d886490ab1561e27b8d4ea82b00cca0a43ed8d560fb23a0c741119956160e481c1092d4666019948f00ae4662ac1c7d900f156060b3833aaa2f16dca8b557f82664dea9d0c4f71aa94e0611792bd873a241a8c2c545257908160d79381274107a68c2843883cf079c10281e8aafb213c78e557b8a6a47dc8db81e89bef30ec2798df6aaf337bc6e283431b3d55be0348282aadb2f3c676834119a50fb61f685a8aacb121401555618a7a1da2aafd55f1bdd01b60368280a8571ebc11a942aaabf13dc613555788ea4ff2aaac53709021302aa2c6b70296497aa9ec06100be0cf2a9ac7ad046e13dc2ac40d78022035a5f0c4f117c135565f384f31aa954be3ec8836aa57462c8e748879056221c8ce551b806a5542a72c23d29c9545602b94aea8574f8ca1583b6aa27353c1a38d3897af0d0c5eb550f80623cfaa7bc23529ed53f61a28ca8a9f313ec6a954f789ee5392a77d247234a2b9aa72c7b5264e2b9aa61c03b0b624d92a5bc021018d52862a18768a93355bc2ac52cd84d64b32413c7e1104d52565de84f31965522635b86f2a8fb4704482545b9e5a1562a2cc1bd0721192646188f30c9151561718642a89332b465d8399195549ae0a6926aa88b048c00680b6a86f32ec620839d1959242648486eea86b2d245b6839b16f550961e1820d0721507e3c7878729f14d962c79364a8071994a7753f7807253f29ecc4f529414de6a139378a79b47cca0f53a7846e4e9a8bdc6c922f54f2e0498e42a78b00e4a8753bf8a5e4f629d6c03d28a920ee31a883aa737163ca4c538784624fda0abc20f02ad4b6e3d992da925b50cc4964f0b8b723c2a4d9c23113653bf611d8efc9c4713c47115363807a096a9a0c58f24c94c6e2ca916ca633142ca1a5313874e522297dc243279504f62a2813c8d4b150c35252ef84724c52954c23b25513c1e0b18f06a59b056ca8d5291808253da944c6c9284949fe1cd9402a4df14fc9e2525b845e4c628fbc2312625246639c891887bf0f241ef48ff849a23fa573c7b5076927ee16093be93bf12aca1b49db93be276c568839713f5276e1cc839d13b5277e55e8ae70736277a8e5c58f12090a8604985f5054147162cc83e0856f4be415b517b8b0e16148a8802b080213aa8b9c6d12735455e2dc85bb0f3d3c7e29a92889e2314ec7884f1d8d6e0c9278dc2a52a3d3c4e2ab939d08e53c462408f0f837e149a245c73309153c3610b820f03f5122e0df848b0a7e149a785c5ff0b3e1622784c79d0f2a153c0b284eb00cf019c1134f0784e20cea782c35306d209fa781c5b104cd3c0618281fc9dff08d40c049b38a6215524d8c9b11366162271bc4f11c6d2c4e2798b129dfb03349d9927492471ed44914efb819e18cc2394ef58cda1ab2774c09f05793b963c3878f0ed13b7e3db870e86e31eec1b84ebd8e620be41c8821706693a462838e838d461c5273ac6332a6139b61b581a09ca708c40f14e3d84764ffa71dc22f263538de3d693d69c471eb411b934127e915ae741856b2abe394c7118e3b1e22114c2e683e5001e3c6caab84431e11388e2b5955f1c4638dc2298f129c6f388c729856b0b9a38dc08b800f08a638f271bc79b0ad613342298e470ad6394c711854f042a087471e81fb1cea075c7744e238f36394c2b585cd1c461334296854f042a08747488e7503f6045c25f800f1cda144c2218e369d230f942988e6c9ceb0f946494e238a5a394c2b5955f1d06085410e85cd1c72003c08b81fb083e045c1118215033e388c0ba83e52a7939b62a7854d099a3782729c4570ad73a0c3cd83cb01661734752858f1d22003c7238e011cb23af42b58e3b1ce23c747888ecd04920104332927f0bda17cc7298f088ad73af42e68e911c8e39640078ea50b1e1e6c2b58e311c7238a433280ff099a0104948456b9d7a17347488e471cb21e6c7008ea50b1e02cc22492f5079639847378e751cda093c266866501fe17cc2b54edd913a11f2767c4cd28853af67678e919d223af4752858f1d063b7492b8ecc9dbb3af47528e830b1e550c9308f109d4f03e407b8eca8ef714743bd87ce9d233af4752879b0b1e00fc1f088750f8202cc74883fd1d3f002c91a4e919d22380c7534e919d7a3a44752858f1d3e023476e95651db13b76752803f1d06163c1f088770f8a045c26180b30a9e47dc75fc4f119f53a7e75e8e830f36045c2a78ebf1db2130c74f8c229db3153c2a68ec98cd6126275fcebd1d4a163cab24ebd9d4a3a0c2c7803f07c221dc3e28eb3016613dc8fb4ea78f363a7e2668eae9d233a0c3cd83f10f993a3601e917a9d073a0c20d8ea49d1710a470d4e89914e2422739ce7303b6399a741c79b0b1e3a0c723803f07c221fc410825b1cbd3a0e2c792f5096e3a0c01a84291c1d3a0e2c780b307c221fc43b87db0f8a175c36a9215085205aca4f8e0e9cff144ca8a8e0c8ad715ac23e4e358a9e1c240cd850e9c575424443881e987307e42a54891806252523e6c5cd085d15862a785608f37153c753924f1cf51e0622b842e8dcf) (ReplayFast.packedGroup 6 0x4802b0ad6151a795bae69c8c61072e34b2b67c0172d9d4a7e94f83e0add3094c16256e7a32e095a82cc59920b14a6e04c929aadcb4bdc7a656e3862e5abc18756e1862e0ca418a56df8b364382b6ec01d0505415e2ca858f20ad5b6e2c885970b3a44e2140c5c305015b662d8932cadaf00d490056d5893e37da8dfd1bf0b36167485c541f8c4e507a252c049094a37daa8ad0072a2a4012b69c65b0d115b4685a92f720215b3e013825502860c52b66c69d1dbd5b2e2cb858b209941b62f9906cad933efc0b99020ad8f3fa40b990eead8b45340d256c3807e4802831c05700aa418ab1ac6772c695b0601e8f34ad7f165c12d56bd8b2a069a64ac035192a472aa50c6a9294153ce35385a89a4f0264a794c819a4e2f6a5ebcd2717ae2f9a5d5cbab19015a766e384f718251bc63d786f107755856b4e8c6697570d1c5d54dabac2a36aa868d0bd21a242c49cd900cad7706bc2988e52ad731aa426056b78f660eeab5ad0b12cc34bdc8065615acc20d1cb0a56b38f66193ab58d09121a21b8c86a56af820e050ab56c7b125315aae1a3834313395aa601c932cad4f08f4b52c7b50ab24694958464b8f66192ab51c69d0e2137966f284f318515a8634e8712ad3f23e495b569d872e34c2b4dcdf70cf158e627b9638aa830d3caf99540aa7f0d3caf981672b02574ca9f557da47a55f4905569987a60f442175697854a0c0491e56738e3e06bc299851c990332041a08bb8acbf0a941624dbd8c8236f434a96729b7b1e3c3c3876b283e1a548f94d9790e22b9a607cc0f0682365a6d5d65f1379321e6d58399073a321a6d5cca5072e36f261fcc3f068236aab4ac5c10c85579e37a84ff2bcd5a4e3d684f128b638da5cbcb4d172d5a4629c8768ad1f0234147568da60a217446291f6ad1718ec8fb46f1a9aa1bc2b44c25305855a1e02d8268ad0b05b43e75683a6ee22f2a44c5cd291159be3c787870a9259ba8d4c13f04012e3609f95f4969f1e8c27b91a8969b2d345a7839b17195a069178588acff1ff4470567d85320cb41494b4d87320e745a6567ba9aa4f5ab3cc30d061e1a5c0a15677847a1562b3ac08d2b8559ce2ff96718c4e1622b37c62b0edd59b622d876eacd718ac41956698c56150c419566789f645faa4cc7ad0d6a13c4a4c56358226125aa43c13324192e56099831697170be4b1a8390970b2e2ca438347068a2e125c5cb9516860d045c556658bfe190a5c4c6b51711598e29b84990989363e2798d8eaa3305aca8c4c07821213025d5cbaf06862eaa5fdcc0706862feab30d6150686267ab2fcae506822adab2ecae306822ad29acc53526b1596e17c94f4acb30a6c16156578d2a0bf4187565586720a1c19e56538f5e0eda6fbc109028536a66fb84f709e230ba60bcc010686305a6cdcda91b3559462cb92f4ac9f08f41188237175d593678393e8ac97182415f4daf9ba2322c1cd8dae8eeb529c3ba564984a60b1aabdc2312af5591e2ca94aeac8b18ac3b55643813a026c113404b8096031ab20c60905754e662819398ac7f16e42e18296ac7b08fc0998367244207f40438081037206ec0158255061958ee27881552c4558e62788c22ac6f0be49059635842e0ce2b19c3d707a21302ab2c3d72ac958c60b39383067958be0108142ac5b08641ca562b8a6e148ab14c14b1b31589e2e695aaac4b051419e56238a6206bc8be56218a6e5022b0fc3d728122c7a9fdc53527f64e1ab0ec52f19893cb61b08f2cac37017c0b4561989e22ffaa2cc30128b1585e1a28f2cac2b269c1a28aa6ac27257c1a28948a747094c12882552745584644c886eabfb0234afe560f8272067ab06c13906ce068ab05c251051d582628191e4ab9f0d44ae7560784761562b02c14b0d6e45d2b01c20f09d14d461809350ab6b0ce419b8163050155f60e282ba8fe355f43f853618ffe0602796c2372b6a3cb427b87ad26c1580610683c2abff1a8c38955fd86ce4dd609c9374a2e3085c8b853bb8f1e1e1c9dd55fb87ca1322afcc5ff0c5957de17c8390abeb151410055f384a2095419b55f1a85a1c841cd89170ead57be2dc85eaa6ff49fc1cd81ad26fd57b62bc857f0c851bd627f86f4abd70c041c855e998ce0e746af55e7a94e1622aefc34f2bbd579633d93d6abc709b403755df84d6577aaf0c0490285571e1b987870f2a17a4ae355df85fa0cdaaeec76b2bb711643b654a787ae0f4c2724d27a94e349a9c1c25507ae19dc2c448f586aa4e0c13588f4abb30d841e25361ab324f3c9b09488abaf0d841df5587ab0e2f7aaeac993132e1622ae9c2fd067157461a19488ab9f0bf497055cb89f6572a3bad15109d51bd624191e48de31bd43ba86f0ab9b13ec24184e4ab97120c8bf55c98d521db2ae3c50d0e2d57160df81faab870d9c14c55c1811a0a62adfc231169d56f629e8528ab4713acad184e4ab7708dc0a58552a5af1c7c0d7875725ae078aadcc26105214d669ac9422a9ef0d1ca7b55b7837e14fc2945175a2ea1bbaadac4f72b671eb42ac526d867e0efa2a9d26d0aa556c617c9186ab5f059c19e55ad84561e8c29a84f726b21d6aad5c071052548fe91f8556ab53052c0a68cd0a7f746dc2aa4d0789e6341a443c8872a2d4e561d286bd272a4feaad3d17306e936a61a383411b51569629a839d29dd562611b9588ab47058424b55a184d6)) (q (ReplayFast.packedGroup 6 0x56ba710ce21239539e62d88e78afdf05eca4f547b80aa51ea23dc057079e1f043df847b28a50406080880eafdb196ca1f57eb86a20c32bf4c50d2f6d5c7e363971eafcf4acc07454a5829652943e157e586da506abf1c1ad07360792102c53304094d36118853123a24d3428e533d86824cf2bf0c0c503fd390e04a8e42a68b00ec2ca934524e54cde2a79336afbf116c16657dd869a0a0ab10c0c50599507e2409620a70f4cc41815101a83e440235dc8590a6a1c840d69305073650b4a11918d270e1ae435d8838afa7166c12d5779a0ce41ec1bc9088840f366c61d40ef808a5de2074c0e9040e03babe7c3a502962032b94c2130442067a3a9c67f0c2a1d4ab1dc217072150a606794288a3f155c9a6851e935726ac61495eb8f765ca24d5c9ab17bd53363d6963a935726ac5e44bb184c25f3a4d6c7352bd526ae1b08b3b2fa62ec43d69775185614d46139275117e23b44d58c0907365a34a11829b299926ae59d89ad13564c243f58bf0afb75cbc93457d9869a0ef2bebc36107795f562c794aeafa709041de836117915f462a48770af9f0d34ac057cd8d3a1c521acc3590d8e1c5abe5c6352f931ec494a975085eb03fc17a57c78b220962140c79505020ceabe2c5df0bca1622ac6d58d044d5f0ebc8830e990358d44ef830e97af2f5c64050598b1e4162703c65b1c0d15be2bb856f0bd55f062bd85730bd55efe2be85750bd55d0e1299742af7b45cc0369580af771b1c19c57b9a67e07e2bdbc08d03455ed601b81d7016d5ece147842b05212f5e1d88bd6aebf13dc3d6975eaf6359c43b557898d3a5e22bd7d71b1ed2076c7c557ad849a024c3df57ab8d363b7abd4c65b08fd4cae2c8948f26565402bd3c53504624e5abd2d751234a5adabd1c20f078922a636284e48d3f22dc454468f8d3e1a3c2c452ad84624ab2bd0c309230d071e29e938a8387071c0e1579f8c560b32bcec15d2f3708fc0cf579986120e42bcac7332efa14a224ac1c925ca1254bca579783925e5639d8390a9ab53543765793867e0f12bc8c5750b0e1ab2bc7c5a10d595df61ea85a32ef95e36bb2866b0cce088427441c3838600aabc5c36b03455e263db836b0e2558ae21e962aa61746ec9855787a6920eda972c1c925c95e1629e85228e671ccc39b8588af0720849395781802e009c0a1562f802658babbfc5bb0d921622bbec6030b115dee00e8142aef30424015568187a20f9cb4041b18f82514a04bd167012e0a8c0d887be85eb199417a57778a925cb2bbac7b9077d5dce2f98438a95716c402a88752956208c9d257718a0a01fa270d597269e1382bb7c535073a4aa28d3c23d234d1fc607a80f301ee1fc2bb6c3ad0d8e1e7a89ed13d05095dae36684eaaecf5d9c174543f8b3650fa339c6730cde1e7abb4c6c90f3e19cc276576781b60af2bb2c6690cce1e7ab3dc2390f5e59ec1dd5763825604ec925529381b24a4abb0c39d2d754c9e3da823d264e0eeabafc86f118a581a360c6c30d821622b38c6212ce15d762f4836905315d6e3dd836524f55d66319864eaeab08e4baa57578d6a13d43795755a80a03b2ba9c6c7259959feb3f8122ab37053427a959aae9f1774ba757518f62581aba7c5e3235d5d363db87688efb1eacb0388c11186242c47986eb0efa1942ba5c347234501fe36284ea80fb01fc000807c8b8b17143cf5749a3c607eaba3c131024e0ebc925822703764bfaba2d4270056492c03082ecae870944177574184725bc2af1c0812bc55cfe1ea83d108c93b262648ec909855cf611c83b8ae7704cc1005465874e18f4a3282deae7318b423247e992161fa2b9bd40501d55cd60ad819c8ff31fe408e54c98b46532431657338c6a2332b98c317061a19b4181572f8ada15dc316572d8c561dc2b95c6010c595ca61b283beae4f1aa4b92c5430ee15c8e0628200ae431a743b8571f86d64b3ab8ec117248504962b58eba823f0494002811eaa731ec4a9c4c478732311ab8dc1d903ba3f22b88c3d32e215c666248cf107363362651c39919455c5e17182809ba31ec43d38dd0a313164c8c445c38c12170a82bc59d20ad12960fb84a4ad7b1844b5e57158f72575aae9c6cb2ba5577e36595de8f870d143e153518e764d42ae6c6c92b995c4e01a91c4ab9f1b2cae754598e6a516237ac6c90de95606368958080db1724036528982c24a22937c73724dd204e1278812914703e4451540f89e2503a9c7c489271d1f1e0a587c6a3db5a648f653a18a861aa46aac13909912f866aa93a117c15c462e08588a5e3425c8458f8920021654b8892f124e55c461f094db00763dd2b87c7ad0aa95c3684a8e1920015c2eb5886e50dd2437a589d70b162626eab85c4f709e226c2b84cbdf09e63522b18d63122fd5a5e370929ea2035a5c8f9502ba2024bdc81557078312089ab82c2a705855c0e64485311b8550eea1d868a8503018414057019ae235e41cb8c74a53f166401f929eadff2ef4b7ec4f719715bee1a18cce91f323e4b5b558fab1e309a94bc7b1252e193a683cccb072e31125e5cd0717a213c45e54d0789ee341ab77d6ef2d6d515617c923c8c931ec432485568b87170ca2a52a5847a4a92b7cccad19720d0c65456f7995a2ef41a38cb8adeb32a45de93cf19715bce07b93f68aa708dc2a948f991f2192ab78d2b72ddf23e4b5956ed8076) (q (ReplayFast.packedGroup 6 0xbb251fc7cd128202b40128019018e4be4014984b30a6117451f98598d521dc2c2bc50730ab0f441eb86a30981614e9849847b08a08b4c2397e3276a2b02c23c807117e47da014c8f5045a4c24056802915822a8c06798472e2a2b4ac23d1f711925f94c2589a3158e06bcbe74029b08e00a4298971530962c7a014c1ad261200a42c288f50606614c495811706c20c32c29c7a12bad611e0d683c7308e0e6c8fb968d255e093431d52f9939223d44ec92f913f24c5e3dd95d6a5f338f4796d809130d38f61a28f2c959727649ee89ec928315cc2c0973f25f225044fe862d13ca18441e9930913ba27d431987a50c9e23dc47788c5113250b477d86af047638f4b56855713e213bc269984327a227b24a0d2f92e7e18442b985810c5a4c24116984b1282614c5608af715de0e6c9df4941878e2c9c4a093171595612e1ea83d73095614e31992970a6a61462988b1eb09f1fb4076532589e6261a97cd73f0c564c943dc83c30422613c97c876cb09f00942c0878f0e620af417552f9aeea4be41839600a5f31ee41e182112eea007c012857b2fba4be2c26c3d507ae5442b9cc6332d594c961e883d508ca4c942b985812e714c96992984d26120f1c4a089f515965a2c593584d8c565cfa992c8f507a20f54992984d26121194c26862b15ee27f45698abb019e08b40d683a32fca2704be787b1274e232458b97512a6a13bcb198b2ab09b15cc2c0973f2e735c5431656018f72580490553258ae616041e883d50e7e5ce41ea83d7264a612e2448523041a61263c183c2a64b23d498487a52bae60241b087870f760b0c1de829b045208441768261264a27944ee89d9130e27e44f880cf0c660e8c39481b72a894c96b468acf13464c94551584787aa0f5caeb87830a46611629a852f13e1610e29a89e8b07f1efc3e9807ab073057427356338d8a529a553c3d307ae1adc35a8aa727ba2b6a9c2c13f098d4a668758adc94330be41874887854a0b0a3e6cae115aa259c16787cd00e2286444385e92d32141c56b48878f6208ec31980cf07a20f4c57288871c4a2b6c27885591186454c4798651307e4e12712c3d307ae24ee0ae850309cd221e57287b1047618cc06783d107a60f541eb89a72a6a13dc0398075117a230c94c939f112a454c47986110be63bec9a38651015a02542d7858b270a119449d84cb27ba221c9928aa69277269c572893b078e2b6c2878e230a6e2b7423c8e248f9b2b843d88ad515c2259c3e6983915d11f364b38ae114321f3456a80cf047603b48a988c32ea249d4277852d15ae0234b1989a70d3654d457247cd95aa18cc06783d107a608ec07691530fda230c47b97510ca213bc3e658418736508ac1fc50915ad60f634d9632af0b0f541eb872f2f0960ee55f871f25ca2b72c1cc0cf047603b48a988c324ea38f48fb852d15ba43ac4f0527d842e083c0fe50eb837e1222874c9e90a2743ac1008513037e2bfc0de8ac3074606a44b7823b306a43a456b9271161614bc09989af160e60bc93e9274b06f18cc57550e98a2643acb9f81bf15fe06f456190e914ba18ac58550e9847a0e648745835819e2baac19d20b0e620c243b65831af4a25bac16c4f709e660b458486c515f160be1e983d702960534c14582d89de13cca538af8b0574aa44b75605a27e49529ecc23f026607f2289c51321d7031452e451389122bfc8a1820103fe045c0998229048226bc56b896f0a262b0c8758b0b0a5e4f6419f834706822c2455594ef85f25eea9ecc3d307ae559c57c84e709de1462875c9af07a60f5cacf920b0e622aac18483410eda1e143db84ed160e2c24b1c97a4a1d30f441ea90e88a2707fc114848915fe0f441ea93d90a262c2c874c4650c224efa289d3d903fe090456b8201026626bc2448aff0a265ddc52e451387aa0f5c34e830b161213dc1a394ef21d6144c87453d983fe090456b87b5040204cc4d78229022e0f4c1eb839914ba2c2cbbb867b0d3a2c2427b83472c0a4f64c14caab27ba2be2c13c1b9025607f2744c6b5068e4fd474486eeb04b09040fe4853846e2d3c42987c2a79308fc9e455c5847e5712c11c543098d60862d19810b0171a8438a52cb8ce6125a8f2c4ff23c9110629a82312595029e0538440a71f14dc9c754b387a60ffca59980ab03f17fc300879eb03b13dc0a583450305606e3358314b03360041e15817841e087c99483c2b02b0ffcb18c6d12c61604e31486230b1160468f985890c0a0baab6dcc971b8a56946f84dbb8f6e1c5a6d7cbc909ee3402651cbbd195a310465c8cbb09ee56922d4c6a10b5132166d78ca3190a0e746dd4ca3872e328a82bc2110f0e0baa81cc2a9058940de3ca87870e2d1a66b6d90572072162c81b468d8d1a1a642c4580f8f0a575a1acc7bb06b1603627b8be482c3058427455058f725412c05c6c509d160261b1941ab00f158c34358058b32495aae5c3d307fe572c2c4580387a60ffc37a8588b003084417657ff9dea0c32247c3d307fe058424757fd8cba0bda247c4e9091e1622b31d6630991580e3c29602aff7168c77a57f9859a027c16257f7839e03d40914c139356304aa6fc37929be0a8a931c03f24c55fd60d7934cafe708c42988556ab6718141608ee8915b08ecad944df8d6a13d40a68633019e11c445684deafe30e9435b88d2a3b3476408f55af8da2) (ReplayFast.packedGroup 6 0x6c60d888748efb14bcab346178c662bd22fdc3d307a210bc52585e90b9a0f5c9f5877d12f62c8cb03823b1182242c2fd95d115664f745889499068e26e4b068b068bf70f4c1e8842f12f617a49f58af32c0e230c8a988bd112a46ec00c8a97266a0f441eb8f4f216243249a3953b006a17ec30b90d308b2433c706888b07b9185e2ca8617231624123bec3d307a210bc52585e927d61734478877d0032256c4f08a848efb0f4c52590bd1e9e015c1e890b1085e17a49f585cd154e1df44b596470c6608f4b564aa795ea18cc952477d87a642f47a7805707a242c421785cd047200d4bd2877d068e1664551d47d00f523c61e98a4b217a3d3c02b83d1216210bc2f493eb0b9a18d432888f112162a9c4bf94af154616643754aa78b9a5f2a551c6af0d6a529c4b94a4b87a60f4421785cd12a228bc5258a1a95071e343c1871294af1edcb504a5393ca496c57b4a4b8f622786ba88633252916de2db968692cf1e343b547cd95764f7458b44dd874a0e9c53b44d789ae2ba43e6984d15ba1374056801915c22a0c4b38efd0a6227840628a5689bb1f344b3823b00322a0c570863509ae2ba41e883d72e7e1844b5684ef09ba2b5c260869b15c91f3626b8ae90a862b5a26bc7cd09ae2784296852f25311f3656b84d713c215143e686110f4e0064541973f015a259c06689a784764ecc2ab4813899e14723e6cae1102614b43e6481389ae27848758add0a5e1f3600c8a830c6a258c4b344d78f9a135c57287a3154e006454183a707aa0f5c118853509ba155445e88c511a650b4c1d47cd8032292c54144dd89e213dc56d8e25134d135e409801915060e9c3d382310a6a2b5c89f8adb0f9a2b740d7871f09ba4d5c56a863d11a6133c26b91790a3913760d7913f15b608c400c8a83074e1554b1188bd116a147426e88cd149718d4570481380322a0c06689668f9b2b5c89f8adb0a6a1e9c00c8a83074e0f441ea83d725ca14dc55f8489035a083410b8ad501b21a8c98c84c1134e13bc8d0401fb08a61444fe40198f9a00644098a4b14a6007c4e483611c7a27e435dc7bb077d007e35d852d2eb6052c11983a50632007c2bd83d307aa0f5c8fc925527d60d843c287830f0e0a0ca85981705da13b40648557117a22543e78a2f1436288c5138a37258a146c7114a539e5a265c8fc8361131d292e40987cd149623d41a691f91391292e4ec91f906c228324cbc36323f10cbe197828292c708ec94b48138f9a006435d852d1026258c4cb8a4b26120f4c1eb8a5315ee2b4c55d80cf074606b49ee8b17164e1ec49d34a5394a60e6c390822d088247dc52dd68d0c2222fc14d8807059202b4bf14a53a6122a8c47a8a109497265c4b193090d7608b4296801f0af60f541eb8319074a052c5258a531582033c8fb88bd0f9e06a40d78ac70a561e0c3c795d707860a0cc004a5382960e94116852d035a0e6c52987a714b645f49fd80e126de428252dc4f709e62bd4575913f15d9294e1cd81ad02960e9411680cf2f9e1f3c1058921100a2174bf19305015a0a6c16486110f4e508a525c22d15ee2b4c06781ad2f9e232493a8b26940b17a4b4c49978d76265c06798091351265e4b193090d7608b42968997301227044cf89a30e420e6c0d6834d077e26e43c2968324e9265e9848997035a60244d14997932e2324c0491f71381265e1d28319261208b42c2801f0ae616042bd83d307ae217c406814502aa265c1418a053012268c4d8930509da0a6c3ca82e8940b27047128b16932f16142b985810af60f4c1eb98091362603c27649638d7608b41e983d714b629cc0678a0511ea292c1d291f7117a23244b197cf0f9e265c0a2815525c6297c3c284ec92c70f541eb81af035a298c9728a5290271f3440997151409204e3e6930f2612006435d852d0a862bac56180cf074606b45838c13305e1ec4c16917c8d7725ec35d95eb12fd1c9e46986b70d6a1c8e4af93dd12e51aee391896307461ec429693f9129a08c44b58557117e23b440388c5117a18cc16783c712a223d44af86bb0d6e260c469853d0e5225da391c7b10a5a4fe44a6823112d6155c46286330e46254447a97f112bd1c8e1eb83d525ca25dc1bb852d0e3e1c9c39189830f72204cacf834d2b3308341e2481392be1ec411885571182242c42783c7261e2524b0984f72b765664ac587c3023216c42e88812a7f325ac29683d507ae00944af83a52eb625fc3d686b712f618cc9fc88bd119a1c6ca8589770e3e15244c153f98f5a54d42a8894909e238944b9402584825f6200cc7cd00320094c2b896e804b25ac4bd863312fe1eac01297c111ea257c9fc83a50d6e233445e95352fca2522012c97f12f625ac4a888f512be00944bf87ab12be0e9431986b727f2233445e953512de14244a44025804a5a629fcc3d507ae1c6c29189770e3e5c544c1402580e202349e7894880331f340128018a7d71eb43d88b22a5f313ec369513f89fa58ca780c13f098528fe12093ea85df09041e04029a2820bba012c9410482007c2bd80252fb20a0a012c241077a00a401293f9043209042c092551e021e1c89f82bd05d1250612097d6805309041de8361018a49543c38241077a007c2bd91412fb900663e680250032250405680c726124be4014984b147e611c585801f0af61ee4b35977507861e3c10897ddafba))))) (q (q (q (ReplayFast.packedGroup 6 0x13bc21d89e103a1203e268805909de0f441eb8af90ef704e4261451389a201643bd8512900b18ccb78477b80b213bc1e883d7026a130a268c05909de134440298550ef5201602c84ef09a216142b985810af626c427b985516291dee27884f313791d0e80086bfa5ee422a02cc45b00b103fe33280fe89a3134457c4681811a281230bc42b0e2917de1b997e88acf1c8438f8ac6864b0e741b884d680b3185c2fb832500b20bc429684ef07a20f4c21780710ace08ec93a88c31192454c43880ed019e0334c1a8a850a86151452980188c2f0c9402c82f109e213cc5838b231372150c2a2853724922c9c4fa8b1b156606bc1d28155046247dc4bd8af3251a22f22fcc7b30ca117de2e6832500b20bc429685671cea17dc4f2854515d517de29695390bee2bac29b8aee8bef18d429684ef306e150c57b8a85221600622b3c4f309e225244bf896f2492150c2a2853712be260c4a68977074a1af438f896b02031ec43198100886f1644a01432589de0c94b198ae9086e159c27b89870a8a26ba2b3c9bd227e27e221bc3d309de529c1ea83d709ce085c3c6852b156e0e943578ae92c6642f421b93eb09ee2c745958b230c2e1c7c080c10111a510de4de89b5135227043d6871f086d13563198648886f5fcc4dc93df11790c9657c843709ae0c9458a805905e216142b985810af613dc4d884cf82720d8c1864437864a2c542a289ed0a5a13bc2c285730b0215ec2a18b17073a13dc4d88537086e2c32192c54513da016429684ef064a135c79682f1073a0f441eb86a3098a0c3c08b833f1c7a4d249c0432594be15142a18b172cb225cc1d88019151627b48fb88bd2376475c5884059864a016426789ed0a8a2be2269c5450a8627f2267c059099e134c27784d5087613c44fc44d580b2151426744d38a8a4c92267c52d09a62c2c26781d189e20742269c54913d1133e26884cf09e22c22268c4f3135d133e0b589e9047e26bc1b884d707322b0c099925c88770f441eb86a315ad016602c84f100b20c9429684ef0b0a15cc2c0857b09ee26c457c85430a6e2c5c5868437073a602426b44378f5a0f441eb8ad7162e1c7c33d8757123e040646297f280b314b402c810103a32c24c1689af06e260ac26b4101961260b44d7837109ae0e5c1ce8ac31616297439887b70d3a591202cc3250a5a13bc1ea83d700b20404586823125ca14e45628b170e4249fc3d3839b26fe216408b8917246619ec3ab410180b204041e883d703a213347be92f71f4907461e883d31f464bdc7bd410187a20f4c1ea83d7099e04040e892f72246133488d41d187a60f541eb903d099a410a080c1d707a20f4c08084cd03a212f47dc92f71fc9074626683d107a60744818912100725fb20e8c09507a600ec1ee8875110210e42ae856524024bd4820410187a20f4c1eb84d1097a040481f92f72239040604a81d703a208c41eb84d309aa04043d3843700764bdc1ee904910ea48044409576886f02541e883d720663bbc89580390e865f4ca1f88170aca2204aa3843a82030f441eb8101206644ac01c859b28765f4a080c095078e0f5c01d83dd10ea21ec44088e3087210dc2ae85650ace0fd423486810f7e3c5c08044d183ae0f441eb8fe725ee3ef2267c3d307ae213404a84d100760f7443a887b1102227447184392ee615742b285f70bf2133c22c9114899f08c429684cd099e11fc77180f901fa078c7ed8805097a233488687a70d0113461e883d307ae43fc26690fc80b301641928aed064a0164268852d09de13cc57a86bf255225aa35fc3d107ae214434d84c5027226a2268c4d715da13cc57a8371135101660d783250a5a16142b985810af6150c1188a730032135c2688b15162e2a2c1b8871f0f4e4ffc1d3863d01b226c445e88c91e2622d43e788cd2f9e147402c85b50cbe1afc44283fc89a313cc11881af221e033c26883711382266c3d3863d0ef63c4a268c231035e2a6c59193eb16560e9c31e871f101e13449a6510f92fe0dc44a44a7389de29cc58b910b873a1ed411881af247e155c08b88bf246623b433d8e0c94e713cc4289352916f1f3c9c6477b8ef64e32428c39d16562704409c6a302720dac18b480f8416203c46988b7102521361e983d507ae442c266910e864b13bc1e983d507ae4f74a5384e72c662ba435787850f1a051410b820f0a56292c55b832510a221344338a73137a2c7457a917913f208ac0d79313153600649c08b2b217b150c85e517989de58cc57489bd227f1514c164a7387a60f5c9ee84ef2c662ba4a53878509ce083c52584f7135e29cc2a2898694e713bc57484f7135e0f4c1eb84e7043e0f54a5387951352085c3c6852b136a1abc0a28ab7064a21344338851046206bc9898543133600649c09653072e29cc96e8ad2956f13bc1e983d715d258cc9ee899f09ee2ada525c33f149542f62778ae915c93cb62a18b169c7b0f541eb92431c7a2b149728b0c9c7b08bc0d781e29c1b1c7c3d487568ef722d426684d50ef52ba61e983d73071216e42d927e95cb60b44d74ae182ee48d256ec6c7066d212600c8a88908b00dc42440ff81fe0de417b884523c12b6eaad83da95af04e42624ad5837a0e3255fd2a10d0d2a9e1248039012a4c7a525c3c51b55278657f984d21d6610c58548f1acc20f44858488b85f20cdc19a878d2c75) (ReplayFast.packedGroup 6 0x6040a589d880f308dc3d38059078e0f441eb884f00f203d40da814b0d6e1f0cac593e303021bbc12780f70b1a16c402a81170062460426387f30a5a208c42088150aaa3c0c0e788bd0c7250b20dac3d107ae27640b7c13f0a8a131a07ac65f0cfa1bba03cc84f1156016403885fb046e4fd403c81810296284203cc05900e217ec11b87a707a20f5c08b8031098e14b42aa88bd119205bc07a81230fe621040da8079036e28440e7c6b70f865ff437741b5878e0f541eb92e50a76277449889d9036a558c9f1416f916a14b4018805907aa0f5c947807925ca14ec4ee895f13b250b437987c32f9e4f8c16b85ad01ee0144133812323b620aa03cc05900e217ec27d8b0c803f007c26983d507ae01e40d781ad163e4b94569407980b2270411b8b2b0f5a007c2968555119221c445e89c108d62cac11b8079153e5d2c00c4079874e134200fc9c108d62cac3d68237128a039c02c83c707a20f4c1eb84c7022e04fc4fe9535118222fc40088ab100e05bc00f81e1039e06040bf8347068a00bc00c8abb153e4f741d38b172c464fd406880cd01aa11e403c446b87a60f5c0a6814b0f99073e0b783d307aa0f5c58f961f0912148c56982170f1a1c6c1d1924309da006458b8af712ae2a7a00fc9fd02de54d446088ab117a1eb41e983d507ae14c400f961f0912148c56982170f1a1c6c1d184ed162e2bdc35a959b274e11ac466416f835206bc2448b1e81cf19ec07389c1165605bca9a88c11216073c19f834723f2135a0b7c0e71656270433d805913fa203c3d6823700b20f4c1eb816f00322a7c1d38325121e073c1a28abb27ba2c5c0a69535117a2134b1180cd130521361d38b1f091206a4268c983019a1f3a192c8c52a69073e3d6805907a60f5c0e7416f8f5a08dc02c83d307ae0d1c0b781cf8dde38dc35b87cc82df01644878911118a21c44d983b72c3e0e5c56940e78cf601643d380e7109a05bc00c81cf064a261c4af83470dde243c4629676864b01641ea83d7073a569429a8513068e1c6c38f85231369073e1ea83d713f20e7429a85130e361c7c2918b1c82df0c94073884d0f4e19ec02c83d507ae24cc291801f02de135cb279247118222fc464890b11da21c40e789f9163a0e7470641cf80b2073c4c3895f068e1bba0e7c39d257a38341a389b482df0f5c1ea85230f4e19ec02c84d113921e140b789bd136a261c4cd89b90e3e26cc1cd83a70c6a22f446686b50d6e28244cf416f87ae0f54291811707a2130c3d38059046e155445e89e10736075c0e7816f15362c8c77e897e82df016411b85551182242c3c2816f1c6e1bbc35b8a09142313ec5564a0987a60f5c9ee834d17162b12502c3d307ae29dc9ee8a8a82df1e1419f834502de281453d8b8b14ed28163c28059074e45f406c8ac117162aa24f0c9f913aa27c44fa895f074e1c7cb9949c993c2575c4e449e187ae0f54291867b09a227843d381cf2bae016490e8a0512a2282406683a722f9283606c896a940b0f440b68f6125ee3d0a4f0c7a700b22812499c7a70cf6016438d89330912007c28989e1140b26d44c3899b136608c40eb88c322a64c544a449e18cf61c6c28987830f4e016411b8555117a27841ce84d7140a575c51b4a058f4e19ec02c82370aaa23044858a0524da1bba502c6b50d6e575c1e983d714464f7450649e18e3627e44ea83a712be233431a89f492bf0f4c1eb86b50d6e2b2a499c71b0f1a1e9c1e983d70352085c27689330a6a261c4fc89d513da279411b83a712af053435a889e92670f4c3c683d7042e13b410687830e3619ec02c85131266135c923839d1182261c4fc89ed12160d1c71b4933878a0d8451b898f12a227245048237169e24cc1cd8a10926724cc1e387eb145d245e3c183c4913f18f4a7144d187a20f541eb85130e361c7c38e8523163a27c44da95ad0232440c8889113113e11fa073c3250a8a045c48b84d101cd247e0de982489a3045cb9140e7822e1e9c02c85850ae616042bd95d514d608dc2aa88bd118623248a98871040202b411b89572e96045c00c84d7148e60941d380cd03525a140734325909a0c9409f84d0922f43ac297972314c5214658693dd155d1346875972307a2298c29784d11fd5213602c880f895e23c2192c1d1096e0c92289c0592f4e4e5c11b8986864b1e9c1e983d507ae0c947ee8fdb1c963f7c7f18535308a261c2448523046e06a410b878d0e3613b44f6954913c90c9633d8325003e3f3a268d2f71f810c963d3805907a60f541eb92e50912148c10682170f1a1e0c276832507360e644c389f913da135c0a682370d6a0f1419f9174864b1e9c02c8acf1346277456286b5029a08dc1ce91752f26135a0e8c8f100b30f441e983d507ae13bc02c81d127ba529c273963315d21e143c6820f0a462b9426084c3064a1aa4185801f149610ee87892f720450c961eb84ef00b20f440e88ae91e022b920e8c80f09a2016427783d107ae13c40e8877b1611074628984d109de074421d89e883a3134402c81d1064a0dc426b839710a21edc4268ac30d3a1cc43b6485189a213bc21d8b0a83a3074402c83d707a213bc42884c10cf6130c08b891f0a6206bc7298807117e245c11891d1164d247e29882310f4e4b5a428c4d109de214248bc4d109de2134428c6811441213602c84ef3079074640784d100b2)) (q (ReplayFast.packedGroup 6 0xb645444479803e11e424444d183c2007c5614489803e26ba23cce2515f111ae01a8aa284cf007c575801f00b201e458583d707aa078456192e515fe14bc1fb87a3117a1c7c1338435119a18cc583443587420e9c42443f78f5a15421f9c6b706861bba0f2c78d0ed907860f081e5003e27a20f0c1e103ca0e1e00f90e883c314b403c81e10f461c841d1801f00b214fc1c3826715562bac1fb886f11a618f4544801907320fca1c3c07903c21e8c39083a3003e01641338aff036e2bac1fb885d10de234c31e8a8900320e645738387067e288414d937087ef23142a841e183c2007c58543f386862b9a0f2c01f03c22c2c0e6801f308608c400f8aeb04ce01e43d183f3151200640f28633003e2c1a0f2c39b0f461c840d683a311aa57c4405887110be19fc0f281b52702211493f43f38e420e8c02c863d11a623142aa41e1af0a07821e3c347062308d4b5b426780f2007c1e983d70621078600f8b07003e2bfc9f581e104cd0c4635a86b73051099e00f896e83c31ca41d18079003e0164ba888bd04ce1ad40f0426780b25d4445e8079003e0f4c1eb8af927ba2aac35b81e1b06e233203ccb09003f01e4535801f0363150c315985882ff0fcc23c927680f301640bf81b100f214242fd808d1445073e3dc92e283672274a2141b18362007c27d854307ae007c1e896b8836305fc00f85850ae616042bd89b1162208dc3d695351186454c47983d107aa150c4b98aed019e03ac330975882ff05fc284801f07a20f5c2a1877a82ff007c0d9817f00b2073c4da898703a222fc40382310a6206bc35483d107ae06c413381e0836316142b9858107a215ec1ea80ad2baa150c0d841d18f5a26ca0bfc1b3003e073c02c83d107ae0534354817f13e208ac18887ff117a0f1c263811703a206021e3c0590a5a5c3a188c01f039e06cc0bf89f1114e4fd40e7873f00b20c440e8c34703a2289a188c7ad04560534a05969329320464bd4858d113a23ecb694267822e608a0bfc1b3003e08dc3d686a9029a016418881172a6a388ca0588c1117a099c19f8347100222ac45a81af0a6224ac00c84d702fe566c3dc83c100e208342fd84b10eda60cc38d91ab078e588caa480e112d50f1e1d183a714f50c4635483d107ae608a133c8c1109e22f44a6826706221f3c06789e4862306a40db89dd2416567c17887c313b1099e1d083a7003227520e8d71509ad073e29c984c8367007c2a383d107ae1aa49c241b18c5611920b7c1b12395054e9e38783228d039e11d928281a70be4186401f803e14240e8407989fe2ba200fc0d3003e01e4073815302de006426b80590a6a1e9c1188555117a21640e683c703662c7449f8a8f074e073c08b811b04ce159c563839b24fe4c140d685130cba0a743e387cf019a25da133c267155e214c178831106c2289a133c34d05f20c420e7c0590a6a1e9c1188555117e201c460880107a60f5c0da8ac7039e0604ab3814b10a1073e19f834514322aba0dac39b248106ce02c85350f4e08c42aa88bf100e0f441e983d507ae4b9429b84c70912148c08b81a9041a085c3c6878303c613b41cd8ac5078a0cfcab3416f80b214d43d382310aaa22fc40383d107aa0f5cad28347163a4b9429b8acf2e3a131a0a9c0590a6a1e9c1188555119221c40a9925b09ad054e1d8801902a6045c91981af02de06d40d980cd019e2a120dac34d062d06ce11880590a6a1e9c2aa88c92f9e13740d9416f876200644ad80590a6a1e9c118855511920e9c506917d2f9e05341e983d70e45054e02c85350f4e08c42aa88bf100e0f1cbb096bb00320e6c0a9894315362b3c4bf87eb1645054e02c85350f4e08c42aa88bf100e5d8400c81af0e3e2304400815302de06d40a58345030106d626e805911e229dc06681b3a2fa0534508416f8f4e14d40d780590462155445f88072ec20064b5d871f02a6078405888bd116a471c04a839b0a3a23b446088ab10020f1c1e983d706324f740b7814d2b3611dc23c817f00e603848be83a70efe24e454b9531252e1f2c3a985af0be620420b7c3c7127a2b1458887eb1409054e4bd80590f4e155446283d307ae256c1d386350e4d034e02c801f00f214d43d382310aaa22fc40380e7137a054c4da80d31291054e1e883d507ae4b9429b89a3098e0e6c0d6811703c5034e02c85350f4e08c42aa88bf100e22f445a871f035e471c28e80d3016202bc0a997612d7600644cd816f0736268a0b7c92f078e1fac4dc4153925e016429a87a70462155445f88ed039a0f1c07c81d70242144c3ac918d0fe61fdc33e85f3113a20543df88e708fa1acc0a983f709c24642069c53500b21e9c9f2839d0032266c77e89b880f3039c1e883d700f205bc4c3407981ce0f441eb807902de27e203cc07910022304a9a4079803e039c1e883d307ae01e49ee81b502de034a07ac1b3251d034e11b87a700b20f1c1e883d71262257c4f6814d0306060408b8031098e14b42aa88c1117a22ac48588952b364fd407a86ef0de616bc02b80f90cfe46043f987c1113a20543df88c72f5210d4069863708e106d600f833f068e006426b91f9129a27544af89310f4e01641e389f50c6a5d443f588bd285a277203cc079067e0d146d591f913b101e611b87a700b20f441eb81b5098e14b42aa88c1121601e4c0e854513b106d602c8117027e) (q (ReplayFast.packedGroup 6 0x1e3c31784ef12d225e41c2895c872b11c4277839488e323c4128847129ca0cfc147842b27b511c628b81df11e21af41d8880b08e11af611e959711861ec412997a5067e1af44228a588d7b23cc8a982510c66470c328807126b90e56478823d0a2e1ec40ef825104a6509c173862f01920e5435e92df25625bc4056886f10da18443f688f32c9229648e196270ca11af60ef825304a20b9c35e8845858a1174b4446bd8762077c52c8845122202b435e845922810e5612a81df284e1e3c129825105ce08641ca87952746032431788f10762145c4b4895d070a11c642a8952870b0954129839512c208f42388981070a252c48d8953018a592248dc61108b2111c9df852912e911c612a8253072a25841d087b1256221bc433886d113223cc23886510862246cade89749237173439488cd12da1abc36c97ab12f91af600c83b103be21144058a4f073229bc2a491a92c7a1af43b849118c66033c11e87b103be48ec075861122a61fb440588c310da23dc5279275234619443bd852d067e1ba42e68a6f14d24ce426848f18a2e1ec40ef94270f2a4e8c4788aa51236077ca1387952746243e4878aa491e324440ef451783be09441298979284e0b9c3c382110a2e576456f451783be23c4a138af10a2e0e641cb8a67164a59bc4f943858e4208f41d281ad23ee14d445e91a710b21f3c18e838490ab1dfc42a491b84a20a3c9ed808d00e226949e785e915c5243e128833f06ce0da44d2890f15c52446a13825304a20b9c10887872bb1243e27b93cf2a6a01c4460829312165222014c25104a61524b3780c500511af634e95868a2f033c11d825104a6509c17387950c5e1e3c10c821f27462ac428b833f06820a3c04689b68a2f1ed41d08ae7234e5394437852d09de2264239847107e210c42758529161e2c6435e81550a2d23c612a825104a6509c173878f2c5a2b2246ec381063e0c8492f48a78d5e0cf242fc0cf2ea9217605692de90ab25944b083971295214629a9352909b279c2988afc90930e64527484590162954408c9cd072e293a405c25504a60e341c782190f1e5d0a402c23910091dee1cc973c8e4718ccb5946f3826657121dbc545027e57ea0efc1df1485081612982c505861844056820483bf1c8c3bd81df2eee274a0efc77b0d0229e439186f314fe2a4c3d98255045e06b41cb8315061e045c19f83b710de20240ef80ad2d111dee54e877b13a6202c3798a7f0d6708bc95e88710d65202e39186f314fe0954128833f0626202c4cc83470682204454c480b82722a1a3bfc0c52d111dee3bf87238de629fc3918a9d10160e741cc89d30ef629e2405ca930e462a7433d86f314fe1ecc40589d30ef629e442487210eaa24844388845120e08e44ac48458de629fc12a8251067e0c34099813f13325e441a0881195ba29d2405c723153a19ec3798a7f108a2a34408880a908b1bcc53f8a930e462a7433d87b307ae29e439085350eae2046490887124b5202e2998e0c8ef709541298ad48de7290c3798a9d0e47094c31582c48de71dec521881113a62a4c3d287230de629e439088490eaa2474c04899912b208cc422880b14ea5d6c33f8a989093094c30880c5059521164058a75301226641a28a99262e281a408c6f314f21c84521877b04a60b144ac86111e3e2a4a407c25520f9202e1a6825504a21ffe19b83350fef1e14bd1477b8ef61bcc53c8255061e0c343e68a9d0736274cbad813f2f211f3635482ef261e5e023bfc255062a04fc543477b86c2281a393c13906251c8e33d8255140e0d8418746f384aa094c361c38d041a61241c746b3846214d4464931087af07241eb468184aa094c91e467f89ee18e2330c7af2ea9197e3c687852b320e4231ec019220118e635b814b1002213c48581810f8618de37785fb822e4fca2d6c5bf0516484a2c2c0190a0e1a6c3c6974f1dbd16061c8838d0c163a122bdc23d0c6601622b9c6f90e021e7a2b3c5b10b22175a2aac59d0b1e4042289c7950f0e1c3a26ec6c30b950ed63d493010769135ebd78f9287af0954129873b07290f4e6268ce72b4a340a1e8c17302ee3d3a02cc7b32545006602c83d309ae08f447880190a0e0f421e9c05911e20064283931714410f461e883d700b260c21e8ca2f003217a426e805907ae006436a83d107a60da481090ef21ee4e6c87c44dd8032141c58344d3a5ba086448d448988b607e21ebc4d300320f5c286868087af0f5cbae801887af01c41eb8949047601644d489b90f621222269c01900b2134c28685fb00e22544517823b0f62122450d44d387ae263a0f0c63503c113463db96a28913033c46e43d7803205ac1eb921d0bd210a400c86d500b20f441e990d087af0cfc00c80590bf60f5c21ac5e905310f5e00c850714410f5645c92eb12290e1e42a881884cf1e3c3b641e184c20b7a03cc3a1035e53a200fc7a70aa9006600c801f13d20064133801f0a9243a200cc1e1003e2b0c1eb83d525ca006403c838707421eb400f805915fe60bcb11983512dd00661eb83d525ca01e43d68387003e016400c843515fe60bc544962301b22baa23cc4590ed50e1e13384790a9207341c3447984ce5e1423c8079003e016457f81d113d111e6133978500f2007c45e91bb09a211e421a8aff12de27a44d79835299a2aac51083511d7a5154130826b0536) (ReplayFast.packedGroup 6 0xa40668635074e095412895af1016247456c975115c64e9c35a837d1179081610281a9048e008c50a93db069e243a123c17d04aa094c91e8251048e4f6c1498263067e0da41a7807112365adc435886f10021fb413282d105a600a427b88b9128d0b4e01488b912f90b4612a825104a641c4841906506f20c7c0c189a084cb267455a895d09ee5e92123c7b30052094c4a78a01047a154a102cadf1456079e0be825503ce0c3c3548b0283cf098c4db823d0f6a0cfc1b4834f23462c84558867f10d506a600b825502fa17340d4869d062a0c3c09f8133067e0da448d8b03142a091c01441a98b9a005c01482552f7e098c48d81a9062a0c3c09f833f040a091c00b817d2eee299a0d4d7bf04c605f42e686a9040a05f4354867b2f7e098c48d85cd03ce5efc13185cd101606a2131c01704aa04cc49041a98052246caaf81a9048f18d402c41e78052079c3788347128e5f2c4db42058052259456f969d2f95079e014897d2f962c820d4d6ab03522ad2013d2b1237a0b7a011c7b50f5a1ec456f89111641005e00b817d0c565ba400bc01704aa094c0be923d0052094452789cd035a08c40f3880f20be0e0416982d1004629240138a5506aa2802011c02905a20b4c1d388dd14021ed401141e7939a08c412a825302fa48f452781ad00520e9c408837906f629549878911132629a43d684f703ce0cfc1a68a490d6e18e4a5282d511a1079e0be8255061e1f34186402780520e9c12a82510f6a4ac4437886704161ffc4664023ae2a295200bc17d0046005c0f387b924a60c8c06389cd02fa009c129801720d23e140ee81d720e63f0c2a1814283cf0954129817d247a0c8c52a881120d1077e43688f310de1fb401482532d660e5497741a986820d0c4dd417d870a09541298665035229bc0be8849073a0e340de89cc82fb077c0d48a6f0cca08142c385750b0615f40be83672ba905f61a78a492006203c1b48a69067e1ea449b8029048e094411a890710d621b448588f302fa50ac14982650b9a4f9c32e859b14ce096431a864b102e184c40a417d80e20cfc11a890710de1fb443588012006203c1b48a69126e00a412a82471492052ca15817d04c6045c07b9421007a0c5440b881f0cf621043df91db12a6198c068812301ca5c6c1da41df8cca06a453787a9040a00a41d3825504a24f6c2e681df132608d40f38add1492299c1a086352d6e422447c905d20f6219c3a383211199079e0d481df132629bc332825514d20d1c844830d061e0e74bc8813f1399077e10282512d1d06a6332820503524f6c128842b051d06a619f82532d120e1401483a704aa0d3c1b3836903be079c3d4839d047a1dfc4ed898513ee275c1c7838d02961adc38d81a9113e278a0f3c0ad005226fc59482350f5e26041dd886f0fda4bba0efc1df157226fc59482350f5e594c43588f10c71077e12982c50c221ea411e890710d621a40f388ed0eaa077c3ac41e784aa094c38d8721071e2684550867f1599077e297823d03ce077c3bf89d683bf077c3bf89f683bf241c435880104aa19ec18a81170a5a094c16296890efe26140ef89ef02963bfc27784f513d6120423184c083cf094c16286112d1202b49c0886f10d22024476853504aa079c1eb875a92430d9c186491d84aa09441ae8adc8ccb0e1452a832384a62112102c385142a081401483a704aa09441298a3b141e19943d4894f20be41a483e80cd04721dec169837f10de219c105942d028a0c8c357833d1415246e11e8237134921264248a548fff1abcb12466594760e6450743d7822e4fc2102ca3b04aa094c1c681bd070a0f5c10244cf8cca519ca0143d7942a0e744e24205870a280412a8253071a06f41eb8a15144a27143d4822f04090e161c28355099e292412a82530ffe2b5401482cf0046246a3ffc7ff099e0e141aa8ab10f4a2574014825313ae08b45248553ad120b1405686112639133e1298845123a0954187830d12225e4409f8117099e1ffc53489cd132614d40a5834509ee154a48ec3610709246e06294ac8fff0e144c0835515724c5c59284cf12350d5612a825106aa1ffa48dc9bf04664c5c5948029019a0954129834512362b441b0977892371eac0148635074e0954129838f071a1c6c0d495448a2f090499d4385940200a4129894f145628ec11d8635070a283c28b89c50482246c77e8395252d246e296852f144a06fcbf045178e42094c1cd8535035a3c7c95783958c2202b41654385926a00a412a824704a62b543f591f71389077ebc896ce80530e540ef8385122200a21c2c395129e08ec1c285172d4a2852488d75b1221077e1ca8517123600a601481de92370e5428b838504aa094450a8a3329ca53dc19f834313163cdc50544cf84aa0d8c98784cf2f85244612a836506e20c3418786a32f010e1628b838491e326fc27b8b289017161c12a85750b0609442be95af10160d441a98b129017095412895af0b0e15d42c1857d1e6e2b74589438583be0e141ca8029942a202c5078399072e280451d802913890df61be88cc870b0e541c28517142921560ae97708d7b1ec43199225268d145e0ef825104a6509c1738787268511c62e68650870b1ed411e839503be0944129942705ce18bc064838525be02b451596f10c225924500438583be509c3ca93a304a6094417382190192)))) (q (q (ReplayFast.packedGroup 6 0x21cc0ca87890f2e57fa506ce71032a12fc505d2f71de52826059950c940f16843838a0585123cca267c379099d159e75d80b30b22159c46f88db10fa239ca6d8ee1140a3bdc4de8e00940b1d448b694d713d127f62978c5090e721cc75d819507ca274c18583071c8e27f42968e691cc239cc2c783db007e467a500c03f23b121ce213887293ef00fca934873832a0f94296854f0a9a27dc76480f113fa3904734803f10e621fc3fe8e73024527f60ca83e513f34bdc75249f78616274a4fac4cd233927ce01c943e93a727044e949f18b364bd24f7c49f060a19e24e9d1bf13a527b62cd956a93d704bc01549e99dda553c74949d58cb619744ea8e6e93cf104473549e5832a14b49fe49e38a9e153476895251e29277612c881d1036238c47386890aca45924ead5431cc1274e72f92f51d4926964d28e96938b0f9477c49c187ca06524d4c5070a120dd2426c0f71da506564d489c5032a38d442689d2832b26a44e2884d024a09844ea89c1032a27044ea808d244527064e289a91382153c34e850e935326a442689c513a704944ea8261052526a64e989d51d66153c046806a909b15344d4878913aa27142d089c1109a14b43c889dd0ede187c4f0c5e10b1127764e28695138127564d4854d13a9276e2a789d99d7e34024ebcc9309e232624eacc4d0a6233f24e9c9c50d3a27024e4cebb024a52ac8e549c193522704aa949c5935214b43c8878913821db4aa949c19352153429a9520937f014cc1f49bd807a4cb24ddc223042a1c1490a842d033926e6041802a936f1c4c03549b589e237ca4d9cecb099a3b1a4d4c52d042a08742a681ff018a26a44d8cd510a5e352a4d7c8c322a6226a4d4c52d042a08740ff87910f1211743b749a5aa4a3aba4d1c13f3049268611182150e0a1c1c0d0499f829a50324cec1db1dcd266e3ec85c48f37015402b879a9333196c32e89939de2263eaa18ec49317033c9974987aa3a2eb41cc8bae8cbf0d3432f8b8b06721e0cbd149858c3e189436049838026006c052808f03325c1a4c0c04326b525fe09c978a92fb1a84348858892f72fc427b8d8a92f325dc61084f1183d25de279957092eb150c03549738cba164c3a685f50d1223ec8b3884129bd25c62cc874b2ab6473a4b0c86d11e61e9431a976f285e2584328496f811a04cc0d1496d8e5e55824b5c7dd28c125a6362871292cb03148c2489b847603aa41fc7b10ca11fbe11d80cd0f6218d444d8895107e1fbc47791d705be03b4075942f0ca2015401785f50b16186c47288eb22ce208c3ec87e328ba540c03d9461035a5f3a4b0c6150c6a08ec06687b1074e21bc43388c50fda46ecba8855701da03ac8eb82df0e8a00bc04985b1119a1b6497e47698d361da24afc3e508c92576331819e92b7167c316406bac723792033c06b00cd25662f185dd0b11255e3d892ba92a7072439d95f6876b0f94397869b0f6e0ed445d84c10d4a187c243858892a31ee4ae4494f91f207ea306c0a90c1a0aea4a6c23f244e07e24a5c309067125261a893548a8306fc2a093d8928f24cc15694fb0b11251624093a90a7245c24a1d4072f561a6c8e4880f1dc924fe0d782310a3d176e11d928480030004005812088ff03e423f457d8afa16fc2de806f0055176638f852f119a22f400f44a78cd6129c904455b8bb6156c2ec45c5806253822e0c5c10b8924f68ae951692730234bae40198032604249bc01930411a3600c868c926b0064c094933803259c2498c019272524be00c8dbc81df0064077492180325f12347c0190d1d247600c979492370064bd8473380321cca488c0192efd070e00c81c2921f0064bdc490780325d1247cc019267d23c600c974e8d83006436048dd80325d8a468c0192e8d229e00c92e6913f0064b62484980325502422c0192a7d20b600c964c90230064b1e480f80323c2a3ffc01926f11f3600c93cc8f8f00649f4477f80324f0a3bdc01925fd1d6e00c91f282af00640ab4759803249e238dc01922751bc600c91ae8cff006441646658032453a331c0192299198600c915080570064015458980321622325c4fd0e2517e612a825106a62b72123c231048d160e3d4877a8aeb18d42fc455380760f721ebc54f2f190ed63979690872b08f4bd2438581ba578a1c0c35329dd0dfe3da967686fb1cbcade437b80725f4a1aac59d20b10c8e2c89362864308e4b5b431f8f6a3742169c019059e00a49254263846248fa123c7a726b1081612787c683cf0cfcb8541df87622eaa0bec6332b11008e1158b4e802f005c0be927104a62114011880f03be00a41d3825504a2094c4a98a6714aa033431a82390f664adc834905f10ce0dfc1c087cf11ba23340a288a71491077e12a825302fa48f41918a4e8047005c0be9271004506a636297aa804706a456f8023142906a6102825502fa00a412881a903ce098c16989bb12fa2c84119863514d2077cb5b833f2cba0c3cad786a90a1d079e0d4801702fa28cc34e9777140106a610284ef0352079c00b877f1401079e3d7825504a2098c0f38247128e08d41a396b710d6242c31c895d2b5e0d3c4b895e5061d091e123833f27b5091e01480cd04a256ac330402385a6098c48d825504a605f491e8abd12ca2694571802305a2091c55242d382fa095434e8369061d0b4627b953504cb0d1431c88c0848f) (q (ReplayFast.packedGroup 6 0x1cfc2a5849b1de20f3c07c847d1dda2a9c05a8073024111f600284451d6d11e6939881b11ce165ca6b92c11d2617ccaa78eec86531b549964313800a3adc734858f24c239bc70195431cee601473041d5800a136475b41b3992a3aea07dceb31c2a3a6c18980fb0a9e01ac1b389da81f73a6c0ea81b301f60c2c76140fb86260ca40028eb70a9e03ec61881751c82395425c92f71c9d03ee0028eb701f622844fc8e771c8239a4701830702ea11f207dc0051d6e128425c8f191cee395407c84cd006605d407d41b39d3607540028eb7036613d423c884d094212e478c8e771caa03e4266803301f7048457d87f50faa03ea426ce9b03aa06cc27a8479000a3adc45089f91cee39047348e03060e11f67538e6f032a225c91a87f30b1e1f044398eba88f3001475b888f061612ec78c84cd08f906ce27b83e50652001475b84791142213473b8e03060e39bc44b8e6103661fca426c0051d6e1e443c4854f042a08744268e030d520c1c61983911816279c1cc83c31829279e7708ee71c9a1674930484d9df23954262859d246a550c4264479861639dc97b8ef88653088c10a960e83ab19ec74d80051d6e1e443c4854d03aa0ca4099813908f2152a194ce9b03aa0c1408b83290626001475b854f00d612ec4f389f51cc239a401a9713240221d444e84f12885279e0ea854f062601ac0028eb7097627e20eac9e70cf60c4c111854f042a067c0ea4a0d9cc2390473481753009279e18989e7000a3adc447854f044608540cf806b094228340ba8e46941b391cc028ea493cf550c74b494b8ae217aa194c313000a3adc111854f042a15342af865513aa197432d8a0d033e283c035817513ca0ca424c84a101e248d44cc4329941a283c0ba80331d963a1c76b83291296522c75d494b8f12085414483c306e90c4e3c88789043a1e5c1a98369129619ec4f3870f0abe19544ea865d0cb617745068a0f02ea279450a8ecb1d0e0954a838f0512b200741898302942b153c2a6954309325b7473e4a0f8a9e15347244a0d800a3adc44783051d95252e36a87890f2e2834723830b12961c3a506c36906d61b540ba8a0d0e0e252e73b841d129528363c487970e1e1a8c5e449e78daa1e243cb867b0e1e10744f349f5800a3adc737888f1c81279e33d96d71cd2252e019894a934b00cc996494b8a9e1534761894b0cba196c4d249b7800a3adc3c4854f0f2e380c25089b693cb00cca6040fd9d76049407e948e93a7109c75d48d991b223f24e0c00508b23ada4ddc00508b63ada4cec0f713ed263e799833c92973a949008ec2916f151428746df87920f2c77541d583aa01aa2b0c00508a63ada23ecef91c4e504c57d43f987ca01aa07ed19701f700cca4d40779bfe196c0028561032a015c8f8847d07f201dc36f80fb01fa033c11d88b690e727d44f347d180420af2259c00509663ada2b3cb3d09e22d0a259c4af13750c4e1598392832b39bc2668560800b0c4c0ca89d3097e001475d88730966398c70c8ed4896700144e981250626065425b84bf1d76283437485671cbd12a638c8282862712a44f2954310e60c4a254c4a9000a391c50a81731d7602cc0ca87d10966252c1a2898f082e26744d9c9bd1cd126760028ebb0b1e4d0497a8877292e39aa4c7c0051d76386c70c8e0e929706543e884b3000a285475d84a91c8e05cc4a593411d15252e002812510ea208c2db8429081e387a3e8ca151c8e12a40bb87d0895312a4723894b032a15343548139027e2ed2254c00512963aec72f859126c6512c40f80f123b63b64254494b800a3aec72f8591032a14b44e0894b022e4eb426392f5131d252e72380051d76397c50a89c10f2e21cc3c487110b2206542a692f51df21b8c09c813f177214c461b48a59102227473f48a1914200fc01a8e0a9143393c0188e1a800b109c00244a98952047c07c899c912f39bca5c8e409123076c4fb400588220012444c13f26f522160bd9412800b00140ca83e51dd64bdc7354005942a06541f288730a5a088c2a782150f2e15340029543067222140d08ec901e21f444448e4f1d8a05dc44b831b1d0216b470d8e690952384444848898fa2153c0ca83e50a5a15344428ec901e2285497b88891c81225e2a78a0f2c32300a444c177007e53fa3e8c19507ca1f42442ceb3085622244508005112e195472c8a1508ba22147138f2102f600d48e791c1293d22264508005112e195472c8a15111210ac2a9803b10fe1f6cbf78e270dca4802450c19507ca3a92444ce3f110b1b942cc8abe800b06541f280050fa3282c7384005832a14b41f284c3098221cc11187971296065429683e50986130450a80050fa20c242d688851cde39a47308e0f1d9e00d4aa54885910a4bdc7784885910a3b1470d8ecf02f6015c01994a91149221602094db10ea21fc44e87db1d9e5fbc70b47d1832a0f947438e571d020c24a6d8e7d10ea22747674005832a14b41f284c109860fc41848005233a1f444fa89b31de20c6c2db882b10fa536c73747d1832a14b41f284c309820c247798ecd06361f441ed8875104616da3e8c19507ca3bcc2ce8e70800b065429684c109861f0443a80051de6536c73840058f8221d444288a106120fc43e889b31d8a3b2c1ed83dd0abe001423e47d191121f4418d85b6942b21cc74d4a11899a27d4a469442941f) (ReplayFast.packedGroup 6 0x33e2002c00500cd19ce00289808b8300142e04573800a260a2b5c0051285158600285728a9f0014c0f454d800a4b2a28ac005279113e6002958c89b300149c344cd800a5da225dc00511a112ce0029642895b001433944a1800a5d92248c005227911f6002976c88f300148c14469800a455a233c005266110b600293d2883300143ac4329800a4cca189c0052421093e002892c844f001437b4223800a19fa0eac0050ee50656002879e824b001411340fd845e0e5cbc3924281f708fc78681a0816b2f242798cfa81671b043894077800a09443ae87610c3e48442c4405b8b1a2364343400fa4161ab2002c00500ee03ec2158ebb01fa39c2002c0770856001475b845b016a02cc26680051d6e016c723800f111e38e202dc05b016a02cc26681951d764d0443d88e3024a088c73b86e103a9088e02d934110fe20849398ec300b602d49a0887b11c602cc26680051d6e520c22c89e2832b3aec0028eb71c0603f47374125800a3adc71c8e032a8638fca418e30816b02d403b84131d7639ac07ece1900b502ce07e80b308fa3aaa090c06105164b2207ec4ef000a1e242a7879701fa37543518713067e0d944918dbe81fb153c03b80fd011a33d2059c0051d6e153c2a6846908ce0484059806b12ea151410a87a7043a04948fb88bd119221641278c31185a1c7c0ca82230a9e1e5c19c82f105f249fc605424f8462088c2a787970a9a13dc6fa81af2f9e369419c82f105f249fc6dc421d993e13dc5d942159bf213dc6194125867e153c2a687a723ee22f44648871270204946188c2d182a1c7c1a681959b4e2ffa092c2310a9e153427b8df51b9606bc1a697cf1b4902ce0b5805b07e213bc1ec807708563aec059858f07b621d443f887b0f821ff4459919d07fa13e42b58e7b000214543708e051ca90486277824f024a13bc03b87890a9e1e5c0ca8c23046e04842a780051d6e1e4410a821d0a9a19ec34e854b1bce5d6c9ff87a70e3e370445f88ed0eae0e646a48db3018a5e6492e419580ee1e243cb8194849f13bc03b87890a9e1e5c2a68de1032b1a8c0904125800a3adc11182150f2e153498c978906d6152c09981a080b7158402d8ef301f710a403b405b80b613bc03b87890f2e03ec090c42b0e1d03ee03b842b01f503f62a7897881f7016c77c89990a9e3aec2c686e10d0e23f43e28a0901fa03ec4bb8c2081f7016c77c8ebb0dc2153c5d1807700e2001407d40fd80b63be42c686e101662664343890123b623ec3e080fd09de01dc0028eb7044608542a6816b0272131472781a108ea000419f83630826264c36f8eeb088a093c4918815118e3bb42198dcc81fb016c2778ef9133201dc03880050f12153c3cb80b51d761c3c2c686e10d0e376c47e87c5228a282407dc0cf0bb5016e0028eb70ac2016c22d8e3280b701dc2158ebb000a3adc70185611de2016c25e8e4f01f239a42c893c51dc1016e02d800f016b10ac03b405b8ac2016c77980051d6e380c77880770a9e045c07e84191dd6133405a870713423b540bb8c22816b15840028eb7022e02b410a821d0a9a02d407d8ef681fb158477980770a9e03f4035808d13b503f62b08ebb01661b544d940b58ac2016c77980051d6e380c77880f92aea4fdc734405b8ac203f405a800f006e016a07ec095012627a202dc0051d6e380c2b08ef101f201dc20b8eeb016a049402d8ebb04960f3c3df8817064639a205ac42d00ef38540ca80fd016a01dc0028eb725ee0c4c25884ad1c9e3be40b98120862701dc97b80fd0066001475b854d0ac23be42cd825b103e1f8c22d8459088a38cc77b8eed08f202546f580b6832b01dc0028eb7032a4bdc2298ef2832b1e5c05a833f0f1203f43898223042a069403b854f02f601ac97b89c5024301dc3cd941881fb01dc09085611416001475b845b016a03f42b08117084e27240078e3281fb001475b845300ee4bdc0908077016a0cfc7798e4f096605cc07e412180ee02d401992f70ac25b9ca3d97ef0dcd01de05a833f000a3adc3c882230a9e085410e87971c1e04840d28e7102f601dc7208195097a01ac7338a5706120e440d9cc1318560e64604419580ee39040908e0f1ce202d419f8223042a06940028eb70f12153c3cb87131cee01ac4ea86e509765b5c73440778242383c73880051d6e045c03b81951c06550c5068e76832b383c05a81211ce205ec03b8e690062045c737889701f2498444287f30abe065476e40779c1e00c40908e71016a05ec19f8223042a06940028eb70a9e26dc73784910fe61fd43e0889d0faa22c4a3d8077032a39dc25c8c228243383c05a81b3024205cc20d86d51cd20c4c75d87051cee07564ea96c2824306cc36a8e0f1c82048475d8705084239dc73489d52dad06ce4e98e0f016a0cfc0028eb70446153c10a8121033a39042878173095a0c4a090ce0f016a02cc2e680051d6e045c0078e2908c239a471089c90dc639da05ac0b51cbd03ee3b38c38816b03ec70a80b5084e06ca05ace15006603ec74d80051d6e02d40908ebb1c8e02cc0cb83292ad10486386842103aa393a05ac9bb01f63a6c70a89c1000a3adc72880051d6e387401980051d6e153c939881f23b61f8c05a81cd0a8a02dc006811d02d6143c36a870d1d7602cc99640b5800a3adc2299273103e1f8c8ed85970066001475b854d08f2))) (q (ReplayFast.packedGroup 6 0x2c1a4dbc01306ea0eb44db8c9d05f20c540228c21011e1e549d74c2db01a3572569c40d15a5308691c8c20886f401483f8437215d30ae82692f7225d174e2c785d2984b23fc8af94788ba7174c1f04c23a5ee42ac85a8f8d0b5e5aa2610c013008a023c45383052a7901de3128076933f13cc4cf493f8a6224fa03cc22f00f1006600b8018926f005c49b490f802e243a25dc23f09750fce3d783f28c7b1a0431e4c178f5e305a498d427126124be00b892e908b1b4442247cd802e1f3238dc0170e3520b611891b88e6f1cdc41642b181b60ac2426c15b10990e160ac8384983f022c042801700550c4e13083128ad352cc03f447b8ad211ea04bc24d012d1fc61d287f0982f13d47444c15b02a45ca3a9c7ab0ea5302e1d294cc981308fcba447c7abe61f1a4c0cc05200a3e344c0825a980b4bdc4fb80f71ffd07d6ac396b483df07d40f7867297ff0bf41864bbba1664bdc8074bb9a30e09e49c140138026483a57fcaff1a752ece06f8124975b197441c4baba8d60ab49c14ba3867257cc3324abb9576094419a4b9b9a02339c1a38bc8914f57cc4534b87868e0d0c6024b4f9a025bec6734b2b855e0b1a346c68d0e252ca65e58daf0eea13a42009564964b043c0924adf95be2f22591cb2516452c9e66c8ccb06863382592d719073a0e5c6714b2398ae311c624410d824a0434b0d4aa195420c52590c66109d12c7e05282be963b130c2168ec8963710b42a64b198d8a36ea58bd0ef25ee408210ec21d03292c1e5838bda848f0e6c1234b15a0062c4e97b909a95f72bec5ed4b118e623272587c22f07752c361cd8d2a96170e5ca674b098e5e06523b7c78f0edd2c1e5f4839917b12c0e27b922895ff318c1ce8d5695fb04ac09d802a95f72fa41ce8ba695f30dd48b98be095e72bcc6a74af7826e04a40154af5995a2ef41a08ca8862738241894af389e23522578c01703fe080402288f895df070c2924aeda7de3132575c21701561992571c6fb15c52ba62d186ac89371cec24d40d981b25192573c5312b4a37b23becdc1182637243be8dc295cb30942978c2a95c7153c4be4adf99ce0d046674add9a1213cc5e94a8b85f22a2a56dc4a10d592b66266976b0b112b5e01f8f6695ab57342c48a778d9a29da24dc5290a56126c904435586aa2b6a569d17307f12b462b685790d592aae555889e959f10040154acd8cc600ac0ea81a08573182c15c4acb8c160652564c4ff28392b1e17c833c958b261c5dd49bd8b6226f2561c4a108ce0c52560c675061d2afe01f8fb0957b165cb6f4abb94a60ce255cca5325c1200e0a5880327c5187610f861d05d92ade2089172956b10442754ab3884e068a534c4a114d11246248828e891f45ec247928895632f142798ce8955f1ce439a8958955b11a48d64aab8092068a2cec5990b3a5af482d44918b7e1242554c7950f0e1c4a553c12f09852a962de976a9547153c3164aa1a8d6131a54fc6250c3e294a54ec7850e192a6e1b0829695330c4c2484a9794a606524f3c01b13cd2a4e04f93aa951f140cbce4a8d8d8e0d4c268447d8f6e11f2544ca89165d2a2e1a892e095130d045ac4a87aba60a0a542d34f27e929fe1228375065a049253dc3671475180630087350b11279e00889e6843b4cdc3668588842b13cc10e82152d1a36e2506ca0d1ba529e65a88b932b4a2e8253bc3ff0b9529d65c98b9f06862e1a539c0c1009929be5cd852f174129ae11b8b388cf319e4216848302d129a625684c694cf1ce42c44a638a0e1c5252fc54308c9297611f81fa94b3371461383411b3d29566f985351931294e36786cb0b11159ea8c8566949f1ccc525c1c30a51292616780290c8218fc34785128da71b4c0ca4a478c0a1622521c4292bf528ee108821f110a067251bc0170de227d2519c63f0eb6516415e4a2f8146037a515c23f03f1289e6b5834117ed289636087109447061c0c8812494430ef41df82112651286e208806e9417282c87d4a1593ea1e342684a0f813a031a506cd9d068a306a2e3c219042223740fc432f8b8e0cba505c17b02e63fca504c2611c12119c199854f0b1127e629a8c9693eb1a744f4c7b70ed5279e00e890693c7086410881fc93b71e343c1871093ab33bc2788ce893a707d40f78124939308fc8b149c58d2e0c5a4e0c199031212ca4ddc199031204924dbd3bd0ae7028c2b949b3869e51fa4d0c8f902492666083802a93271d2c3a890a89307198c8c745fd8bfa50824c0c975103d25e60e1852692ef02ac01545238e66148a4bac03723b61f8ca2242079b36305c10349438b364d8a496c66109cd24461e583cf217507a62f981e891fb1d3c0ee8c5691b35204bd687dc91a300f4a5a48a58e6614a21e6c5f3079a164c32d919323211fce07c81d9006e22943f98122918f1ddca9248b3885a00aa0e2c1c5038200aa458c21125d122861d6815b0249225ea9a91a52e95223ea8f9634910b04a409b82d290e724443ba484d86a2521a32fc2f90cbd20b6240962a85630ac40e2930705d51fd6034806502491f562ce92568f3f07ac092479b80da51fc1ae91868f2f1a5c49b4791814a04923c4c72107365e9a3b9c24124b91d661b981a28e1b0d3c41646f785c6592a373c413085213aa36fc6df0dce05ec0ba8fb28dcf3cec0bb8f2e8dbf5b247a0467f8b2e0962033ccf70a5e) (q (ReplayFast.packedGroup 6 0x2f2cb5a4c9d8f321e2c38b4c958e6211a2388c7990f161c42641cfb525ee3f622a7c5a30a9e1d74316499d83b22672628d06120fe2844857485f8f66217a623c99f1a1130de2c79447007654b2584c7b9161130c6af684a098474d9480842818eb60a0256cc3ad0d8e153a329c65315b128963138a2491d701044754c218f6e1db254bc3ad152d25de47c897697ff568c0354b119f5e075c7f84b0787122bfea58830295bf5a3466c4ac785522b1a2b0c60b0ac1072e8d481ca805b10a420f802c910f2f3c5ff8cec805b10ac4438adf005a1eec38a87170d461b1457cc0b52d6900b6b5a802d110e4bc4b6886e9059a32e256fc4130856221c01692f12d6a2be474896b525e202d48b98ade95f3104c486917317952b5e97b897580762b5a475c039007a3db2443c02d059a107c21584130852221cb5a8b1511d60d9437d86910d460c1c185970900fe568c10b820f2f2e07e4b7548eb805a252c58a96b50d32221c1b286d50e1e27d44758045011e017c03f9709027e2bfc2798afa91d730dc4ba89f3103e23ac2b2825b22ca4052387c78d0f061c3a4c0c3e52e11221e20f802d059a221a4bac87d07b63e347e581d712e9221e6108429110d252e80992f7216d221eb5a841315f1148e2bc894a890f086417541cb8396121c291461797860e645e944dd886e5394673443799ba339c1cc8d02849f339c681839d189900b62148455005a185c3488017049e2c1c4c0802d086e40dc30b86a30d22005c12796b5110e24d426e94312f7a02d2443c24f086e00b481b8691075e126426e8279110d260601686170d461a4400b824f2d6a24d41ff80b48c2f00b421b8616920f094c089946b055600aa21bc455085610dc183830b1301126600b8934886f10ac214802d0a26104c22a837b0026093c36a96d1058618145888045060a023c483805f057e01fc1bb9797086e1264571c65513e510de4f98ae3086d2c46127802d0daa0d4c214841308560b0c22a851306f6005c18a89f30caa0c0c152943109ba24d24c0cc3713012c1e2ee893493e727cc7b990152dda40124f9d2f71f1a27cc85c4ae3a5ee4a02569cc8319360e64644424f8856115401686d50852104c1278e910e2a1a74b9796d12d6a2b4c90991732e11093e01684130852115458387b7049e2b8a583c02d06a6104c22a972f24262b8e36a96d115a7308c7b98ff729864012521c70315c50cbe2b8862c849f0d4c030832f049e484cb66856d2e551fce89692f72095129e3f98c40842b079cb5890950dc24262016c215005a47e4bba84a724320c5cbfd830c894f085401683bd041e08341df87830f0a0dec215842908aa1b9c2538459088e2b4a253c4a7042a00b41de820d077e1e1c3c2837b0026005c0229239011e24c403194ad0b9626b449a44a7894e10a422a89e79b5e5ad23f9ccbb048e32aa253c215005a5dd41f297db08521d0cb6896b50dd232e2225c4591485011e3c38931295900b62158047005a2c44009837b002e1164214844708265ad422580450616023c02f805d094e45ec5e544a78c5224d461c976b295a01ac3bb84990981112e61b972309ae0fe41838b0687f357ec6264047962208540098c310c0a0dec00b840d008e108c22f83e5011e017c1fc830524324954b02878713cd0fe61f2844b18a224d4623917b062a0fe425387f298a315e4bb583f924121fca623c44b0c5224d49c1917b07f21fce7c890c31f9a433c3f990c898731d6c1764c3798663e3401b8fca98674bdc619402d962208541a6837b247201842d694312426023c9848579005a011c1818981ada211644c04b11842a004c618834d06f6005c9de8c9d186e30e431287b916225804c0c83010eb530e60098c9d0ee601c444185a308b210a4afd84d7135631fc9e78c98986f011418289070f0e1e3ca124c3380763dca618c215058630861a680712de92c463dc8013049e2c443dc837b075248e4a189717049e4c2426c875d06292ffe1a38d0c886f3e348028039086d2c1eb688981960e4bdc2c88f8d1f9642cc0ec8980960f3dcc7d89005201e076460249e793ce52b2581d5af0a1d0856214821495a714a47644ac784f21622405d6f70e85085622a96b5042a202c4868742910f0dec91c943124260c3418b856d0aee15e41818077110e18b2405c80b075a004c00b92392dc22ffc18685a300ee0be419987bd0a9e16243168279295926de97b9000901756045e54215885608521bdc015242d08561ba837b002e08544db85a3060e0b0c302880a936f005c1bd862306ea18a45298215002630844db96e105f20bf4a5685890c82104c2e5421586f60dd45638307058618ac00b85a30c0a294ca9e829b06162b4c0478015160601ac5c68b1508b2111c26b8ec90eee2b1427b8214960745cc8bf95cb28dd2b1e1bd86230c52005c1ba8a5318422b4cb708315182a0bf4563806a936f005c405ca532a7a023c02396b486f70dec40586a91961202e19f94c9171a328a1bdc80b136e40347c890d5214241c401c837b2d6a207c22f87e32796433a563c31505f6598a405c37510160eb4563861f153e18946108b030ec21d743548695032a01acb88917296070dd4b708c1517c12b1e1ba83ad0f7a2b1c2d1862d0a9e1b445f04ac786ea2b4c009880b15f22f84ac3806322fe1b440b383b701de2c54b708ac71606) (ReplayFast.packedGroup 6 0x10ba734d05f1e96504c84d4e6780da0cf270ac1dd0e9e3852731c17524c1398681792f72209397eae5924e91a718d44694c8ba64e322c66e96ac9bfb2f4c2978bcc980b1eb43d387b11bf9099e3c3826683cb1e140f240ffa05603fc97b8c049cb350041ba4e57ac620cf40b191ec9cab38e42744b9399ce33cc5af953319fd2e3e5c98b51072e2e3a729d2f71d1a3f62055c0ab0cc1394637096d8973f11a493441b383660c7c11b8dd32d3a557c27b897b07762e7c4b08df29c9f005c31386f10ed9323e64b8c8916a220146474c939932326c649874f2cf53936b278a792db65ab41ca86351af1275e6e48df11bba20145d0498f94a6263a4dac9b50a6a275a725c78515ad39268bf806a9c8f40b497b91029c8306fc2924b0396060dd271fc0112ef5374ea0693272c512b9e573952295af1e343ca821c90bf322464b8b5110be323a07fd0471ff6411407f9018801b0034bda4a9786d600b21eeca9725ee2b5c1ee887f0fca374c7dd8f671c863f0271ed05125ee44ca71cc78d0f2a1e6410e4e1f86a200b2447c88f28d5379e8158d5b0fe526d64da8de6892f58d4c0d84969ba7075c0ed8f80897709dc25d47d185f22a2c3c6838e8977056c25d920c89b3387c4a6438b8c160e2c3e884d88a571ccc2954dbd8a1a0ff224dc1c92f2e0bfc24d448ba4de122c2c446eb8f5a516c3d686ea86530ca46e98dbc9c6338c47124e35a8d61cecb1a4e338de21daa718c1331c3d38a652992ce9c4f348c6a783431a713896099894c8c3354ac30c4e1f817e02e43c8c6632419028e05187909b7b0ca46de4e1d802a52da70dc0c10176198a0c3c1871c2f12cc9bd4d95868a36526e1cc891b8614cc6e44e159f064bdc7d64da19b420d046e34d99868a0d1c6cc4e118b622692244c48903f9383e5d3834118b538369938cac95132a245ae4e0ba152429c3a590a295832b046434e058f4e2832646cb5916ce2d9459787a3127b08dc16843fb927a0fea63ecb5d168e0e745b34bafa8c62b2c77441df83be31f45d783451919380e9938b6e95d7087c5754e0196de2de41a38b308c030ffc300821c9bff544c5ef4df9ad4e32b26fac23b04622cb24fec53513f92b1680d92f721cd295e52b8ac482c30c0ca3581609bcb0ab41c94dd3855a1622643c30f29460c5a157c0a1055e183a60dc0c30099304606f81d495cb261c52bc4f71139261e4c38ac518360e5c608489d990e2b921e8d1eb1b660f4241cc13903450ff61fe81a3027232c228dc21304420692253ccb9195a32a41a1874288ff084494543fd94ae37946fa8dd319722ef41fe94fd196e2d546fa9751117a225423f917319661ad445f880710b2197c65582370f62280c52b91f92eea31042538cbb0a6a5b2cbf18789260a50b433e86310c6a20e223fc3f11df632ba1feccb71bea2d54ba888bd112a23044858bbd1eb201cc52b90f90ba2173c76d82370f62408412c88170f8222746fc840721ee0ff4a84814d27ae388c4cf80cf254e1f3c32d851b08fd37e658b8df594ae5bfc6f2c7150d4632c231dc63b1059378620e96b49ba75bdc8484af5adca3ce252bc41d14ae5ad21e8d09107a23f3252bd4952dfe1b1452b841100fe45cc454820f27da32ec6588cad15ea120465a8dd18a5e248a6e6c2530dfd372eb9c8c4a9b7f08dcb9c4dbda64616226ddc545027e13226dcc4c5099214dca924db7a8d60c323fbc4e50fee139a19bca53066d36ce0bd81771e611bfe37f86911b66089c234860912f936ce129860b12b136ae30f85889b4f16842f54da592b23676304860b044d1a2e08583028d0b0754af0455f8d16157c342411f9c22047a6cdd75923623bea4f5c14113d535ae2d88e209a97083c9174165af7a09f4036827f02ca5daa6a4c6352d592be654b9103190607647cf4ae595f236c41cd8dd28e1f1a7438789f483df2b9427981ee9a574c9c69e432f8afe0cba5ccd13525ee414a569cb9915a637241cd8dac97332b4c1ce83971b6d13d65cc8b3b09ea2e7a67dcdc11b8e13d46094cf7924634e24dec6e11379337631a863318e530168729129224a03fc83b4b299aa234e41ce8c60952f2a5c7d481db1ed92be66438c8c952f07740eb8fea933b3ddc80b8fb52052267481643f98ec21d7454b41efaa6e379a0e1c72f2cd1023e03596b480bf070c295402d885610a420f81ef07f200b4021808f00c6017c03f96b51d2202d21fcc02d083e116c22e83f9005a116c20f81ef005a010c047806300be01fc57c8b258d46132258ed32719cd224635183b683df107c0f74493a5ee3f2a085c10b164907be0168043011e33740f7805f0026005c214845b08ba0fe41df878516525ad21fcc30506162c5434c894b07f242e4802874d13b90fe697b8fff201e405432e899306a90dee88391090e96440a0f7ccdd005a010c047805f06f607bc1de83bf041a1e143c1842908b6112437385291d92124c03590c91f9a42c485090cf01f222420f7ccdd005a10a40f7845b08ba112458a894b180a4bdc58e8fb1201e0c1c0ed83f8980b40147e590ad11a242ca58ed2f71f62403c0ed8c0483df10a41d4802d0086023c02e805f24aa09040f78785024a5ad437381bf163a01aa674c3ad2975337666e8ce9121a5c348454ce999ba00b4021808f00c256042148c9e99bb10a40168043011e018c1ba9173193f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f4620982228d071a0c12c471b81161c6c94482a7183d29a6aaf8a692d39124e2498fb09727128ca374b519fb205d47ad4ae3a0763d324f7c7870785088e22e8222880b10144f78bf6880b13dc6c74223880a088caf58ae30c566024213836124d22e3422c96b50b7a16ec1b08bcb27a22eec46384f717692b8e202842704460d941118ae33012279a571c361044512b697b90548447101421382230daa10143838623002e2b8c4ac4223844618ac202926908b2111c2568ad1171a2c7e58a865399162eea256c4050446116425685cd067e35545c945c785da221496844ad844610142b7859f23ea0dd460a8c9e844710142f485c7095a0b0c302862b080a005c2cf85e1126a199c2f087bd29da088a2e3c367080a0b0c15384ad0c0a005c2cf85e1126a199c00b869706160134247808e895b10143158289095a0d9c2e382c30c0a2e343de80170b3e11643cb914304261044329808e8b8f0b0c00b85c7054e1164b919143278204ac50d802a895b1164202862b0586181400b85e1126a2c7c32187bd162a2eec73e94ed1cf61d3c25681dd0982326a58fc62b05860d9c15296b515872b9458a4aad8eba2ab2550cc07099129a611e96ee823f047c03d440588ba10141b180468e371c6c944877385a60b9a3a4c2e30ffd138e0b3966709f6120a263c4fb26d90f76136802a83972e947118c4e808f10141a683612bd618ac00b804719aa2f440a58c0503961164b9184d718a9072e19f81170616503422c8748808f072c202834d06c20cfc550804d07ba4954120877324624f5402343ddabd6005c22c83dd09de36bc5e5842f09c6130a1eec4c70cf618ac3d6845914d22b0c2238aed162a13ec1ee8c4f174a08dcb494ac39bce311449e8ba494d311645dd44c78c561eb422c95eb002e1d245348bbb088e131a534ca690fe52a860e582c3080a0d341b095eb0c460cfc1858aa124aa0904095813b0f0e24c422c87969543045c31587ad002e11643a48bbb15da29a427d8aa11586385458a4ac3988e2f4a550cc4f281e2e92534ce3d20561d3c5e9893d19ad1d262778daf179610bc26084e389c6120a0e5c40506c257ac314862b08b2111c0e597230e922eec463cd110a6a31523a4c361069a233c21782612bd60cfc3d68bbb098e231c27d8b1507ba312c6278c5718a6311431987492729231e4678ad10d5a143ca37956f0cce13b2263c31515da2a8426384fb118d072e2028361069a1164315833f06160c140e58b8d0a2e2eec681852f19f9072e08b88cf08b210bc277862b039609f4008801b1c7e5b54a5684fb281229a458a8e7d177627cc47e865d1f0d29a63d68bbb176a08dc53441cb888e116416195eb0c5218ac00b9309054e072c49a827b13d6290e5768bba8397045c467842f09de005c2bc86550506004400e8e3f2daa57340e585251776290c3d689f29487290c4f98a6994d21adc35a8cd094d32ed4ad48c47162a1d3c8ba49af9fee4bdc8304551935e1542521c23b191927be27884f717e51bbe3d686ee93534bdc85a479783fe47f458f463d83b6324c6e146019f7e4bdc7f445138c7a47fa26ec035007e3cba266ce5f28fd10163158e81058213342028b15088e2b0a266c4cd1d020a6c19f8601080b101474085c305251336740840505c60a4c152862b04a60cfc266851309de141c26e45138c821e745218512899b10143208e8104a624d422c862905c60a4c17282a50f1e1e5431586050582133453489a905fa1e5c4f7831494d31814129879714d235541ba44cd85260cfc5a884cc9c9b0c2cb9189b2899b0a4c53484cd06e929a617e8e56880b111c20245c99d0e0802202c4050b9218ac74082c1053611645dd8a69171a2c54645ce7b03ba2762534c33f0c0117262e4840f080a18ac740860504a60ebc153862908b2322c4d48507275e294c3de89eb14d224d456385ca99171724202862b067e3a041528b5189de13722e4c4050c563a0416085c9162a2b0e73d8459177607745c689d99646315c3bb89fc8b931014b5a84590b9118066618ce719fe4edc5af45c98c5210bc3158e810c0a0b0412994ed0b921b541b580b507fe24d44be8ae28b931ef46d789d90c021336b9d89b2898b2c8c58a44059d020a4c31582c10c220cfc1b38369069e1ef420284ef098a13345c68459162a2eec73d964f03ba322a266c2611c12094c13682a704de27ac49a845914d1131620784ef0f7a0a4c1308e090c0a0b0412986110a1e13143148459043a2b5c2668b150b922d4471a921f022e5e5c0d945c989da450c72644cd84c238242bc9593099913163de829304c238241608253054a09bc22c8935099a450c4d94405869e0da4740829304c2382431586050582094c21787190b9201b415282a705c210143cb89eb009a0c5448384c4880b1ef43148405126a1b24561848f027626ca743c12b02761ffa3bdc0b9017e1dea4d9cad3162901b64d9806c8ef708fc3bd895c9d0311741614e2b9c56523a73fd2f7215539f680a8bb3a5ee42e2196c7f5065a2eca5a8c62b08b2080426b96db16a20e546444e7b9ee64bdc7c64d6ba14a3d2c84d8d6b20bd209e4139460890748bc24189349cef086410881f89ce71c641424e718c5630ca537c9d72e0629bc29a9741192d30ce6818b5f19ce5dbc6264c2398664bdc6114e6f85a60baa735c29328fe) (ReplayFast.packedGroup 6 0x211448683e50e85211631582f90989105622e84148feb099cafc45ff972207740ed8f6a88cf005c31586230c5217f43de8466882b106c22c841503da13bc44e833f03120d3c3fa8315022e17fa401cbbb03ba3e323fac33f09de0c1420bc4d7264e322220ac45907ca07b42778415113a0cfc6158b52882b109c21483e5008e22720f6c45d03da31fc20a91f9069a0cfc12084ef002e1164214840f278208048a0914303fe045c0378261169910564a081ed88ba105c0f6802d18fe143c26581cd08b2106c2078427088e08048df830508be4bdc7c690ad012a200a0f6c45d082e0d3c19f81ed18fe13bc00b84590852109c9e082010526045c13087f504da07fc114841488bf400c8029015201e3ffc3a7865d06a9105622f841490074a4497b8259102e207c3e087e3016e3cac7d194531f551fd613086111c061fd44eb87ad107634aa3fad3271a2d17fe701845f93ae1eb456d441788aa22740f6880a882b2cc45b5880316f10066b97832f003107b62fe91f918fe143c0f686230c52005c31587bd1c721164b91812b018a450c8a093c10bfa13bc187802d05861054153802b080201bc276827b2705105606286230c2217fc114888708aa1d0a0f6cc7f002e17f431186290a1e2114062862b061e47e43de81ed1c7245048a181f309da223c33b946d1c6a4e0c3e689bd2c7e08720f9c417082907b622f81ed03e604ac09d850f018a18ac3de87f51533531c14747f58c4618a442282611c121fd401582c307ba0aac5608a9888bf0314100845f062d31fe22e8b8c83ff23e40ff4c2b97762c540ee8e7a98474c9c5ed899f1a75305629a85311bf52f466348d4716f235741169738972f180c4ad4b919fa643b40ec8f98882b105414c4b5398ba319c1ca8b48969b26ac6678b5f1a0208cc4014a7f814a29fa57cc6052afa4c0a573d32717b52b6e6e98bde87170e2c0ca4ad7846e37d256acf9b25ee3dd2553c35b2e69275e4eb83951a7d29e6135958094df15e436595b494af0b4c3ad82ea949f2fcc14c4a2fa75e09dc3ca88a689b308fc26c9231017e260a4fbd02725ee43d24ebd3271b9d136611f84d924624f544d7c089137126763c28e38910f221c6a48bbf198e0d1c660494f847656fa2b3cc7f19320d0c6444405880a36a441d856691d3294c42443dd854e0f7237bc30305620a12233c30f062e041cb71962f2bc2011497982c3051e0a642f0858906021bdc23348b38bc209cc14a489d8852217e21382988ee75a54272474987fe139238dcb97169a2e441cb8b528c870e5c64b463d991e14d44eb445f88be062208fc175023d18064838275270509f613e90d68bff1e5c16145fd88aa06222d5d26923ea39622b9c26d0e910a0e13687fe84fb3d44807932b217d088e84e905f213e284483e41c1821224b20c4c2230856043208acb151cfa1d3c5dd410d821a088c08a9809005904561b0810d821a17fc3ce82230c5604540c4827d005a064c0cc819b0106022422c845d0c86070426182c3002e15cc51788b284fb088c2148223011602140468189021a04542ff862b08b211743218a970f1e5ad45dd830b2e460c1c16197af162a466c1c88a5683832a5c56841b3929e30ca0c4c223021a045421485ff08ba190c8df96b51cfa16ac73d96d10dc2308c2eb900511c200e4a5f4115844606cc0c98629021a005c3ad85fd0cda0224335808d01061904315819b08b2130c70f828303121e7413e8115038239322fec223002e06cc0cc8083011a066c22c80890326132422e894f1ce109f600b802b0ae61dca0d9c629021a088c00b875b0c822f44315802d050e1c6c22c81b30cd61a440168287188e005c04580850c5210a422e8447149e2a9c035830b2e461fcc6f39522836706cc54b822283671164111802d050e18a45e8810d002e1d6c38d862b044600b41438c470116021431480170eb619043178611067e10a42238aa1149e01ac0d986012e461fcc53c863d14dd06ce0958c8a821b088c214810c82d31ef42878ad709d904462c788e8821b05a45e8845d08b218a411180170c565c8c54b81b3060e0b0c086816b0332020c046808930120d443de885f0d2e130c49a827d0b961e343cc8573005603c40888391164626742fe8c8284fb50cc13e82e1085a1ffa42fcadb075626ca086c1b317a2117411182c3060e2a5c22c81692e46188c31480170c5600b4143808501160d3c1b0824510be1a5c2618ad5126a172c3cc889d145e466c086489d9262134c078889d15ca267473085911ca6386457c489da05630ac6f38601190a22742e88e8d13ee40d242fc7bd29da2b6a0d9c22308b205a4b91845d00e20cfc22581b330121df626b885e836705a4111845d005a0a1c1a7808b010a0c541618907135d05a65e8844708ba11643118629044618ac0c9802d010a0a1c0228117067e0da41a78361060a05a45c6812b0b92307ca7a81b3162905a61618017067e09143be8c15025e27ac56a8a2f02d20294a7681248efb045c6fb962f028624b4082806b0a4a1fcc573877c85d30ba417682c11ced2a5e1b48a96937b18145f994eb060526beb5a96d1135e26f497b8fb12016405401f8e0699171e3c3ca83052d35311e0458c1f054e1dca60ad70513d5301eb178df716412fde80290ad1f96349c83f49bda16a42e480289bd1f952fce15582ff183d)) (q (ReplayFast.packedGroup 6 0x3bd400b862302ca00b40b4833704ee461c28791ec82d317f408685a304ea057c3568ad11dea0c341338669122651bc1d780170c4624345628b23018a05a44f34267a3f2506c1de8a211c7e083c543415f802e043413a862302ca11540af416582ca093e348895882cb2b44934415f8c4609d42fe810d002e1014af5897d162a120c18481652f764924107815f04ce0b0c22c8797148505963a1861102ca04cc12744838bfa101400b810d0c4625f413a8611090617f40698b152bd62c8c06284590401120eaf58743002e059428684d91865059651984ef016a40dc0b2440584ea17f408685a30d5a3bd4537830d080a2d3c3a14405a3f2506c1de962f041a26b422e94ac822b2bb408a42ab8f7a1d9213ac4ad021a1a5c35185fd0b46184400b84832bfa5ecc130845908aa188c49a845d088e1fdc137827504e60b0c266808b137a0c3425589eb0e922bbc155873d06261e8420296b4890712b408686970d46005c1f2893508ba111c22c8483095604e43a48c9e890746a400b83e5095a17f418684c3163e0efc1de8783041a083c29484832a4912b62fe84270852117414c810d095e46a428484b709de17f430884ad2c9e0f4a256d1a90c220ef411483d389ae12b2086c62b02190ede11c940501c90ca611f8133076d05960b28a76822b2c8c851410d821a005c1e986230c5204541f2850903121c9c09c8db9248a275a08ac455022906962e596b4822b0454086818907a6506c5ca8c32822b04341e985fd011a0a6420e8017021a0f4c04697e50bfa045474082c123be068c14782990bc218a43088459034a170c3de83290a55045608683d30bfa023442f410d822a141c086859f0bba188c1f2818908b213049c1830e821b0454283871507ca043208ac5fd0c56045438a841d0daa291c32a845d13e5291e2ee8498822b1164523841b022a340a523c89d13ed28ceab68a890476352465e8bbf0682330231ec211043e22140d0452b95a618f4723444faffe0c5a0b4c40f08b205a45629143164507fe227852b0a95069611f8131228607fc04181a4944f02ac2734a258fb2002c03d4a098fe640ac0ee8fa725ee3dfa266c295099a10ba4fbc5e90e292776b178c11028525de1009141025625da3b2c5a318621ab2310c6210eca2892422c2531089200e3a68802876b141c1da49d7933a579a4ccc7350721251e0528b069123141c448491d802e30e23a4c6cd0e91246e39c8de491fb0ea4584488f869e387a443c255133119e61298a46879f087c33c417f879e05fa1aac67b06a918e61a28638891f15c4247484594665902405c2551411200e2c989dc876b14f41da46818d02251a2b4c5010ad11fd62d1891c8da7005c48d4553865e5cac3de86d2876f07e49ea894d037626ba176c45d08aa0b44023802d07a60ff417683b709c70d340be42ed808e0b4401683d307fa0cfc3088467008e0b441e9802d08b20ff4afd83050aa605045508375075a0edc19f801709c61fd4223880303ca202c57c93af05a60bb453f89ea90172bac7378be11cce13aa401d72b11060e3c56144e38c4a328a1dbc3d305a2011c30883b724e2116428b8bbb2d6a5bf46fe43b7805a0ff419f83b708cf119cb5a43d388ba115402382d108b218ac0c4880307a60ef410784e31b5e2bb43f944e3802e13042418c9e87a7011c16889e7008e0b4422c8189100618ac00b83d3121a138c64f48039b76279a0becc4102fa32e22a9d0b11f22428486a90cf2106154c2cc874f0cba556a3fbc59f13c11806ac38b1685a31164023845508ba0b443fb83610c011b9e3738ab505311fde168845d08aa116402386112d6a180419f8467008e116422a845d05a25ad45c6876d985631a427b8ba68c035ad4ac38b8d2d6a30ac63485cb9cfa1b943a14467aabe5a745348633183a225c6ed443b982a32942978ca085a3117422a844708b2011c311862903120b0c18b830f08760b448fc83bf077a5b8c3c1820d011614a414c8c8108221fdc04742d1808e116422a86230c52062422e82c3062e0c3c21d862b002e0b44233443b89824e0c2f0829104e6050430042d18f7a0c3c22e845522860edcb5a806b245e4e0c72a4267818a57820f6ca271af9072e1df9057077905f66548bbd04620b42023c803039607b42778611002e116420d840f084e111c023817d069a105431287b904ce07943b686f10b9609845e88ca92b3a2ef220ac34d195232346208cb9177a08b4168c7ad05a105f627783bf077a5dd43c1820d0a5205f465d8cb90a6a1052023c45d088e109c20d8459100600b40e581ed09de18443158047077e0ef43c1820d0a5230ac0becba518a6315c6258c5513fa05f486d86e30875200e0e585ab86c22272256cdcb18a5117e65b8bbd1b7e32ba20ac43b17321b8c256913687a727dc562843b11fa2b520e5c40f039502ae10b821f0155072e22e841503da13bc1e981cb0a1e2114405833f06ea0c140b393dd0b565b541f4845908be4bdc58a880316a5202eb7183e9101521160e581ed062e0cfc20bc4ef08b2105a0e5c3d303da184427d83e50396045c422833f09de2f443d68c22908b105440541cb882a07b427d845927fa135c23a81cb18a90f4e0f6862b0c4618a42fe8317108a143cb178887082a24340f684ef07a5221ead8958127ba2ee4a5648458bfa0c3c20a81ed07ca) (q (ReplayFast.packedGroup 6 0x10c495345fd851a064a2e5c033282d14561298663057a0aec16985148b93162464a8ee88b87152410040df883a026202ec05d01bd17063d6893c8b3b115404c455f98922b7c67845558e96157c425916c8aa732a465c893d177913663d684d88a9f12c425a84648a57182c15d44ed89da356c58844ed9fc23e840ec911689b31ec46ae43dd8be60f72269d3271a7d133eb688af52a2a4bdc8cc90aa899b57a469e44c58e9e264c87044ada1b21d3486d44a9aa9a0e32248cb0d1a8112162d88268890717d483644678f0e1e3c3b5445f8ece1882225c0952ee50e1e1c3825c882f124414c44159b92368c1a18df2834f16740d34405802e1bc461041f383e63d4a1f1c78b0f250f762c983e287a73f24801909b0faa41f21e4c4ff02ba06821e1c68f09810d4e2cc955a867b1e343c1854e866f2af4809858b20210cb62fa84ce865304940858946862719143a041b3847a06ca174d2f720250b9635b8b8885a314d465d42c1a17241ac83f8973216d0abe15682c48557005c332832d067909ee3d3855884ef32d42978cba84eb146469041f39e8a3d2c7aa89731e8d06661578b2a813307cc13a804701320a34133808d01520cfc00b836106d20c1c18581990c22119a0ccc5a30d521a5cb97862d11065df42f68199162a4bdc1ed8fff1ff2402443a837922ce478213ac4290131099e2aa90050b2242d2125c021090a2c820b2cbe12d69026604c81f3008e1a543ae87610b46005c30f87f70b120c4c149409981520cbc023836906ce117422c81f30b462ba4afc8b8d013213ec3b696b4813302a4b97804706d20d3c1b38361013201ac2878eb10aa6167c217924f05250266054845d2e5e011c1b48367069e0d8404c81f30b460c1c441862d0aa62e348b58ea31d622b9497b8e648133011c1b48367013212dc1684099881e109c054804706d20d843de8447069e07cc2d18165093a220c04c8ea283e7011c1b4836705a106ce11d8a6a8333426c5fb906a8133244497b8f3920223ec4803900920163fe401a91cb00ae03e4126929a808f011c54b804703321c1c37e870b0132005c47895da8133167c36a80a912b60cbc55188830c062b641d58e091d46092c1e48ec11c263a3c754859900aa5c4c01a809910ea21ec3df88e301e20c0ca1c8e948333011c0cc869d0152011c0cc86fb0e06168ca768aa28333011c1b58047033206ccb66845903c906ce023802d01520d4c308972f08ba111c22c8199085e12a41f881b319fe33cc5af87b11b3506ce1b286d51122194c6b54199808e141c2778365067e2c720c9c193005905f65ba852f16f505a604d80de808f011c0be81f304ce1d840b481b3155a084c110955c82d307cc0be826702d2020c0c9819900e21d9c19f86a908ba2bc43be41b382fa099c0f98047085e1d843ae85a3002e0c2c34a97290365099e0f9804708b235540548cb083e705f40b48047002e00b41ba83ad05da168c3ae87610d2a2e7c21781b38b8236aa0bec0a908ba11640be94c906162e3426b8c4082fb05a422e845902fa005c0f981990326020c044844b036507ce0b48459008e05f40f98d55026630ca0f9c04702d2116422e817d2bf63024619417d8f7a02a43088375075a0bb42d18aa30da22f8422f416986c602a40b4845d08b20d34185820102f905a61b182ec82cb168ca64972f065e4be4551404788ba13bc19f816902ca07cc0238375075a1aa4183869500ee2c0a0b2c1690f72494c0238767078608a493884ef0c2205920ffc4ef067e07ce2848b1c82d305a422c833f03e614240cb8201082d07ce05484ef0c22117a0b4c45902d208040cb830b008d05a605483630829059618583d282bf14dc9c5411581062572055c0ab00fd02a631580a8821b0c4c14240a98bfa043400b81150152057c49a866d061a059409b8129011a0a3c13683dd005602f4161416582ca17f40868017022a02a40af89350cda0c3433486670c4625f41d787bd032a3a041d782e305ca0a3c62381d5025609120b2c5fd021a005c08a80a902be24d433486670cd6188c4be82750b4647e41de81cb041a083c16081ff0a4e05a422a816482d313a40f984ec82cb143c03587f31412548a0afc5e104de0a42054c11504ea17f4086815f0152023449c828f04c2382415540a988aa043400b80a90c4625f40af82750f7a53b43b240a988aa11742fe8115021a09d4568975d0bc2059418682c302d204ac60f80a915a210a422c91e922864b1c9178bbb03de5ad20b4c115021a09d4568975d010a022c2fe815f0bc20594186829104c2382412289dc82cb178414882730af226f4740415f822a09d42fe810d0b464c5c8fc941b077a1ab45688ef5041e574c1868e3f050a5eca08ac45502be005c08682750c4605942fe85a302d21b0434895eb0eb6045428687170c7a4c3417582c1065226ca08ac017021a168c0af81690d221d6caf582670612134c08a891d11ba131208ac15f002e04342d181690d221d6c133830909a6188c4be82752bd609ec22e84590229099e1338017021a09d40b485a302be1a443ad95eb05d230ca133c02d183617f41868017021a09d431185a302be05a4348875b12fa57ac13d87ff08ba116417f81158b9204520b4c15f021a09d42fe85a30d5a2b4477a8669061a244c1338169026613120b4c5fd04ea057c08685a315a2) (ReplayFast.packedGroup 6 0x227a299c5a3015218b20f4c09524e607a42f9825f0a664b024aece79240a51ea4adc17b0b95135e10084d6911304d4bdb41fb843208440fd480ba30e202cac044f98402011a271c8890176138c21384fb075e222404e809b1446006c283842909de091427c84b32cfa5bdc70644e3911202ec1d7809d0136288c22e84b10a0e12dcb92895b06c2138a4adc89d12b312b465d44e7a4360ff2262c3bd2c060efa002c02b000a198478484e6895b382c26284ac927b058c19a4913817600aa3fac59508d51e760fb87708e4b116c3b844bf851a00b21d7c4571d460ebc72e89f11d810f5e2118292875f0f8c1d783d702660c24252ce0907560eb41d48e951d3a0c6c6838ccc87c70c2c74c43af875e0f5c1858e09075a0ea474c802d1cba3ae47098f291c210ebe1d78eb107ae0eb41848e0907c61c1c215851b1d323a54709831b02f62f021f1c3af08560f5c18583a90a3633a21d7c3d7075a0c241d583af07520c2c382856f29263a647478e951d3a0de459343d787ae0c2c704826115310f5e39285e9097e0c2c39283d7289a53b21ebc01704421e743c5821b0f32244c1eb84e9154a5e3c4ef84a50fea0f8a489c06b1d6112fe25f94ec9223118c04c4725861656e470442bfa9220afa179c72505e64daa478c2731c5123ae0ed92628ef7005c3bd48ad86d6216a43dc58b240d217e11f801714564f544d791e2837308fc00b81fd0402478c04e81b9008626e242dc50d034608fc0d080170112198c918850d0bee08fc0d087e11e1a1514658484b847e068410b8488906b08fc00b925d246202fc3314827847e1434099836b03421f8492e4157802e055a3fbc3e900991fc6bcd87e1802e386a3efc0170832227a3eac0392db11e5ea7d8a528e1f196c34346f58d3a1bd450a45e58bca2852320c6410e1d02de939881f0fc6205c44080390be6025421c92c1016e14446f544e59c9613923c9c211043e06820abc13502ae5e6a3c3c2870059137e2cd803304b50646a8094bd2a12514c26f949e830f06440c3477d8b22015c2e54127824e38723b9c9c100251dbe04991590fc2239ca2e80b70736535a3b6c42707f91106390839b08811daea2f8379106a218c1cf4769afce0c823afd2ab23ad1c9ebfc8c1e8bcb005c3db85df0bca38ca125c77504962b3a181c02b04e20c0a381c78512cd1bd600b87268d4b02a416646658ec61d7c34e84690bd5190600b88f113e918fe315962081cb08e4072457d843206e42be46078e060f8212fc03928e6097a2dbc03900663c9a2a6d75f2e95135e26b804689cf13ac27387850f1a14a42a645a5811a0d722b5c6330c6a360a276cbb509ee10ea1e1c5a50132167c1e1835c88fb45cc0b243c38b46167c38a83c3078f023417643c38b46167c38a821519710d7614c83fc83530804276804681db02ec33240eb82722c92023cc41008e2e9cafe8c60808f011c62080eb18d206a41ae86c707864dcc07643c3988203ac63481a906ba13bc4fb86a318c106a60758c69035205ac4e683c718ba383c49193270a5a319427784f307850f1e62080eb262e31a2076c23718ce2d24acb88c311e6454c45e91bb119203ac0d48c6b0f4e273c4e58c590c6a03b4be540eb98ce3104a9a88c910e20f1c62e836101d6585c62d40eb9882319c5a49535119221c41e38c5d1186454c45e91bb09ee08dc18c88f518b215ac31a91d7122a0334be580752a06209c07543c398c2318c240873707ca1d241e144738f4e13dc11b8559118222acacd890b1c4649aca4c899f1c6e01d42c694bd01f259fa0d4cc4118c211cc27784f709e631a463185e9035111ce239971518b911ce993816b008e27341a38e0f18d211cc23e456ba2963162239c72b0e5a2484546447193ee053e01683fc808f011c62f8b49019e08ec3b6847101d5011e6348047174e571c620404788e6319c6348c610c5e27342838b49029e318c1f2856b0c8218fc524868f0b9a17a455495552a62011c3b4456b98ce31a463085071692053c631879d0f1e1e544e68c592bda16dc93a852d0ad6319439b84810ee516de3d8862f139e272c45e88c3119246ec8a988f30ca203b6076942e88e7319c27b8b492ea2230c62f915308e24d1a0a7c4f3029d11c611d80ad019e11c427b8607174d11c611d876d238600bc06787ad0c5e273c4e588ad273e22f404a91bb112a11cc1f8805708e22e9c44b8c5d016e1f7441187bf028e16dc1a287f1281916de620862f18b616dc47a891518b111c60388c61115a230c47987ad0a1218bc1f2842f08e2319a303c7ad0f1e1e1c3178795139a13c46318c6123ca4e6437a848107e211cc789889518ca23bc1f286a50ed6181cb88476d819e18bc3ca87e722a622544618473115a54d41f884f1174e4e64631476b8c5e297c308864f18cd053e11b87b10c5e5d44b5688bd118622548a988f30ca2162c62f8c91273e3bec9a38075012a54043ef80b681db162c11b83a7019a24548eb889b01da01542d885f5005e024c2eb88d710461efc04b93a5029e20323b4c78f0f0e14b4632876918c11d964fb83fc8e8311d4b33473d87520eb4486472791e227a2385c5f505451c0e47589748df7216c92d468dad3e15d2341c7b7130a187c34646538b361a0a27cc24509f118a63c3876e8c43188429a85311a1212046854621989e315c24089fc8c17)))) (q (q (ReplayFast.packedGroup 6 0x486291978e80df094c04f838702420af457b840300de0a94041804f283605ac591851515da118488c902d1eba16442e5406f88060e1c129809f04fa2bdca6582bd2926020c02483092f2e2bdc3318ad10a960e2c24d827f17760f9c3568999041a0864206806e8937532c55c85a71775100e1c38253013e09f457b94cb06120204ae1828f2f1e09b4a498999084e477a13ec27d2b82065c1298d9d0d22248213ec19704a61bfc04f838704a62bdc30481210daa0af4a0d825309362c8c156897d08b62bb4201827c8c130e1c041809f04a62bda24dc45b15da428a1c3c3870eaa0c34021809f070e094c33680830056158417f849a8ac3065c1298da48937027c0218253010600ac08983870a1a0af4038941b015a47a402f89790716126c38d8e2f1909126e24d805f8a96114402f449b92f20e2c8514387857a0484a65844f0b4e168424d808d057a113c2d383868937506c0d195c315da1454a498bbb0a961144281849a8a2b2bb41528b2308b6391a15ec0c50243027cabf8121057a113a1c5d5230a6214d46f642bd813e0af49d5804b0b420a641c3caed08b62eea15ec12129963ba404f80c10a2a0bfc1864121832e027c12986a1024208fc70d8827026621140d0856105790486090809f26fa4eacbc587010df2065c1c3860915950e1e0cb86a10d22027c12982bb0eb60e2c186435f8a6a08c48fb91b72fc50d2e02b846a84275d9c48e4077832e01da090c3710a1a573c92482fb2e3e1e2c10985bf02420d2c030815b06be005c31e8317155204dc0c686171cdd0d2e0cb80170d4225f40448d9d1399084e3638a8b02b649241af831902d61b54268850d0e2a0c241098491211242947e49003069600f41c3478b8f160d7c6de478b92e649223aac50d03451cf611a933c8923011c58584908e2705d4494471184565652387c7c327e60fca382c2f10f850f8e45f8807117a21641f197e28d0f1a5435385888c2f065c0518acc8abb065c11f89a08a37142444444a5832e068c0438acc85070a0c498442189fa1b149d443e3a8d24c121ebc36907510ebe9438754875b08fc487400390c2218c8b3881d04b2095c2ae800305450eae1bc85970ea217d41cf886110c6459c40e82a30006096a1d4c0170d8e222c50c8b8b04e61a843488a66833b02040ce4323874e234a18dc42b143508861108d9917fa0d0c60942219b4230a210dc5970b224372109c23f1cd9066e066889a832f066c76094ed1cba086c75c8591032e39141098e99060e3a5407b8e9d1d1a4f140ed8eb508c238b20cdce5d032e391401e859b06463ae412e881d11c60eac756946d1d2a19743438e091cba0884758859b04263a6418d816b03362794709431b8daa088475894ed1c120c8c1098e9904c20eb41d4831a8757382472e83231d72065c722803d04ba207447182211d62166c1098e9929da09841d683a901f21c3ca2586d502d60c6a191c2211d621084a7642219cba065c722859b04263a641d683a904423ae44a1881f103a228c8ed88e31d5a51b474a80f72872512c49386d502d6384c1468374844339740cb8e450b3600f412e881d1146238c756948328da3a520cbc221032e3b02110c21307c5065e72e83af0442086c75c8e2d0072084c74c8e09032e39447584197a9da382413083ad0752065c18dc3d706e90886704821b1d720ebc71686d50fa9086e20e94ec842753b419f82131d72086c11082131d720cfca76878b0f321084389422184263ae419f94ed07560ea411087051d620c6c2128e130a3605ec5e2869d0c2e3a7218dc2131d7217a4110c2131d720cfca76821b9c1209842108425051e146c39e4213867e53b4704826104420eac109821b0752173418d8e95094a0c8c1488e9d28e22c8c34e873d033a108c0d043238b9a0c6c74a84a51c8a51b47568ec10b1a1b8c387890310420c8c72e44a5867e382413083ad07520ebc18482910e221a94b7c431b8b9a0cfca76831b0836327218dc31b1c120bc42e6833f04c20a4439e813309490c6e704831b1c8a291c7228e090b9a0cfc5214a478b9a0cfca7682210f16084c1d687990846510475881a10dd205dc6014a4384c2088410983ad052e384c0ce94c4831306241664a338a22377a512c081010e00aa08fc031023d288e3d98b0e9413165447549f58e9a5a5a2aac5930aa927ce2e383748aa31ec42a849f19e9605d485049e9984e30742bd8c1293cf08bca6842c18582426a4f0c65d06a70d4c8e249d98c6a0b7a4b9c5e90a1a17dc1848972933f0da438a432d8b2e0cb24a7c03d1286512c512881e928f03e4928918891472074471881f007a196c451870e891f15fc24745e58d3a17922fcc5f9133d07a62cb81e8830f0ebc0c3452b8a564b62087c10f128d1e7e02480c703e20ebc3cf43f5847a253a1e7c221079d05fe1fa817e93af14b44ec46f780361bda4e7c4ef17fd161ebc08c06891f161c24745d98f4e17624e6c01714ad272e727877093830ebc70b449ba6a2126a4dec0171c6526e61298ac687f3168c1fc49298b2a3a7c494469f8a7e031428b45478a3a1a7c9fa42038e62151c10149b38d365d322f2c3690bc9267e363870c81a70d3c06949938b9a0a624bac431258d25ce1b9871492cf179c4f045ff8bfe2e447ce81d71fad087631286f10439227e02385351aa110361f4840d0812) (ReplayFast.packedGroup 6 0x278c04d861f061604ac4748253082d036e0b182ab0ece005c1cf80db01ba2bf44f1439f842615840b182ab0b46005c30782ea8427005c0b182ab0ece168c10091431022084c184863f24e2073434e830b0276000c55d83350c0609c44bb40038e7e2f5cbbc906721124004001839e821b0a4414c80610219084e0b182ab0ece080418482ab02c6168c3ae87610c7e005c9dc8af904260654307c6950eb5084e30285a30f2a199c10986788ac3058c15585a30ec218fc00b89fb2b6618149dc866d0cf21584137830705210aae0b186a905550ce621880ad12bd0aae2a4801726720aac19c834f1e0e128431f834f0a924ce4b1b93bb26e6515c0b186a7002e49f4424872d0c1e0284060870c8673149c0b1869d0c7e561c9388bd7264e34e2155c5492672058c34e85270c7e49c4100914306160c2419c8bd7080a1a7415546018c022afc8024601808200f47e545278a922042202c41d083e0a621c3c88717450aae44e860083cb0e1c016416383ca2e540f28163002e5f4442282ec82c75f440b182ab065704cc2e142ab8b3e0bb42ee8549080907962ce97d082c715240b189110ee1058e0b1831703ee04ac3ce8133061e493461082ec82c7005c0b18219042203041559573013607dc57e81e500ca229a155c0c102c6026c1088219002e0cac0fb830511ba0794155432b82c6084410c957282c70cac0b18049062d058e00b8163065623e4076812503e20c5a195c163002e0cac250c0bb15f90cae0b1831506560bec25093c1099f005c48941638036058c250877112220c5c062879e87e7099c267418387fa17a41ae4181966213dc11b818103062304b87852d07e62dec93880470a622dc45ba872f12a10fceb87852d105a14bc5b8804716ea0c9e0df89a28307060435b834502961eb427b8801109e242c0c183272b1601c413085cd15362d520c0c6b7068a052c3d684f7046e2dbc293870f1002213c485873d03021f0c19383f32b160154018865d0b1a1a24ac189008e1f2dbc27b88c106fd149e1a284f72b4a2dc4023813f0a4e2dd429792471182213c485870e8a4f0d1427b95a5008e2dc40df853b1116149c788874f08ea2dcc542924691171cec5b6839929ed1d3e27b95a5008e14ec0df85271e2211d45b98c1727ea1d3c6cb88ae91131684201858890d300042e24863895637da272c4e51152532a430d17728ed163e2c783e090bf13fcc1c4845930a134222fc45f0d3a0794268432980d209c4194482f883a4bc23fcc50d0ec90456008801b02291f7e19096111df51f5601e87f904b51dee11c9736876728ac0dd885e8263005c09881850ab907e600b8087010215720b8c1332f3605648f1823f0ef607e20b7c171198617a40b741719a3205bc3ea8bf102e20ecc6bc83411ace2a346c68d8919860f5c6b887210f662e042c1886911da0e643ef867b0eae14b443788c5067e1b1c7838233005214d413d93ff18ea13bc6c3972323d24e2c57e47df82de05c41d98d79067e1c5427796a68767330c98b816e82e305bc0b88d790f76575c661431186ca5dd20e9c4752ce505c63ea8bf102e21f7c6c241718faa2fc45c0823306220ecc43788990fda2314433816f0d8a14041bf93531b0214b41d08b810faa2fc4119816f019e4d1c8e1817119861f3c2f4866906d2074c6c691e918ea14bc6c48d8712ea4a9a3efc4f3264d0c4668c8d890f660c4443688f310de23145c0816f24ea14b405497211b1a1d44bac8d8086231f545f883111b111f560b78939198505be68c87d50fbe2fc40b78d791986023441789230a5a0314b9d482f80520cfc71847df970236240b78d7902d6362c1a3882e8fab05bc6bc8d8917021f543ef816b105f25ec1ca47df97e2330c6c4816f0faa362c3d58367011a35e45c0832110de22644628c750fbe36341ca92752fe613bc2968d8723be4a743058d808fbf5dbc5c047d598ea02a40b78d791b162e0419f834706862fc46618d67011a22ccbb78d8d0f325c04b5392a909de13c429697b71b0a5e843b84799ab9e1f443408a8a82df36246c58b8130122fc4119897b2ea23464054816f067e0d143c58d6718ea197cbba8d711b1a0f8e29a83e282df330c4bd836102dd1e2e19f91f882df424420d8427081e143c214908b212a4234265816f1e911dce015848d12f11d56691834117bd1c6e35386950f991c064ec91bd14451bfe3d794d513cd1be6ac3939915e51a862cb92be8d170a3c1fe421384de084a342c82f29ad19ce023822f045a2dba334c36909a101b6149806d0531087633d8770832f065c10e4665832e1dca31ec1971375185e0cb868a800b065c0024609832e1f7a051c197014517260cb866489cb065c2724561832e172220bc197082d0aae0cb82aa8653065c1944515832e2772259c197173d12860cb89d28937065c6ce410b832e042a19ec197067911e60cb8b1a88d3065c566442d832e272220cc1970ce510360cb84b28807065c2504387832e11e215ec19708d109f60cb842c84a7065c20c4227832e089a0eac19703a906560cb8194824b065c09241038532115c13e85e92f1e199c33485a128de3bd4a65827d00de094c15e844f00920314b3c8e3f0206041402f85270716109c373806b0fe50af60cb8ee9135a516410682190d0a113a13fc6910ac109f60cb8dcd024101be13e840300de)) (q (ReplayFast.packedGroup 6 0x6fc3b346178cda185a254cdc11baa54cc6f14041806a010479c40a7814e12a2303c7991515076605681d88657188c19540ed86ce03b22b6c011145d067609988ac82b305640ce44bb842e12ea247c6c9091d018e39c80628557010415545158a1625fa1adc35b0ad90f3e10783ce89af38fc28a43d9913a1b9a0cbc61f032d0c0e1ec860685870b0c26b425584aa0c0a310c62115d90c4e32383128def008437b457d802e1e5a25dc1bb0af9094612884ba866b0be419a46cfada21b8c73e46cb997221cc62a888b1a22231c3658ce11a1a2d9439081ad07364abc78f80ad0c224b4cb4646cb946228d4439888b118e1b2c6638b650f923432365c88b10e64c244224681ac6e515436786cb0d01222e68081b1197122260e291de8f331b3c3cc45398e5e14e44a84873997203145c68d0090a3031435248459a2233bc62a976f16c90f5631a83d488ef0c5c3b596e282ff11dc0bf40e580e20392408c6c51289182604f804a824f031405d8983047e07ac093860890171174b3647d5819a07823e4c7eb24e90786be597510b9a22f48dd81e105291eae31a87e70fda46ec47b89d926be19423b5c0490d491616b2b8932871f16142a189b2855b13f44b44063855a0e3a015c6c50a02005c3ba806300551cd67878e3f12f100ee01d92911e7e00bc7bc40e38f6e26140ca40918122038a2d6c5ad10291c76229842e8ddb1ebc3d58d3c89f3296c41641d9822e14b40ec84f88dd7114c3ae44a1802e128236fc0a305951afe09c83c88b371ba4ac844df8b361b94a1e84de8d631b8cac841c5810602240e2467d8fd65d422d6c6b10e3a19f43d188cd12110fbe21383ef083a16b420886df203a3cec7e3803f203e5044a4f43ef883a1afa07ec3ef1835009eabc8def1b8a0d1c613815b19fe0cfc5ce82390f5e03f46f195b10da229e4ac08db502de098414580cd004d03f6abc8dc51bde33fc1a38c270dd603f496646ebaaf237bc6e28347184e056c67f833f173a08e43d7816f019a03f454592cf1b6a09841458027a90e325c1cb81ad2e7a009c433877926ed03f63c28def09e237141a38c272af2056c67f833f011a521c64b80fd05f236d41cb96a681fb37146f78cff068e309c19f830d0bd237bc5ce8dc50472173407e92e1230e1abc6f184f1061e19ec37540fd9b8a17a46f78b9d04721734abc80fd0a0652646f140fd8bd237bc6cf86b72af2045c6e287af011a17842f38b9d047217348ef87351b6a04cc64b839701fa594c435890b0dda14d433d876b1be11cd600b87c907221cd439c89668f9337142f485e10bce0c243b5813305f2325cabc879f8d6637c23b5c9bd0152353226ec04109b900fe01f803d2a1d04d611f813515911d9e0ae84ff26411d8e28689f6857b452415e47619e1a48323aec2cd09ad1d6e2568d028e9f02348ef45618b3e0a622a4c5610a911cf6c1283748dfb21cc3ba86fd0add1c3e3b889588d4f42dc7e5907f200a5bcc7c6404380860b321d6c39d10a104c609883ac84bf165c12f4679a896207c005899a8adb005c2b6857711e118fe1a697748c5304ccbcd403b807600d40208f248c1f351c5ee83471a6d02fe16697f9017e1c32301d58104e6202a2c6c23904662f6a2b0cbfb068e36522a4cc0f1b610ebe3da8e0484f709ec3d383ae8a8310a414c452784e224f20f6c1ed17d62fba259c4f12ea111e611d973888c702a416543f98b1a253a1d5c6e1007a250c996881d0ac6238ca3a439f87ca53221bcd6a71a790cee454866b2b450cb665c8bbd09ee3832195c0bd165506065bc818116d50ca640e85650f910ade3a5875122110aae01996c0809b02fc026428180ca0ca210fc049018a5aba10cc4e304273874af0416380661a8207cc4ef1c9103b60fc948681bb4554ba840db896e143a014c2cf00521d6a001c00308ba036a030c75d0ec212ca001c00300c200b40b186a90d3a18fc93880dd000618fc03080ed01b6058c34e92710e7e00b4b7b8f49212e40047e3803125ee4654845844d211d03b60b180030d3a0184938833f0d5218fcac38e0c80c3036c0b18695026603b418680f90a9204cc11f933924fa278c8e99221081a185c02187c700c20cea07cc13301da0c3411f81630d4e1a5400180170ece49f44f191d32442185c140861f07f103b606d891102c60c1c9dc8351067e1504099823f02d6036c35480030c7e49c40e680f90ec649f44f19827081a125c0768ee9056e15dc909979b09de2c7207cc163060e4ee42a08133047e05ac06d86a90c7e07342a486292672278c23c8baf01db03b407c900b213e433484083ab20dd03e610c80f920063fe41098ffe8433429c843907504270de469640f98b2e03e47e28fc907563f0a07cc0f90fa903b680790cb21b241cc851832d2109036e19581630d521a74001863f24e200b406d876704020376185830907fa13bc2879187121a383206dc003005a058c34e863f24e21cfc0e696f70b860c2c18493b91f12400484b908920f63d24017876b24e6419c40f91fb0fc651dc847407780ee0a42001c0db0426058c155876708c6000c93e80990b461a5400b80dd0c3e23a206ec75d0ec2005c086861f057a203c44440038426058c293863f0d3a03742b0801724e207340f881eb00920c24185812501da000a06ec0db0426058c15585a30ece005c10c8211043e) (q (ReplayFast.packedGroup 6 0x2d3c6e3822114ea005c19f8e310ace55e40ca841523ee230c47983b5067e05bc066863503c21ba44494195844229d45a795791b8e1eb419f819502de0f8c066863503c202b43748463050619420cac33f14f6144c38d8195190d0f361108a75002e2d3c19f8e2707f638c42b3957907c65dbc1e68a7b082a1c6c18b43fb844202345a743e394ea05bc0668b4f067e55e43d883e2879b0884099856714ea2d3c7138017067e5dbc1e6841515ee18ac16680ad07f605bc136828e87f71ecc06683e38f56066a1e6ce2714ea159cbb784150c565fe2040c01702e204cc11f80810f2648c425243c1826606e21dace270ace29d4054965f2af22b4c1da853514aa37241a18da2876b08b493a92a91b920f8c6d64283a61623ba0cac3b5067e0c3c17e8317044204cc5a7957914ea02a409b86770ce2582433a8107032a1dc4233852d050649d40b788bd019a18d477e91bb28d20b720cac7bd032a18bcae185cd2f9226d4a9843b5867e1e2cc048476876702a4041818d030a2bdc20686de875315c42bc87b7146e0de622c89ca865b18cc3d8939e85df5f1ca7394211fd9063e0c7824485af19949d542d582660eca156c3e9091e5a02132c5010e290716b7b832c837746dc0da41a19a9a09946af81c50f5a06846a986b503a22f94279823714ca0bbc69e81bb0a5a151429b970f008e356446088bd0e3e06bc2a388ab109e22d4acd92c3055a349432f8d310f12091ca1685b307990ab60d7871f0f5a1ad42798237074a302c9f185d92a920b5c1fd41bb85de34f415681bb05de34f416a8311a3f2011a16ac2651abe14d484941bb85de34f41328d5f038a1eb40d08d530d6a07445f284f3029a005c19f83451a4a32dc32f88f51a62346c1d181bb008e008c29a81ad117a45f442c942d05aa4c120ddc9a324f64f040dd8a9c84cb07140e88be5002e09946a682ef1a7a0c4419f83451a4a32dc4a89859153e0f043968625041e2122188cd4d04ca07140e88be50342354c3d684f3046e0534a0696931c46045c33d955685df07140e8889717c909962a18d4c838b3574af581a11aa607445f284f31a7a07141bc9327067e000c1a08d5f196e34941cc83a91a61071600b8047038a14d42988d4d1abe0ed46ac41c59a7a06846a981d117ca13cc91681c5124507466a6980903a234f4132852d26a5099613281390342354c1778d5d0a165e2c59284251d050bbe278850907ca5ad2132c367196d074609c8b770342354cc048d3d102607446ae833f09e2248cb3d852d0cf6074e28495fa83a3602409c88131aba14240d08d5309e234f484881c5068608fc4a48d24834335340d08543034209940e886250ee107460e88be509fe05740e984eb0342005cc01861f0ee1099635481a083a7068400b87850f1a1e543668197294106860e88be51abe068429685350a5e011c6a686e71ab106860d08d4d03a634f4266935283a707445f282430d7e07441b18be4834307445f281a1067e248c1b18d3c834307445f2823f0266057428181a083a332dc0e98d5d112e34f41b081d31aba225c69e8b7703a207340b582ef1abe09942398d4c84cb074c6ae88971a7a54d445e91bb068a349453c8d1b1a8a2ec494941d383a617a465b41d39a9a1b1428094850d8a1404bd58d5f03a21e0c3dd8f111a7a35642978923067e3a420e8c04703a2357c1328d3d03a634941a086b283a707446af804704ca34f492d886f10ca059c1888d5d1a9a13f421081d2862307446af804704ca34f492d886f118a008a0e9d17f03a63562132c265055b0d8465b426583a2357c0238d4d04ca357401188bd10b22304485884f100205ac61687a7055a34949f1958b303a09842e68071052e32da156c5b5230d099636286a30f760d9432541d1808e074413283111a79099634e87b71a9a143c1568d59067e14c449141d19aba194c02384d903a108ae1a2871083a335341158d2503a222f446488b510e25d2c69e865f0a7234c46ac81ad0e5214c43a0851c83a313dc0e884c71ab108ae27d84f7045625146ac826503a1194e3c687851a9a1aa4aee45b585e20be493f8d308af717a4748447397ca603423994f92121071669e9615099a0cfc0e2959f1a4a0d041a18be5196e3574046869d0ff1071619f8017042e15ec5f281c523be14246a6457b868e0d046ae83811a4912a625494991bde371c2bd8dda8a971b0438b4517827e14240dc41fd848206fc28b806503f9143e27e8810886724549b482dc82ff05fc29b8cb082ff32c42a18cb5008e32ec2a587a70e3e24fc0238cbb16aa05fc9da8cae82ff14b411887a70aae22f445a9673118623cc44a8b550a1e32cc4ff80b1015e32dc6578efb2eb210cc30a817e8a1f14b411887a70aae22f445a967308ea230c4798895035e1c7c28f89ff140632bc2198b552cce32a465b83a51df60404bac8e750b6a1ae435b86151195138e2b7898e80cb031403242538dc2194a0fbcbe10496561a032c065024a04fc1b481332b0d019603284572d6904960fb830b027e16743ce875a80cb049403281330a1e2444384879d024a07dc1b4875a824b031427140658a0203140fb891100ca0c2c1b0870e80cb0c140f881eb002e012405d8661024a04cc0958afd04a60194ad78375084e0a4a0e0c02103811d9e10a86ca8e7302243fb80890fe1045600b81148dcf) (ReplayFast.packedGroup 6 0x21bc0028c27074237c40cb80e5973a020c64b822d01ca0d3c0a54197984e2e740418c97045a03940e8814b9b3e052c14a820a824f1b140cb8df10f6e0da426885e50d3a177c1bc4005800a049c0cfcdf1032f020c3598c96824f0dcc28285e9163100165ce8083192e08b46f787af017e21bc4628899000a0834281819f1bd21acc2ab8df10a5a1cbc2948197055900166f780bf10de020c64b81270f3e37bc3d788c50a0622645ce8083192e08b40cf8de90aae14b43158197055a1dac002419f918a020c0f08c96824f0574281808d033d02fe04189e7192d020e0418c270266074c1b38127010d020e041894103a5020e0e9816b1b8a020c1b482652b1e02fc99342d38d6e0d1437740839bde309c1a38c27173a08e46f794d1064a21ba002c01708ca020c6f889f9047e02ec0df8e41091a0012041c15d0e5e0df49c58a4b041a020c2008aab033e13ac1859236855b2e746ec80cf248a057400b8431087a11bc99a83f102de21542758785133a0b4c0448629085e325c22385e705590b4ec1c848d0a420574275878d0f0a215421f9245002e1dcc1698083070a10b42178c97088e0ab66d3853512da37c20cbd24502ba005c1f483e709161ccc64b938b0ee614d415684011be210f429e924506fa085c27587850f2a065c99c41278176030400b812708521e42123c4f9048d0b66397883284cb371413280bf817e0682132c5e904ca140458c839d1be2140400b8dd11bd20b641f4813b011629ca1cec501066b17a4c0542d98bd214fc93785690cc20da48f4938a83a30cd40e9801703a2309c1ad8def068e0b621adc7b70d3a17940ac95da85b30b646da86811a990cd6bba8dc483a307441ad930f1b8a0d4400b86070b0a36d42f2802705b3000c3219088852b08bc5ce415590d6213c437839d173a08e41d080e502aa367c117820b029a378cad886d1063a36d2117c0cf1bb10556435884f2b724f8a072c1ad035e36d46f489532f2e1c146cf4079a62e371403c8b9d0472005c0aa8df10f520eec43391bb10de1fb40b780a901ca376203ccb9d02de03341d88239002e0cfc05f8027192e05546f8839d00f2496c52c88670d8e0f5c6da8721035a4dda0aac45f142901e65ce816f019a0cfc01382951b3e08bc6da944f24b6219c8dd816f1b3e0984a3f82d910aa0a6c6f1951f02aa01e46f44295973a5d4cb8f83cd07f605ba013c0bf192e0ec419f8def004e55e41a387af184e56840ad8b9d02de0a546f883fb1e6e0cd417883e287f737c492d8867237603341ad826104e20b6414d8df12b9e005c3e88db50df60bc4bf5893515ee02f41654295819a573c1ad8239002e181c4998db5072e06b4b9e886f10ce20248dd944f04c20b6416f829b0ef20b2c9bb80ad267214b471d40e5819a262c949829b04c20b2c14a80ad01c90f8e37d8db4879b1b1c334431d84721c842c1937710cd08be92d8867045e0e8437d81ad063a1f3a1acc017067e0d1c0e98def2b424dc4aef82a9124102fe19f91f91b8a005c1ac83cd184e0d1c0e98def0d8e02a405f43cd867e47e400b83591c6208fc09992312fd60bec51281d286b30cfc0ca822114b10a0e5a3853516cd0566396872b1242276a043c133047e05644a68087121d08060468282835302a4320413182663022086c083011204c2059c133151d00662ce83bd0d765dd41078211048602a40a780b3003202a40a783bf0f0a5cbc19782ed073e24dc06f8309052259547394019802e04340548243029e0f9422c95fb0b46037c261866b2eea0a4410880192e5e39cc1ac977d041a229412096b517765b443a186e9087504360548243029e0844bba81a901be168ca64833d00321eec1ac810c835302a4bba8243048211c422a84590e865ad40d48e7c816702a4b8a820101660bb406f8298876b31945dd42018ac2090c23f91df06ae006420b41a997761b9452a40b38ac2582c0598623030502ce0d480df016506a63dd854a81671eec05940ff8f060efa06fc45d0bc2005c05483cd082217a421385a1076a57f435480df11062e5c18484ab0282289c5f080fe81bf02a422c85e10bd2037c30883b50d5214cc0d4842b040217a42e681a1008e2f8411885ff1e461cdc0bd8c6509aa2f721dac01701520ed4a6443cd802e02a42f085e9073e0ed630f8686850704cc3ac422b8b2e05d433c96be824b090448f812523f9074e67f822b05061b2c0e984f7179e0d8c1e6422b879a0a0c36581d309ee2f3c12184f10d7e34120e9c1d3067e0f34115941b179d074e1e6822b179e090c0e98d0f076a20b4460890b109e0a0c3658a2d145218ec09c836319be0f2432f8d0519a638dc9f993908457074c68783b5105a23044858801079a0a0c36587a7145a28a431d8cdf0cbe334c35b8853068a18dc11543cd876a074c68783ad19d90ed66298545076a145c5e743b5876a33b414186cb0a9a2d8a1dac2830d960f345e783b5069a170466943cd86c60ed68fc8c5285070a0caf58cec850706841418c53071f151406291a881f704cc07d428383a60eb468742218266216a0e9c01703a6026634d87b70a0e0e3c45d83e501321a0a0e9c54304422f3c09c86a903a508861f2854304420264c2c42218d962d8c2a6977519d90786117853129e10656713822114ea005c19f83fb1c6206542b383cd2ede02b4bcf8414832b))))) (q (q (q (ReplayFast.packedGroup 6 0x13dc27986cb064a33d218fd3530a5a4d1c9538723015a00bc2188611063e257c681431f812a14bc4309772857b074c15e8b471896312418f92b4857b13446788b6719f20af495c44d1875a2d7467280cf0a6a176a1c3c3a7019a2032010c76b0ffe00841c344cd84860db404691b485570b843e6403f89ba0aac01f44c7a5ee3d348308ae313c9005e00b89ae864b005c192424b802e092a1d9c017076512fe00b888880f3005c03c4099802e02620e0c017038107de00b81f68977005c343424f802e093a25cc0170e69038e00b80e28957005c27244a9802e157202fc01700bd129600b8afc891f005c4b3448d802e2bda055c0170155122e00b88e888f7005c4ce4473802e27aa237c017091511a600b8e3088c7005c496445f802e2c8221fc01708d110ee00b897c81df005c0774439802e2482216c0170d1d109600b88f88843005c3ba4417802e1c3220ac017101d103600b877e8817005c9c74401802e1bc21fdc0170cc50f9e00b858883fb14ec0fe41e183c227f468543e3884e1a2a1ebcf6f0a510f4e02284d6879b0254a3b81cd0be621d443c888111ce10e4519931a879722f44ab43a981760914206439da16e1d3485c438596aa11e4657437f81ea1f721bcc58b005e25721bac6130b590ae63bb852b05724e221adc17b0fe9029604e80a5058d0d6611d934b23850cee6a384f717b90cbe099884a864b06fc210938f041e04f218ec1330ec10b5613396d10baa237c470887d10420f8412e9004857b4acc8e142bba9ce095cbe380391f550ab67fe92f720f1052622b86a4828f051c0a487ca852b116c3bb408786ce021a132c2271b4d091e349832e845f1674166422d8c4e53ca111d69f0c9908661b48e8284171a8c6dd41e18a2227f42988c5680ff01fcac341d18d8a0cea0e3c7b30dda34fa07ac5f30b5e0f2c2c5881500ae0f2c44087bf08f603d4bb941b985321b2a0c3c1870431067e04993670541065e3b5888682c702a43934159a54e4e7493a407f80fe5c220aac0cd0bb5052e1188246824f1644c0389a482431aa41769724823f0aac12d40e58e9a546a053c72f038d0186030972e80c72efcbe58b2e807b05d47e3400f801e1674bef800f0b421c1c01e83670b92148c35684b906160c1c2ce842708b605ac1e982d50d4e011c97b8fb103ae3dca007c30b007a109c0dc80630616003c01e830706ce0d8c35483e5089205ac1e98bbb0926076c4eb4063861616743ae400f86161074031803d084e10ac8f180a711421c1c2d08307140a16741b3836303721d74291856f2bde27cc0079493162a0b14b7540a7807a109c21591e30e0e1684183833f0b9a08a411f824306ce148c2f5800f248a2c542548b8e80c700f4213842b25a100f601e8059884e378201ec0e5060e00f450380a7051a0d8402c83e50d52058c0318b15023e2bea02cc03d060e168405385e106c20394383833f084e19ec2e681210afe24640079585042e593c035969d2abe13a435780588243005c2c4866b0cce26b410b84e900d5029e503803d0e0e369c2b785bb014e0d3478e816315a1029e3838da70ade0c1c01e97970b3a109c2d0837502420f9435480a702960c1c01e870706ea1b0c2138da70ade04841f297970616039422d809f02aa0aec70e8127245e3b220aac307007a1c1c1ba86c3013e109c6d385bd002e168406186fd1795052e2328b930e922f2a01ec7070b422814383803d032e00f41b0870702422f2c00b85a10d2e16242de85bb0d520d341b0830b0e0e1674213922f0e924f445c982bd0f42049c3ae9493058a154a090c0170b4201ac4ce81210d0e1a540aa403d82960c2c0728427097e00f40b1815915a627c47e44163860e005c383869712ce0dd4ad78bca807b052c0728707007a0f943548ae5097e0c2c5a88fc902ea4bdc79e403d8bda12fc0a5830b0e0e1674a65873f007a3cc47d881631fa100f60ba8f391ea600f4350414b8296067c25f80e507ca1aa44c38e68833f0cfc2e689e88297052c383819786c215ba0a5c70702960d845e58361084e005c07287070b4226740cb812107ca1a5c2c485bd0e924f445c98bb51775065e00b86871a9647520aac5bd0b7223f44e7414b86160c1c0728707029605540acc0170e0e109c34385e10b7a569c03541558b4251bc4c38b150816088a0a5c3e50d52261c1e94127841e27bc30e411f86162bd40ba849280b301642b586ff19b9039600b830b060e1c1c21385a1083a10442158a7301ca116c93e811f0bd6138c25d873c823f073414496b509262bd4831811e81cb005c1858707084e1684afa85c328de139404740bf819e18cc8d992c4807f00fc7db40838b3e5f7c3b84079955e47a2013c42b07f900160e981a1000a371401397151be1009e0138def000a37140418c9716022c1403c8c2706c2585cb458d9f0cbe36d203cc0052fca3712013c005262e3712002c0bf000a009c19f83b10106325c5ce8017184e296411786c706b20f5c03c8db50bbe0e5c0d6831d1be21edc34e83a902b21b4a05fc0051272009a002c0051bc603946f780bf10de2314278837e81cb24e40728def06d203946f7801706b6067a072cc27000a378c1d08083192e1ebc05f886b10de213c48580e52eae065c2e681551be100160418c97000a309c0938def017e21bc4628023024e37bc05f886b109e) (ReplayFast.packedGroup 6 0x46ec42c8281850227620a3c7b12fe6230c4799153117a21648dd88c9035e14c411d83a70c6a03341c389d923ae066c0aa942f2a62014c2d880930162162c0a3820484bf02b49a280608263151409842218f0a105a075d7f70e9a0d4c40686590cae235203cc209044201e42968aed07ca03aa03cc25f19e208840e98b67197628e451e87b107ea155c9a98b230fd612fc03c93b11991097e11083f503a61e9439f800704be270c4e38b4705d2011c15e8b230ea212fc03c824b2762310a15ecc4907ea019c15e425f84420fd40e986d502d60eb45ae8ce523ee230c47991530a6a1e9431980cf276a39d478991c32eb202c443d42498d424bdc2f990ac842b39fc8034111ada239ec2eb811111c25e0c8024179883e106c38a814d842a06e2071c59d029a10a4071414d861605342fe90df0846386485c414d8b3a0c2c55e82e901223d54019825b103e206c43e88e7029a113423090c7095a45b20a6c9052171024607182e9075e02445d9844308a6431c0f490da81230c2c20d82e901224d147a6409185d2109c14c81d30b6e4d14174927310321f1440d88e7103e1f6440b8881096e109c2cb90b50c8a024485685f304be07a4225861b039a28cc8594091884e42d48458ea10862024420790aa81231f04124805728a6527ca849199029a05e4067809103210ebe2db82e90b2e3c9c12d881f10fa106c4828f8c81c7106c17492f71e9a00cc1d790b30e96038c8ca90ac81c70ba497b83af21661d2c22480e31f190ebe97b83af05d2116c7c680b7816e111485643af893e12c425a82e90b264bdc85990af0e96196c344890310420962174c2e9216e0ebc20f8f52875f252c1d7844321890ebe80983af21ba523c40f87e312960f0c7ca803308a6436472190a68787115c4a543af883a252a12ec94b075e0f0c809841d21ba3f447a9803104ba207c8ed87d9078e21a486943c78786404c20e8f5321ba0ebc3be840921810ebe7e883c31ea605d41d743c3883e252a1d7c41b21a50e7ea94921f0d924e621c2c00f084e053a1b9d6f707fa13bc706433da026400c3a6901486531b2c65d87a30aa50bce5bd8b6d07322dba0fdc37303f50a562248294823b52744ef8df708de14fc1ff938b084100360eb91db0fc6003408e42eda116107c7a442c3805a3d2a0d5d1c32a661df43ef40738c6a03341d3823b2b2e00646a497cb01ba22f4464807300ea46ec8eb89150bea024c0a38097812e06ac4b54147af9e1f3ca818147105506ae06681aa8503015410241ab835a06ac21942658c6a03343d8823b1df63c4c29a87ee840b17d4049802f00f660fc3e987d722ce20543b782f30e1507ee34e8762826303144af410d826607ec0868130819714d493a88bf11da201c45e885911921e9c1d1984124fe06b4bf187212d1a02bc3ab865d040a0e1c06587ce833f1a743db95608197032c0cf42098d3a02640038209067e0d943b8852d08b61a9467b424b8fd6155a123c00f07c5089e27d824a81030d9c0404223826e1ce2104c0070de9080628184cc8383143410040838b42020a00ac0150381050600d856c81fb04cc41a40e784da0a02071c59724e60ca496040dd81ba226a03bc14101f900e6af58d38804f0e2c5698e468033039cba840078446009c07180a90b3a006444e80068033167406f824700ed001e00c82230c3e167422c8625044e082401380e309822a8400385e1078e0a62003d1bf0e7e10041f393830caa19bcb5a8e7d0d1223ec4808903108221f441083db200a422c83f84df04b63d340038039010a023460f83191f1a0f3c1d4422787ca038a111c59d0446006444e8026844702a40d080e307ca088c11380a92e5e599410487bd0b3a009c13280e309f60f0c30195fd0c2207b45c283af10760984bd9426581c6009cafe80a907ca08240b280270b3a2272113c0270b3a02a4071820904ca4dc4afe83e5044d0996afe86050a660bb2113cbd70e85082601380e30b3a15ea030cf732022401461b9006804f038c054859d004e091c0308e91041202a401385a311060e7c111845908ba038c30881a1044e00642778384844f5bdc09c82c2844716743a14209804e1aa40714061867a1054132822700c1009e05480e30b3a082401385090a0e0bb2104c59d01c6115453186cb0d9e1d0a071c00501c613bc054861116e211e46a141ef8f7245a207dc92b0412269a071c0fb08aa02a422e859d0c22001407181ef13ee111c2e684110856193447b88c509aa006469c80470ce6088c0ee91d089ab3e347c48f911f2e3e3c793859902f60d2a223c2151a9d07be2ce83fd08561c543b340e38152038c00c84550b3a32c406f85a51bfe1d0a071c0a9067a03ec22c859d2bd607bc1fe842b206e038c61941efabd60cf400284550b3a184406f903701c62ca46478bbb0a6a2e846e488051bb903ee22a80a90786117422c859d000603ec223862d1106053c93784d52992037c14c8bbb2d6a104c04580ab03dd13562ce84590152117407d847105d90ae630682b889a30dc40a7446daff2065a210c6c50841119697b8fec87730fa460d4325935a246c1f3431fadc2480a0abc30f032e0c5a033c07103a60ee49a996a710de21b429684ef0fda226447980670c661c8c18f883f0c220a0c2e68b5f16aa0f94062846508da10ba033c4ef00ce312c6798157178e)) (q (ReplayFast.packedGroup 6 0xee00382e9096210a420d845b012200ec8028f7307be21fc3f28445079a402201cc755007104b611d8b7881830cfc060826b052d019603281c4821b00b41b94065827a06840e380e5047a0eec43788c5047e04cc00181530a1215142068115021a01c405680650ed204b40be855682a708fc0998003027a039424481bf1362248a09ec0ff027a2e6a07fc33f01fe10a4197413d867e04fc09e8509047e088c4a481150f2610fc91896f8827b0e3cb7b413589de04d41c7800301ca053c19f8923027a09da09ac0e50f6a04cc11f813502ba04541e480710112109419f84a901922594baa8b5482730dfca3b41238a7e048a041c3512b9e0b140a082a7055215f496787c7010626e41f5822c81ff0cfc42684692df1025e04b8e751df6470c2e683f100e21c72041c0831e6503ce1f293a0817f02fc35e8431015a297a070c0e10f9e05b407989be81cb32b4072838f19cd03966568007058a039414d855f195a06c467340e5853632b407286d51426285c5ae81d3054a330406387c909de13dc4ea852d178a339c1e0941f1892051c67540e581ca1b2c4488ce681cb03fc66c813919e203945e28a13142e2d740e98c491646032e0d687a50a6a032a09cc6cb0132339a07fc6cb01fe04e467887b70d3a001c4b6413981fe039409c873b16ba074c29f95b728123394218832d15621204673413983a62d743d280ff0a2231248fb8535117a230c44a915311e633940ac97591cea3bec9a3844b0c2a22343e2950081ff33ac67381d319ca18cc5ae80cf01ca2f1411986cb0f62141c07f8c490a6239d42ed8f130b9a01c411240ff83a62d7467280070d96080c678852f0a8a025a072c6cb0a1a0dac03c40c78ebe5d42060c29912190286a8f860d09290276c1f805300ae138204dc4030d221ef2032c0c1099d012e20c83fc8093012403280c70142001c8b7804b06c20b5c182830b05d2120c22b81f305822c540728e7c8097012403280c70136283c0c3804b03ca0ff2025d5eb2bae116c03281870092031c04e83e50f06057c3dc87a1027245bc08b804b015a06840238c650fe6391c1569435067624ac77e8159035e309204ec0652836084a025c04b013a061c032c06523f102760a98363013a0c4c07f809d123e22dc02540ff8cbe012c2808503054203fc1944153a3f20276150845703ed012e0a981bd013a0a8402581f682a703fc0a983fd048e09041978418848f03fc0a983fd09ce2a4c1218917072507de22d82950769054e0a981f726fa0c141c641f783ee054c07f82d701ae0d3418383910b021b0c3c1878f0c124584c0c41f786c6054c07f82d70542001c174845709265ad458a8e7d15ea1d340ba8be882a7054c04f824706c6451c3c284572d6a03040fb424786ca134407fc36123f20d84123937b26fa027407f8392848f0d8418b8361077e1e0c1b0845b05420b6c15881cb2fca012c9d5937b02060a64213824685b7035c1df83bd0f0a08341c98a931d0a0a3c2bb8b8b05090a8639887b9101507260e483a5168a0a8459d41c996762cc419182db168a2d04598832326122ccc31a83a703922cfc38f82f716821ec459697f32fea22f423a88cd06f257ac5a143798d6e1ad459a966716790c8e17b8b2d04622cdc1508b4505ee2cb40da8b40854306c459841c996620a841bc8b45074a2d0417b8b2d15ae06d459b873b03920e4c1c891f7118a14d43d28b330c6a254c59a8b2f262e0d845a186b7064610043a386490b9a293a200c379168a0e9417b8b2d16822b5c0da8b370e76072459786a5015a0d842008317022e55ea200cb3b05ee2cb429a83d7089a14dc72341b5a3ee22fc4768807117a216429a8721073649fc0da85fb23cd0e9617b8b2d075a2ce2150c2a1168a0de60d88b3a85430bdc59683ad16720bdc59691f7117e201c45e88590a6a2b5c1679309166e0d7c220968d036a49fc1508837006e03dc3fd413d837e14ec990820f027a102a189c7bb228d0bde59880c5171a2cea16dc7312cd108763d88635019a066c3bd80dd0fda1ba447b883e801308ec3d892751dfa0ffc9548923117a230c4628269072e0d0c8dd88f300110466296821c8197032c08c826285a718d441e88f7122a194413085cd05210a8e1d397512f96230445e83131216456a091c0c50de5046e091959c819749d445f88070476032c08d81b482471adc1d29275117e23b4460890b109e200445e87b109ee0d143e1981d2b760b4cac5865d01ee01d42e88dd7105620a48ed88e3108e048c34482f706266102134c635117a230c46491bb22a623cc4388915117215d432783790775034644e84052d6900263d886350aea35242e886db064617c430d88e522ce208c13482a30012034424289d884d30b7416d80d504d10ffe2e786312a710ce60469734812f033c3d881590672269a049c91500aa024c017809687c7413c97b9130844b0fc411243cf8c6a14d4a9843cb941a2e1c61f4111ada216bc374811087575fe411041e7878e10a400381e705d20cdc0bc96b507964bdc85c90b507563f2a1e5c6011f62396c8089015200a05dcb61929f1402158c32b874b0ba60c4c1e543c780e20f0e4db82ec84430884aeb438582662972123c4c30cd6003c1c28247091e09ac1598db6875f42c437290b886a71ba4365420590ce216443787ed11724bbc10292da857b) (q (ReplayFast.packedGroup 6 0x6b401b97b7022e098a01bc1ad073614d411883a709de20b495688bd117e232442c880724fe4c140f1811701ee00dc97d81450f9e0e1c06a895511b10246046836d0486056c5538357290e045c2778509008e227c41682310375018ec048062810f074c93a84b315da1884684885f19f20fc41324081819a18d493a953102aa22f42c585cf2376216414091d680c7008c0e480cd0102074c4c4898d0c6a048c04382090d9602446d780632ea2006406e80c72d5a162c2e782bd117902464c6898903a607240e18bcd028e000c5d240878102074c091802317a607244c68989010e2e948fb81b50fd62f0a043c1d30246008c31a8bd3039226344c480cd074e0734bad838f0d3e1b2c6d78bcd1bfa018c00c8551018e5ab42ec858b0b9e00bca3086db06ea1f72040c0810392008c06680070d4a0d8416280ad077a0a6c11492ec81035c5401181c9019a001c61e93172bae21443528785176e030c1d58c01135614d405e80c31876089c6178da91816052c61a82951819008e040808700450206040850702dd020604c85e9043205ba011c0810046364a043c16f000e5c9a040c023010235fc44b8bf901ea0262040c0230102021cc048bf8810f02641b08099010e008c04080072c2e35b404a8098810f02040118d1e81035c5404c4075847a001c35b834329a6046428c402380ea2da403a8b8300462dfc04081c9068e13dcad288511695020603a809901022d2c0628086810301d45c18023075a2dfa011c02330120722011c7a710a22d2c04c8081000e008c27b88c12bae1a9431c97f90f0a030c20b8b7c810308c411e81231696265c5bf4075813201d44a080911b2201d404c80d31a3a04cc1b3808101f611a40c580ec81a7034c4bd809100ea0e3c68e40d3812235f46c8807501320e54b53833f03da0e646ba8d1d05f2596c06985270949024604880fd1a2e214403a40fd81fa01d444b816f071e2f5207ec09100ea08ec04c81330272056409280fb2ea223244388187032253442c183431a26358c07e80ec832306442348d168323023404c4187826608fc0ad81f92e6905661b38098812f1b6404b4139813235ec1b38133047e02640928139067235a209cc3430a3214b428b816e824b0264277896e81f703243c988b109de01c400c409180ea250404c4075812201d463d40958d4a030c1d5407582de026463c80fb13a2061c46188f3024a454c45e88b5112a08ec003815905d25f943a88ba918e6470c9a38efb254e01d404a8138830f31e404c953509662ea41008c7682b3026463c80fb04761e9cafe8ba909ee54d445e88c311e605642e681870dc61b6c1a28c6d0cbe31bc390942d0c8a09ea0c3c361078e0a620accc79024b1e9c66e865081f731c404c8897175203d6afe816e812f191446640918122025c1d68d7a812f0244bb78d7d150214d41ff9275117a216445f88ed01f635bc04c88c311e6454c45a889514fa08ec3d380071aee5d648e18e7502b24ed477d802f0862025405680f50fa6527c2e08d6502de034c2a7809681230244bf2809881f714d43d3872107360d7cb46844124fe1d5c3a98bac812302641b0853504761e9c39f80070122064409297f9295a061c05681b51c5e03ec5f6817501a1064668e818717aa29145208d1501970e6c065418795222a545fa8d7309ee18ea048c0990cbe061c68e809117a9061e1b080072bae0abc3c197d7041a0e444d682ff02c6123c14c417d8a7a0b620afc33d08ae4bdc1ce8b14824b36445c18c7b1aea364c11d81b4824708ec11b81c8813f4ac4954942910de14b405688990c16257a04cc0991992329c0d8816e81330264072809f0d96225c5df8ca7075a310c09e81232c3a248a04cc16f000e0264b938cc8813305bc04c86cb024a310c5ab823b03a614d40da8cbf0cbe32f408d9809177d04c6af586ca824b05bc1c78ca6813f05bc04cc125013e265c51f8bbf03fa026204fc209013e332204cc099024b0394653820919920eb41c78c42813333145ab8233024a32fc0988099199104c60db8729000e074c3d8852f0a3e10c465381b50262310a092c2091992027c3dd927b0a8a049204fcc43075a57ac072404b8d4a1dac04f804b091a0ecc1fd847f0635012e3b5804b013e054c20e815f1b4e218c2de8463179601620afc1a50d95012e099815f03d607c4062804a82bf001c09982cd029d054e215800702a60b142f4876c82a7054c13f831682a7057c04c85e9084e054c1fe85dd0bc6001c20e95eb041614543a196b515ea05ec18782c5162a261c1c4832482bf17a421383fd0ed617742f18007083a5884af5820902be5abc58a91df064a2b4a0afc30f02a717a421383fd000e093c24d82c4807b05ec01e40e3891a068a06dcd2917d217046b040918b82344a02bcbd907362fa201dc4290076024402b841b081e085497b87430b5e3d34a47803326561df440b86b10daa05ac3e08e7d01b6514202bc42700763ce480080910836103c1339005200e472c2d7805710ea388423587c10daa1b8c0b59451202a036e26580da8077024401d842709de045c19f859d0616038c1748337202a396c93384291e72106c2079005200e01041ed951b0b5e015c43a887f10ee18642b285f10be617bc3e087db0f8a191c92c94510dae5f540c8846b119a136c11993608123109c808841b1351) (ReplayFast.packedGroup 6 0x338c0d687b1000e01dc49580ad059a32ea03bc081005602745b38cbb03a6001c009801f03ae340c77e80232bd600b416286cb00ee0a9c2e08cd7069a0efc0a087850f8d0276040802b012a338c0d683a3039a007c04e809981322bb204ec0810056025467181ad0746074c5b387b1147228f400f823724ea4abc13188bd015e02c407082c281330f940e98b670f6208dc0f08cf9019e4e9c684862109f6555439b917f0e92335c21697cf0d962324a9a4095810200ac5b38cbb03a61ec451c8a3d039a007c11b80132612008c33e814704962b74685941f15d900ae00f82370026074c01581b516b6025432f8b590b821b2c1b28092812b2d7c015c0130102007c0e9809505a227fc50180cb005632ac09881d30236197c6544095803e08dc00981d3036a00ac011930919b64ed4033c0ad0d4900ae8fb88c311e6454c45e91bb0a6a1e9431a83cf02aa066c06691d7285e0b7c2c585b128ba20c441287c52a06175c1a286b709ee0a8a009c01f0102004c072823503a6019c19f834706821b2c04a8c7d0056469495b409581ca08d40e987b3012a155c95488bd164650dc8dd80870132335cbb78c4481330be41c0821707190256576809382a63a42033c0e5046a074cb5b886f118a00ac1ca9275112e13bc279852d0c422bb436586a325a900ae07281d3046a1ecc14185568027004c03288911961004e009808100560e3c21b402b803e001c0e9802b071e2d7a015c0c501ca08d43d9802b0ab222f48dd8087059100ae07282352cbe0b14011829b010e03349db883d02f6613a009c091039a004c01581d301ca007c00384f3026a2d8404f8cf48057020400f80e503a608d43d9806716be0d646794013803e0cfc0098df9029e00b401d8db28027007c09e838f012205dc0bd80b51f923d2c095813b002600aa048d6a701c9021e14d82a523ae008a040c2090122020400f86cb01ca0cfc0e984f7072a021c5aa40918102007c003972706ca1b2c1a685c1199d02262e08c44810308240409775003e082436584f703a603940868395010f06c45af4081803e1b2c1a3977501c901ce0e98b47138e270c039401f83a602040448ba5177a007c9848bc3024606d45e983a3010e1b2c003817d0c7e2f345e087290d6e04045e3408990a22ef2043d5eb010303940e4808104122f4cbb78ba511222f22040cbc9177a03940e4812117a65dbc1c78ba480af5a9c072826b00c6008a01bc009003e008c072803701fe4c9c07f823f026602a407281d309de05c408a807101120f1c212863d0192015c4b28b5e80af1ecc9db9469076d00de02b8037003e1b2c072802301022d9c1d68b46810313c41fa81d301ca1ecc10e826924ea14b40f0862128122c8cb9e8961010e315a02bc01f001202a401b802301ca5a9c0e98c7d058a0a6c0634037803e002401181b100062d7c1fa80a905d2074c07287b30d9600dc10e8269143a287c626927503ba03343d9868d2e7a1ba42c585cf276e1c04baa8055040900de162829b018e074a004c01f0046068401b873f0006001c023805701ca27fc5018b55028e32d43978caf033e1b2c004821d03ba027c6584057806e07ec046803700ae13bcafe83672f6e1d3c040841100d902065799245000e1be449d8785073e25b41be843d0975015eafe801f0342008c5b88367038e018a01bc01f0342008c01b808d00ae070405995fd06ce2bcc5b88c0500c75d4446282d280af007c02380372bfa2dc46a8976f1a7100de0728b55197600dcbb78046806f0674032401f8046018c01b81d3177a27fc5018b5504760dc4365930f1976007c02b80470a5a09dc09981bf304900de00c81cf0032018c011803704122f9a01bc1c903421cfc3f787b1132a26443dc800700ae14b40018047028e2f8c5ef80a712da0f945ee8265017e4a9c1f885cd0862544452f849d27561e0200cc063004600640e481a1006e2fa44c8899517ce048c00f804700ae14b42978bdf064e2f8a02bc63512c6020477e401f8a6a007c1cd802e806f00641b78036803f1ec406683a70a6a47dc0178155003e269a01bc7bb00c6068401181c9019a0e9c1e2927b0452011c5f48991132a1ec429a87c923a200bc0aa89a700ae007e45e81ad016202bc070826280330dc403181a100c6007c1bb820106da008c01b801909de25bc0238535005e2de42788b72805f18d4066896302aa3bf493a8613005e22f48dd89d905ba01548f7952f00f500661bb80230c6a018c04880cd04765d4406e80c70032352445e85f523de00bc8dd883729b22762048c0910a122dc2048cb7904022dcc35a836d00460e9c4b7804704621764afe80a116e900de10083771aae35845bd84f1019a08ecbe580dd018e35242c585f50d0a47ba00fc0230c6a080403183a70f62007c69a8d5714da35845388b7b0d6a13c4066823b096603740638019117a0a7401788cd013a0e0c0a887ce803f008c03187b10c6a08041d3801f149a34bc5288b6d1a6613c425980cd0476037435a88bd1a9223343a28080803f008c048808d04020db401b80470266146ca439227003e14b43f08384803f2bcc39087b10c6a007c11d812d16d65fc446283f6803f521c0a287b10c6a007c45e88c9237650b404a80cd01ba031c0aa8387015a093414f8093036e0c7429f8a60812b0b945bc40378f6202341b685350736)))) (q (q (ReplayFast.packedGroup 6 0x54147826b28d6007418b802b084e00bc35d84c502c900be0088015051e09ac0d38259103a238c00e83170056054c5eb804c8057004400a828f04da001c236401d80ba00bc015805d003e00540d183090e2a0072015c05d00ae0c1c01d802a80af00ec02e801f0022005418b941b0cda01a4003806d00ae1434253405796aa074c07287b309de007c17c82511956011c1cb805680db004402e84ef00760c5c3368069003e01b4428941b002a597c28692f70372004c84d406d862e09e400382cd058a0aa44dc84bb0d5601ba034c01f002a28ec48e82e70b461aaca79806f059a32c2014c30107ce00a415984872645017600a8299060e167402e404d990e195456292f70135012608984971e3651aa009c0e51a0e01d459140118022167400a8307060a069c009804900560c7c2634049884e0044009802f860a0c1c015c01525ee2bd473e8fcb216a0fe40b5801e802700442ce8307034e0c1400a834f002600ac14484c6805700547354013884e004400a83050b3a0c1c0d3811f103a238c149806d04c2008c58992f7002a0ba4b688af51cfa42ac09389250dba38ac36b865901b100460088015002647e442883fd00ca00ec18b801f104e08fc42688b10c2d004e008801310a204fc099803b002a0a6414785bf005651fc142806900fe5ad2015c01123f2004c42881a1027e04cc184803b002a000c0118a190056561c85087d505e500ae01d8764802700541478261053200448fc800300460c5c21380df0346004c0d082e90c6a0f440e48bdb17d2163448a91bb10ce4adc2c18751005d004e00a8299062e037c2d0828f0b7e00440268013012a043c162401386660cc420b848b01722caa008c0110026006ea0d801e80270044009816b003600da00ec0150299006e00d803b0612054c38a401b8022005400f816b0346143401b4011802a0a6400d8309084e0044bba801925ee009a008c01500360c2414c842703460a3c2df866d0b420f9c06f802b050a1bdc008801d04aa0abc06b92f102a62f5a015c01500360c2401f82571036239c14c828f0b7e19b42d083e70bda109c0d180df05e20be4015804705d20f442cb8bdb17b21bec30d402b802a006c1848299084e068c147866d0111006e024816b0012012418b801505320a3c2df802b000e0a1400d809c80570c5c09b816b002a0a3c01580072ff20022024c317002a0a6414785bf0102001c024828500360264003809d820e0282024c3170102001c0d38259103a215c1d88015051e0a6418c827108da0124417834900764bdc1d74081862e041c00a8299051e16fc04e82850036020400380a101ae2f5c97840a1858a179c04fc10f064a2bfa04ec317002a0a3c14c802314320bf41388331013a001c0d382591036239c23681a105d2011c2e682451382123c97885ed1c020f3c30d409d8076005414c820915062aa421c8007048a027424882e913823e2c9a2909a813b06640cb4099abd6173401180992a0a027414d95eb0b9a06840c0863523ae46ec477889301b50276a8f81a10302319431a9530813357ac2e68023190e15e42b880990342011c0c083cf01b5026e879892521e902663dc89bc812b0a14192801d2e6102261988273002a126460d802b017a0b2c12280a28103005421a4027804e3d247af81771e6900ae1998416804f3f54b63402183d23fba00ac41f004200540c68129030a04cc0b58027138200240038017059e0ba40518e7b25ee4734835402780420ecc00ac41f002a008400f802706c2012403892f705da001c010803b0856104c34c82e92d6a04448554027a5ee007c0428015004201c4015808105da009c01d847301260ea45eb816702c90206003802100e70c2c02e402ba5ee005400f8021008a00ac03997b30516104c040958701a1020601d801f2f9a11c419a91e921620474255970880e700ec54b81f480574bdc00f8015004200ec038842b08260aec10c88170f8201dc14382ed08fa2f5a013c4a10425005600f80a92c420214010801506160d840c786a502c607540978109020a107c224845b02d21494b96965f004d005600f80a92c420214010803b008a009420f84130056050c00a808e805702a4bfc8472804b02a4b10803b02a63a440d4931713ee0cd481b91e90522050cb1796af013600ac08282c50722009202ed2f705d242e44018b14804301c4039833f152e01741b3836303a60394010806516aa19ccb5b886f0fda470c657402180e601741b3842b067e0084117405d80e62a5c215801f050e0174214841f08260bbc40b87c100ef4bdc040816480bb107c00f842900e610ac177881710460d84143859d2c424bdc209824521621a9405e8c1f00ee017413e810b18a242aa040c4cb215646748304077859e4bdc855951720c101ce20f842900e20f0c21592f72d6a104c30090ab0b3642d2015c5f904e60cac21d402585560afa010c0710786167410d8665005a005c078816b0326107c300825b23ba124a00fc0130102009400f8013005657ac36584f7004201cc0114021802601dc0408007005a0d3416283bf1442050415382e30f0a1f1c01083b88103004caf5801f0d9601dc0158851011101de015801f0026011c040975b00ee32a2040c013069a00ac188801280ef1704365402b8102007c0e6802b012a338c1d181ad0132020401581d3012a) (q (ReplayFast.packedGroup 6 0x23ac2f9807d088a013202dc22f01521c92028c09d002a02a4028803b0616021c03980010dc237ca028c07f0292022404e80a905d2014418386a500f6004407b805a80a3022405482e900e608bc03396b5085201dc015805080cf01fc044807313ea004200ac1b1002900c62098052802b01d4054801506160c14039807b00020f9432e83550111005605482e9013a012403f8015005a10a4042808b0f0e223c043805d0b6200c403983070d4a01ec00880f707ca022402dca0900a3116c03e403181521b8402d865b0cba00f403d89070589005605482e9013a162c0248077006202ac043840f083606cc6028053011216bc1f083f300a20b5443a887f10ee05b432287c10ffa1f14a8480cf0136019c00a409b8062026c0758010815701dc018817507ca02241f0923510fe002c3ed85c480932144024405180ee014c1a58088809301d4b3a81ff015205acb3a86a508ae0b14056835101ca012403881d3006e1da40288b5b168e0e5c008404981520b14b3a816b085e233c01b8051002202e459180ab08cd00d6167803480470124011409f859e027a00cc2cf003100de167803680130b3c00440c18182008a041c08300450006000833c80c3000403040c58556008a061c2cf057102fe16782be817b072c01140b98b8e008a05bc573004502d644280228167288401140b1859e1e6a057d5a1004502ae4978022814f597c01140a38f9a008a050c2b50045027600090108137000472d40998002407204bc26d00450256170802281130004802408780024032040c001204901fe0008fb080fb0004807407b80023ffa03bc0011e7101d6000900080e7000480a406d80023dca034c001209501760008ff680a700048034051854a008a026c001201100fe1758022807b00048054035878e01c40118035048a06c41e94035ac9e2e140ef83cb2296454c46191f68067134c13a85c115cd00ae01a89710e961594a8d402786d20dac00f4015aa12514ca8080cf27ae1fa444d40118002400a006c36106c6007a000c0070002003400a801100760ff417485970056009c05e8001003e005497b96b50e863d344ad802f809e038a013c001001a005401380108057004422b8001002a0034013c03b059a0ff2008c2e9004e4bdc00a803f0002004433f881f23b6007c0b5907f2ab23f2a013c001001a106c026400d801a0684000833f003e2d540b5836b06c601940728673064221bc3f681ab195d0036166800d08ae01ca006c001003e0b341b5835106c60cfc0088015062a003c22b803f05de207c3ec800101ca0b3406282c5003e05ac0e9801523464bdc4338f4d001a46ec043807c801b1a6400080e503a61ecc36583a1002a468c4358867109e00347a58f651ec6004c0158096801b27941d080010d96172ca0a805100a608e49f087cf199606b46224001801a005414c841d00025b92010c98107d20f9405595868003001c01080010066003400a803b0532095c20e881f0fb24bdc1f190f32fde104488f402180665afc40f87d900ba00840068015004e104414c4027801a00cc013402b8be21d1c3504027ad6a1d0cbf78214804300ec000c033001a095c40f87d900560004010805d293e00bc97b911f082244e2010c03d14150006006802b0042009c0198257103e1f648ed800100f5009e01e817321210086015802f004200cc006801504ae207c3ec846525ee009ca4f84111fc9008620e845708a6008202ec00d002a107414c402f801a00544c9402b801a2272010c0211ee1003602e965100d20034019806c801b00ccb5f881d11c60034185802b0b3a00bc224845b00ea200c89b9127056e465203ac01121c644241bd89ec805f00ac006802f031200ec01996bf102e1f04144802b06ce0da42088076805f00cc017844900e900be006802b00665afc40d88e7061600bc01d8445213626a485c874d22ca15942f98253224900be006830b00560d3c1b383690b3a062401740758b3a0034185802b02be0922006c015005600fcb5f881f10fa536c006406da9ba5afa006c00d08b600ac84d806d001a00ac85988d1089242b2006c015005600fcb5f881f10fa165c0068f4b060600542cb80111e6a3d5c79580f72789003697b8075002a00ac01f96bf103e01b40ba8f8d001a426a03ac0750056004418a81891f1a3f2c0ec90b3216212bc05b407580ea0054015803f2d7e207c43e859724c901d69a28f6880db00ac7e54069802a00ac7a6405d8b3a0ba2015c4570b3a00ac185834f06ce0da41178453005f1dc425680da8057115c2ce86ea804310747fa8443004100460088457005e00540158309060e007c7128057800e0b340bf875c8057004420e817900560042026c0150346007a017c01108ae004420e8015053200ae2ce83050dd500a60d083951a71007641c813f0489004600a801d00221674182803f084e5ad412e8af50456124a008c029003e00740088015084e0ff40d18309000e054c236965f0a4605046434029803a0054014859d060a0c1c14481a7098e109c00e4029803a004400a828f04de09ac213802b061219b42d080df03460f9c014903928d60fbc01786bb098a2f8402c402f884e00540c18bd68057001c00e8011002a0a3c137802b0bce00a2015c1a704b22074471801d084e004400a828f04d600acbf2960d009a054c0ca402b8022) (ReplayFast.packedGroup 6 0xf401b80568017000404e8003010e00b403a86e9001600f40128013005e107c209801522e64e84010400b8006000403c802c8007000401d84ef00fe000c19f80288007000400480750122002c001813d104e00ca005c001005e00d40054009803e0006018801100020d9c0b58087002e20e423f828f02a600842f3800902ba025c1ec80e30f2a11ec050803e8063004400083670062005e0468000802b0054bb78016800b00146584009800a002201ec00500c900e6002814e806f001416b4035800a05fa019c005289100c6002835c805f00140234029800a3832012c0052df1008e00283fc80430014579401d800a2f8200dc00516a900660028cba802f00146b04015800a34fa009c00516f100462138005000205ac00480af0a1a142400284ef16e2065401440018026167400b8087002210740078289051a0224039805d00ee5c4c02a887f0fb61714000807e80230014009859d003201cc008830b00fe0c1c1b4834f002e021c174809d0b16561c35480ab01b60a1c2098751002a128c03e4019800a004c1b48017010e16740d0809d067e1b845bc8d3f0b1a5adc4378899000a1b845bc81a105d2248c2aa92a71a8d005e009834f06d2001401d807f09de1674174833f0836022400b8307002201ec07b8a090065005e002841b011210a403b84ef0b3a0ba419f8073005600ca009c075002e006c009800517ae173400c8ab717c1006e21380128033001470081a12f9218cc307401782a6004e03a8005052209840d08013038e38045eb80af0c6a245441e91bb0fda23bc00b8005034218d403186e90ca1005e0028be71c0216340d081c700c605ec8a540138126004c0028541133e024c00b80872e12114c2218457080e008406181d0802f00142a08007133e024c36a82910e320064b8486c50532005c04583090b0e02c425280bb00c100662a08086802702bc00280388017076c03e4005802610ac009801d0bc2002c002801b23f25dd42d0842702a6107405498092bae1a941de82c50f06040c10682110d2e028c915801907ae0f4425e805909da2eea00dc01b0016001400980a9003a47e42f085e730120a3c3b582c508ee5fe418783ab025e027c05b401d806a002a00dc005062d002e005842b0025002e054801b002600140a9841d2ff2109c011801d00161dacb10886305d201dc044808706b6013c23980f90329002e0098023084e02a420e82e900ee0224043807f0b2a2b84005835a803b004c002842701520b1418b801d051e012a00ec005061e02a4bfc8157062e004c21386a5058a006c10f801d01ce007a011c00500e9006e00980051566006c20e80a92ff20ba401d80770112021c071804f06b5006e0b58013000a107405483c30102026421397f9005e1fd2002c00d002610ac05480050026003c20e8001860a0224039800100f601044f04005800a109c00940058026003c20e800501520b140d385e70bc20d3c18a8bab15ea01fc04496b51cc600f2002c013084e007c009800f083a039419f80a906a20c5416286a50536006c002807f05d2021c0448077002201cc4a38713007a4edc011401b89921144026807f05d20224039800107b9004e009801b004a47e200dc037003600c40098365262e0dc47489218806f00c400d80450852004c05483b3003e575cb8a86a5010a058cbfc87850f0603bc097858700d6017c03484b9071500c60128013015200c400d842903ce506c186866d2eea57ac16283bf008600b4227878507562fcc2d38161011d00d6c04801e8063004c01280a90062506c02482c5003600b4042808b061a5fe41108bf3017d006e01282990026009400d4031804a004c05e80b3012a602405489c507da028c00f4025801a004a00bc699013a0224300801f0532163c43b87c52a0200c200ac08700ba01ec0298a110079004e00a80130292005c01d876b004e012438c8025003d005e00a8017009202a4162814900265fe418b830d0b52007c348975d02c602145f980c505f602fa00bc027002500560098015002e0ecc286829900f1005e009850d0bee01e400ac36b0027005404e80370076021c3748013002e0cfc0248261003e0a6403880a90ed658840288df72d5e00f403d80350632461c17a84f519f6210c3e283d50ab500d619f803480a3005419f8017006e007c14c812f02c500de00a8013002e0cfc00f829900e210a419f804904c2027403f80870dd205dc60c8c3b07aa2d0a00bc16b002659d401b4013802a005c009803b01520ba404e80a72c42021c00f86e9015e03045c2854903be01c420f84130112014c12f944700da03a446b88db08921f9c8b388e7009a216498d88ff2609005e009803b002a0cfc0549675016a04a404e80870dd206e40f280a5002d004e00a801300a2007c057819480a302a41748015067e004c024809d00fe029c1f6801f053202bc21481e7170a081c2a480870d2e1aa432381770dd2028c06283cb18320324163839910b9004e05480152cea04f4028805b09de10a405382c5067e06e41668011062e004c041806e80b70054b3a808706a60272028c0152cea04f419f80a926ea079c05386a916460042024c291003d005603a8149002a0124054805100065fe402d803b0ed60c2c6fb80870e06117c035405b80221cfc054869901120ba4300807f00b60c1c03d80f72aa2))) (q (ReplayFast.packedGroup 2 0xefc3c283bd041e1aec04383d90039000e44e801e8003001420e8001000e0ba4001800f011201cc004803d001601dc0158011806a01f2005c42b000900260138003800a0004001842b00450016001800b0012000401e802f01ca006cbb7801901e60012005c0010006002c0138022801700040058a970326) (q (ReplayFast.packedGroup 1 0xd8c0f78018800f0004002800306c647e40178535002100160018007000a021a003c00106e257f41008020800b16ac00040038002003400080030072) (ReplayFast.packedGroup 0 0xc00280070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35653 : (runProg 6 (evenMask 217) (s35653,get4 s35653 0) p35653).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h24 h42 h48 h82 h88 h90 h94 h100 h102 h104
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s35653 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3434,(R (R (R Z7203 u24 24) u82 82) u88 88),(R u1 Z3 1)⟩,⟨(R Z722 u94 94),(R (R Z4190 u20 20) u22 22),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u100 Z1800 100),(R Z4988 u120 120),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2731 113),Z5918,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z175,Z3642,(R (R Z7495 u24 24) u88 88),Z175⟩,⟨Z966,Z4327,Z966,Z966⟩,⟨Z2110,Z5125,Z2110,Z2110⟩,⟨(R Z2986 u42 42),Z6256,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z429,Z3848,(R Z7692 u94 94),Z429⟩,⟨(R u90 Z1268 90),(R (R Z4661 u42 42) u120 120),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u100 Z2276 100),(R (R Z5296 u20 20) u42 42),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3109,Z6588,Z3109,Z3109⟩⟩,⟨⟨Z588,(R Z4046 u72 72),Z588,Z588⟩,⟨Z1465,(R (R Z4806 u42 42) u72 72),Z1465,Z1465⟩,⟨(R u113 Z2535 113),(R (R Z5481 u42 42) u103 103),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z6913 u82 82),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3496,(R Z7233 u82 82),(R u65 Z28 65)⟩,⟨(R u79 Z752 79),(R (R Z4228 u20 20) u42 42),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1858 100),(R Z5034 u103 103),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2788,Z6000,Z2788,Z2788⟩⟩,⟨⟨(R u65 Z227 65),Z3703,(R (R (R Z7517 u24 24) u88 88) u94 94),(R u65 Z227 65)⟩,⟨(R Z1046 u22 22),Z4422,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2167,Z5185,Z2167,Z2167⟩,⟨(R u90 Z3006 90),(R (R Z6361 u24 24) u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z3879,Z7740,(R (R Z483 u26 26) u42 42)⟩,⟨Z1356,(R Z4722 u120 120),Z1356,Z1356⟩,⟨Z2339,(R Z5341 u22 22),Z2339,Z2339⟩,⟨(R u63 Z3128 63),Z6712,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z614,Z4074,Z614,Z614⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z4888 u42 42) u72 72),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2569 113),(R Z5636 u42 42),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3264,(R Z6987 u94 94),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3553,(R Z7264 u82 82),(R u1 Z45 1)⟩,⟨(R u79 Z787 79),(R Z4253 u22 22),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1923 u103 103),(R (R Z5057 u20 20) u22 22),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u127 Z2850 127),(R Z6104 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 Z291 102),Z3760,(R (R Z7537 u24 24) u88 88),(R u102 Z291 102)⟩,⟨Z1112,(R Z4484 u103 103),Z1112,Z1112⟩,⟨Z2183,(R Z5211 u20 20),Z2183,Z2183⟩,⟨(R u127 Z3045 127),(R (R Z6398 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u90 Z505 90),(R Z3962 u120 120),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1400,(R (R Z4748 u72 72) u120 120),Z1400,Z1400⟩,⟨Z2384,(R Z5372 u22 22),Z2384,Z2384⟩,⟨Z3182,(R Z6759 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z656 79),Z4120,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1655 u94 94),(R Z4924 u20 20),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2632 113),(R Z5732 u42 42),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3318,(R Z7049 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3598,(R (R Z7310 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z917,(R Z4295 u22 22),Z917,Z917⟩,⟨(R u102 Z1968 102),(R (R Z5081 u22 22) u42 42),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2929 49),(R Z6184 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z354,Z3800,(R (R Z7566 u24 24) u88 88),Z354⟩,⟨Z1167,(R Z4544 u120 120),Z1167,Z1167⟩,⟨(R Z2214 u47 47),(R Z5256 u20 20),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3085,(R Z6496 u94 94),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z551 79),(R Z4002 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1431 90),(R (R Z4778 u20 20) u72 72),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u49 Z2514 49),(R Z5417 u22 22),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3214,Z6844,Z3214,Z3214⟩⟩,⟨⟨Z693,Z4148,Z693,Z693⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z4946 u22 22),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u100 Z2683 100),(R Z5838 u42 42),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3375,(R Z7123 u94 94),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3456,(R (R (R Z7207 u24 24) u82 82) u88 88),(R u1 Z8 1)⟩,⟨(R u15 Z732 15),(R Z4196 u20 20),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1846 100),(R Z4995 u42 42),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2739 113),Z5954,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u100 Z182 100),Z3651,(R (R (R Z7501 u24 24) u88 88) u94 94),(R u100 Z182 100)⟩,⟨Z1005,(R Z4344 u42 42),Z1005,Z1005⟩,⟨Z2116,(R Z5141 u42 42),Z2116,Z2116⟩,⟨(R (R Z2990 u26 26) u42 42),Z6276,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z441 65),Z3858,(R Z7696 u94 94),(R u65 Z441 65)⟩,⟨(R u90 Z1324 90),(R Z4668 u42 42),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u100 Z2283 100),(R Z5302 u20 20),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3113,Z6612,Z3113,Z3113⟩⟩,⟨⟨Z599,(R Z4053 u20 20),Z599,Z599⟩,⟨Z1490,(R Z4832 u72 72),Z1490,Z1490⟩,⟨(R u113 Z2540 113),(R (R Z5491 u42 42) u120 120),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3251 127),(R (R Z6947 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3503,(R (R Z7238 u82 82) u94 94),(R u65 Z32 65)⟩,⟨Z758,(R (R Z4241 u20 20) u120 120),Z758,Z758⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5040 u42 42),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u102 Z2798 102),(R Z6036 u82 82),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3718,(R (R (R Z7521 u24 24) u88 88) u94 94),(R u65 Z239 65)⟩,⟨Z1053,(R Z4440 u103 103),Z1053,Z1053⟩,⟨Z2171,(R (R Z5195 u20 20) u22 22),Z2171,Z2171⟩,⟨(R u90 Z3010 90),(R (R Z6370 u24 24) u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u90 Z488 90),Z3884,Z7754,(R u90 Z488 90)⟩,⟨Z1369,Z4730,Z1369,Z1369⟩,⟨Z2345,(R Z5351 u22 22),Z2345,Z2345⟩,⟨(R u63 Z3140 63),(R Z6720 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z618,(R Z4092 u103 103),Z618,Z618⟩,⟨(R u127 (R u79 Z1589 79) 127),Z4906,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2593 u82 82),(R Z5650 u120 120),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3268 63),Z6997,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3560,(R Z7282 u82 82),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4262 u22 22),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5062 u20 20),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z2880 u40 40),Z6120,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z300,Z3764,(R (R Z7552 u24 24) u88 88),Z300⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z4502 u120 120),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2188,(R Z5221 u20 20),Z2188,Z2188⟩,⟨(R u127 Z3056 127),Z6420,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z3976 u72 72),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z4752 u22 22) u72 72),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u102 Z2394 102),(R (R Z5397 u22 22) u42 42),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3187,(R (R Z6794 u24 24) u88 88),Z3187,Z3187⟩⟩,⟨⟨(R u79 Z660 79),(R Z4124 u20 20),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4930 u20 20) u42 42),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),(R Z5737 u42 42),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3324,(R (R (R Z7084 u24 24) u88 88) u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3615,(R (R (R Z7400 u24 24) u88 88) u94 94),(R u65 Z128 65)⟩,⟨(R Z941 u20 20),(R Z4306 u22 22),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1990,(R Z5086 u22 22),Z1990,Z1990⟩,⟨(R u113 Z2943 113),(R Z6196 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3814,(R Z7635 u94 94),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1177 u88 88),Z4552,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2238,(R Z5262 u20 20),Z2238,Z2238⟩,⟨Z3091,(R Z6520 u94 94),Z3091,Z3091⟩⟩,⟨⟨Z562,(R (R Z4018 u72 72) u103 103),Z562,Z562⟩,⟨(R u90 Z1435 90),(R (R Z4784 u22 22) u72 72),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2522 49),(R Z5440 u120 120),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3224,(R (R Z6887 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨Z697,(R Z4164 u42 42),Z697,Z697⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z4951 u22 22),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u100 Z2693 100),(R (R Z5844 u42 42) u120 120),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3394,Z7132,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3463,(R (R (R Z7212 u24 24) u82 82) u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z744 79),(R Z4208 u20 20),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5001,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2753,Z5968,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z199 1),Z3666,(R (R Z7507 u24 24) u88 88),(R u1 Z199 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4357 u120 120),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2130,(R Z5170 u103 103),Z2130,Z2130⟩,⟨(R u90 Z2995 90),(R (R Z6296 u24 24) u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z450 65),Z3864,(R Z7708 u94 94),(R u65 Z450 65)⟩,⟨(R (R u90 Z1337 90) u94 94),(R Z4684 u120 120),(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨Z2295,(R Z5312 u20 20),Z2295,Z2295⟩,⟨Z3119,Z6656,Z3119,Z3119⟩⟩,⟨⟨Z604,(R Z4057 u22 22),Z604,Z604⟩,⟨(R Z1496 u94 94),(R Z4848 u72 72),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2545 49),(R Z5506 u120 120),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3255 127),(R (R Z6954 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3519,(R Z7248 u82 82),(R u1 Z37 1)⟩,⟨(R u48 (R u15 Z762 15) 48),(R Z4245 u20 20),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1871,Z5045,Z1871,Z1871⟩,⟨(R u63 Z2811 63),Z6052,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z258,Z3726,(R (R Z7526 u24 24) u88 88),Z258⟩,⟨Z1063,(R Z4458 u120 120),Z1063,Z1063⟩,⟨Z2175,(R (R (R Z5201 u20 20) u22 22) u42 42),Z2175,Z2175⟩,⟨(R u63 Z3019 63),(R (R Z6382 u24 24) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z496,Z3902,Z7761,Z496⟩,⟨Z1381,(R (R Z4735 u22 22) u72 72),Z1381,Z1381⟩,⟨(R u48 Z2352 48),(R (R Z5360 u22 22) u120 120),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3154 127),(R (R Z6734 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4098,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1606,(R Z4914 u42 42),Z1606,Z1606⟩,⟨(R u49 Z2598 49),Z5661,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3578,(R Z7286 u82 82),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4267 u22 22),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1959 102),(R Z5068 u20 20),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6136,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z314 15),Z3771,(R (R Z7558 u24 24) u88 88),(R u15 Z314 15)⟩,⟨Z1141,Z4510,Z1141,Z1141⟩,⟨Z2193,(R Z5241 u20 20),Z2193,Z2193⟩,⟨(R u127 Z3063 127),Z6444,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z3984 u20 20) u72 72),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u90 Z1423 90),(R (R Z4761 u42 42) u72 72),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),(R (R Z5402 u22 22) u42 42),(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,⟨Z3197,(R (R Z6802 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨Z679,Z4129,Z679,Z679⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4935 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2658,(R Z5751 u120 120),Z2658,Z2658⟩,⟨Z3328,(R (R Z7093 u24 24) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z141,Z3619,(R (R Z7406 u24 24) u88 88),Z141⟩,⟨Z951,(R Z4311 u22 22),Z951,Z951⟩,⟨(R (R Z2001 u40 40) u47 47),Z5091,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u113 Z2953 113),(R Z6216 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z406,Z3828,Z7648,Z406⟩,⟨Z1235,(R (R Z4638 u103 103) u120 120),Z1235,Z1235⟩,⟨(R u48 Z2248 48),(R Z5267 u20 20),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3095,Z6548,Z3095,Z3095⟩⟩,⟨⟨Z574,(R Z4026 u72 72),Z574,Z574⟩,⟨Z1439,(R (R (R Z4792 u22 22) u42 42) u72 72),Z1439,Z1439⟩,⟨(R u113 Z2527 113),(R Z5447 u42 42),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3228 u94 94),Z6898,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z708,Z4172,Z708,Z708⟩,⟨Z1765,(R Z4959 u42 42),Z1765,Z1765⟩,⟨(R u49 Z2705 49),(R (R Z5851 u42 42) u120 120),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3403,Z7163,Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,(R Z7222 u82 82),(R u65 Z23 65)⟩,⟨(R u79 Z748 79),(R Z4212 u20 20),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1854 100),Z5010,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2777 u22 22) u38 38),Z5990,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z213 1),Z3686,(R (R Z7511 u24 24) u88 88),(R u1 Z213 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4362,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2135,(R Z5176 u42 42),Z2135,Z2135⟩,⟨Z3002,(R (R Z6354 u24 24) u88 88),Z3002,Z3002⟩⟩,⟨⟨Z460,Z3874,(R Z7727 u94 94),Z460⟩,⟨Z1341,(R Z4698 u120 120),Z1341,Z1341⟩,⟨Z2304,(R (R Z5320 u22 22) u42 42),Z2304,Z2304⟩,⟨Z3123,Z6672,Z3123,Z3123⟩⟩,⟨⟨Z608,Z4062,Z608,Z608⟩,⟨Z1504,(R (R Z4883 u42 42) u72 72),Z1504,Z1504⟩,⟨(R u49 Z2549 49),(R Z5601 u42 42),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3259 127),(R Z6971 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3525,(R Z7255 u82 82),(R u1 Z41 1)⟩,⟨(R u15 Z766 15),(R Z4249 u20 20),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1896 u38 38),Z5050,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2821 63),Z6080,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z281,Z3739,(R (R Z7530 u24 24) u88 88),Z281⟩,⟨Z1071,Z4466,Z1071,Z1071⟩,⟨Z2179,(R (R Z5206 u20 20) u22 22),Z2179,Z2179⟩,⟨(R u63 Z3031 63),(R (R Z6390 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u90 Z501 90),Z3914,Z7766,(R u90 Z501 90)⟩,⟨Z1390,(R Z4740 u72 72),Z1390,Z1390⟩,⟨Z2380,(R (R Z5366 u22 22) u42 42),Z2380,Z2380⟩,⟨(R u127 Z3165 127),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4112 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1630 u24 24),Z4919,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2621 113),Z5696,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3294 127),(R Z7044 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3589,(R Z7291 u82 82),(R u1 Z103 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z4282 u22 22) u103 103),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5073 u22 22),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u49 Z2917 49),(R Z6176 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3794,(R (R Z7562 u24 24) u88 88),(R u15 Z320 15)⟩,⟨(R Z1150 u24 24),Z4530,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2203,(R Z5247 u20 20),Z2203,Z2203⟩,⟨Z3079,Z6464,Z3079,Z3079⟩⟩,⟨⟨(R u79 Z543 79),(R Z3990 u72 72),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1427,(R (R Z4771 u20 20) u72 72),Z1427,Z1427⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),(R (R Z5409 u22 22) u120 120),(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,⟨Z3201,Z6824,Z3201,Z3201⟩⟩,⟨⟨Z689,Z4140,Z689,Z689⟩,⟨Z1712,(R Z4940 u22 22),Z1712,Z1712⟩,⟨(R (R Z2672 u20 20) u36 36),(R (R (R Z5820 u42 42) u103 103) u120 120),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3357,(R Z7118 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3635,Z7449,(R (R Z164 u20 20) u36 36)⟩,⟨Z961,Z4322,Z961,Z961⟩,⟨Z2096,(R Z5099 u120 120),Z2096,Z2096⟩,⟨Z2961,(R (R Z6238 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z415 1),Z3832,Z7679,(R u1 Z415 1)⟩,⟨(R u90 Z1262 90),(R Z4652 u42 42),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2266 u36 36) u42 42),(R (R Z5291 u20 20) u103 103),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3100,Z6568,Z3100,Z3100⟩⟩,⟨⟨Z582,(R (R Z4038 u72 72) u120 120),Z582,Z582⟩,⟨Z1452,(R (R Z4797 u22 22) u72 72),Z1452,Z1452⟩,⟨(R u113 Z2531 113),(R Z5457 u42 42),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3238 63),(R Z6907 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z718 u94 94),Z4184,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1787 u36 36),Z4965,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2717 49),Z5862,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3417,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3437,(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),(R u1 Z4 1)⟩,⟨(R Z723 u94 94),(R (R Z4191 u20 20) u22 22),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u100 Z1801 100),Z4989,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2732 113),Z5922,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u100 Z176 100),Z3645,(R (R Z7496 u24 24) u88 88),(R u100 Z176 100)⟩,⟨Z967,Z4328,Z967,Z967⟩,⟨Z2112,(R Z5131 u42 42),Z2112,Z2112⟩,⟨(R Z2987 u26 26),Z6260,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z434 65),Z3849,(R Z7693 u94 94),(R u65 Z434 65)⟩,⟨Z1287,(R (R Z4662 u42 42) u120 120),Z1287,Z1287⟩,⟨(R u100 Z2277 100),(R (R Z5297 u20 20) u42 42),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3110,Z6596,Z3110,Z3110⟩⟩,⟨⟨Z590,(R Z4048 u72 72),Z590,Z590⟩,⟨Z1467,(R Z4811 u72 72),Z1467,Z1467⟩,⟨(R u113 Z2536 113),(R Z5486 u103 103),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3248 127),(R Z6916 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3498,(R Z7234 u82 82),(R u65 Z29 65)⟩,⟨(R u79 Z753 79),(R Z4232 u20 20),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1859 100),(R Z5036 u42 42),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u102 Z2789 102),Z6008,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3704,(R (R (R Z7518 u24 24) u88 88) u94 94),(R u65 Z232 65)⟩,⟨(R Z1048 u22 22),Z4424,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2168,(R Z5191 u120 120),Z2168,Z2168⟩,⟨(R u90 Z3007 90),(R (R Z6362 u24 24) u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z3880,Z7742,(R (R Z484 u26 26) u42 42)⟩,⟨Z1357,(R Z4724 u120 120),Z1357,Z1357⟩,⟨Z2342,(R (R Z5345 u22 22) u42 42),Z2342,Z2342⟩,⟨(R u63 Z3136 63),Z6713,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z615,Z4076,Z615,Z615⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4892 u72 72),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2572 113),(R Z5637 u42 42),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3265 63),Z6992,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3555,(R Z7266 u82 82),(R u65 Z62 65)⟩,⟨(R u79 Z790 79),(R Z4254 u22 22),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5058 u20 20),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6108,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u102 Z292 102),Z3761,(R (R Z7541 u24 24) u88 88),(R u102 Z292 102)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R Z4488 u42 42),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2184,(R (R Z5215 u20 20) u42 42),Z2184,Z2184⟩,⟨(R u127 Z3049 127),(R (R Z6400 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z507,Z3966,Z507,Z507⟩,⟨Z1401,(R Z4749 u72 72),Z1401,Z1401⟩,⟨(R u102 Z2391 102),(R (R (R Z5390 u22 22) u42 42) u103 103),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3184,(R Z6760 u82 82),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z657 79),(R Z4121 u20 20),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z4925 u20 20),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2633 113),(R Z5733 u42 42),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3319,(R (R Z7068 u24 24) u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3602,(R (R Z7311 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z934,(R Z4296 u22 22),Z934,Z934⟩,⟨(R u102 Z1969 102),(R Z5082 u22 22),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u49 Z2930 49),(R Z6188 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z364,Z3808,(R Z7578 u94 94),Z364⟩,⟨Z1168,Z4546,Z1168,Z1168⟩,⟨Z2230,(R Z5257 u20 20),Z2230,Z2230⟩,⟨Z3086,(R Z6497 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z555 79),(R Z4004 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1432 90),(R (R (R Z4781 u20 20) u72 72) u120 120),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u49 Z2515 49),Z5431,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3215,Z6845,Z3215,Z3215⟩⟩,⟨⟨Z694,(R Z4158 u103 103),Z694,Z694⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z4947 u22 22),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u100 Z2687 100),(R (R Z5840 u42 42) u120 120),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3378,(R Z7124 u94 94),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3458,(R (R (R Z7209 u24 24) u82 82) u88 88),(R u1 Z9 1)⟩,⟨(R (R u15 Z741 15) u47 47),(R Z4202 u20 20),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u100 Z1847 100),Z4996,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2744 113),Z5960,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3661,(R (R Z7502 u24 24) u88 88),(R u100 Z183 100)⟩,⟨Z1006,Z4348,Z1006,Z1006⟩,⟨Z2121,(R Z5145 u120 120),Z2121,Z2121⟩,⟨(R (R Z2991 u26 26) u42 42),Z6280,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z446 65),Z3860,(R Z7697 u94 94),(R u65 Z446 65)⟩,⟨(R u90 Z1330 90),(R Z4672 u42 42),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2284,(R Z5306 u20 20),Z2284,Z2284⟩,⟨Z3115,Z6616,Z3115,Z3115⟩⟩,⟨⟨Z600,(R Z4054 u20 20),Z600,Z600⟩,⟨Z1491,(R Z4836 u72 72),Z1491,Z1491⟩,⟨(R u49 Z2542 49),(R Z5492 u42 42),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3252 127),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3505,(R (R Z7243 u82 82) u94 94),(R u65 Z34 65)⟩,⟨(R u15 Z759 15),(R (R Z4242 u20 20) u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5041 u42 42),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u102 Z2799 102),Z6040,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z244,Z3719,(R (R Z7522 u24 24) u88 88),Z244⟩,⟨Z1057,(R Z4444 u42 42),Z1057,Z1057⟩,⟨Z2172,(R (R Z5196 u20 20) u22 22),Z2172,Z2172⟩,⟨(R u90 Z3011 90),(R (R Z6372 u24 24) u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u90 Z491 90),Z3885,Z7758,(R u90 Z491 90)⟩,⟨Z1370,Z4732,Z1370,Z1370⟩,⟨Z2347,(R Z5352 u22 22),Z2347,Z2347⟩,⟨(R u127 Z3151 127),Z6721,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4093 u42 42),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z4908,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2594,Z5652,Z2594,Z2594⟩,⟨(R u63 Z3269 63),Z6998,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3561,(R Z7283 u82 82),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4264 u22 22),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1956 102),(R (R Z5065 u20 20) u103 103),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2881 u24 24),(R Z6125 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z305 15),Z3765,(R (R Z7553 u24 24) u88 88),(R u15 Z305 15)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z4504 u120 120),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2189,(R Z5235 u20 20),Z2189,Z2189⟩,⟨(R u127 Z3057 127),Z6428,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z3978 u72 72),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z4753 u72 72),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R Z2397 u112 112),(R (R Z5398 u22 22) u42 42),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3194,(R (R (R Z6795 u24 24) u88 88) u94 94),Z3194,Z3194⟩⟩,⟨⟨Z669,(R Z4125 u22 22),Z669,Z669⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4931 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2645,Z5741,Z2645,Z2645⟩,⟨Z3325,(R (R Z7085 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3616,(R (R Z7401 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z948,(R Z4308 u22 22),Z948,Z948⟩,⟨Z1996,(R Z5087 u22 22),Z1996,Z1996⟩,⟨(R u113 Z2946 113),(R Z6200 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3816,(R Z7637 u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1179 u88 88),(R (R Z4624 u42 42) u103 103),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2240,(R Z5263 u20 20),Z2240,Z2240⟩,⟨Z3092,Z6536,Z3092,Z3092⟩⟩,⟨⟨Z565,(R (R Z4020 u72 72) u103 103),Z565,Z565⟩,⟨(R u90 Z1436 90),(R (R Z4786 u22 22) u72 72),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2524 49),Z5441,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3225 u94 94),Z6889,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z702,Z4166,Z702,Z702⟩,⟨(R u100 Z1754 100),Z4953,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2695 u120 120),(R Z5845 u42 42),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3395,Z7133,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3465,(R (R (R Z7213 u24 24) u82 82) u88 88),(R u65 Z20 65)⟩,⟨(R u79 Z745 79),(R Z4209 u20 20),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5005 u42 42),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2755,(R (R Z5974 u24 24) u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z200 1),Z3668,(R (R Z7508 u24 24) u88 88),(R u1 Z200 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4358 u120 120),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2131,(R Z5172 u42 42),Z2131,Z2131⟩,⟨Z2997,Z6312,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z452 65),Z3866,(R Z7719 u94 94),(R u65 Z452 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z4686,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2300,(R Z5314 u22 22),Z2300,Z2300⟩,⟨Z3120,Z6660,Z3120,Z3120⟩⟩,⟨⟨Z605,(R Z4058 u22 22),Z605,Z605⟩,⟨(R Z1497 u94 94),(R (R Z4852 u42 42) u72 72),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2546 49),Z5508,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3256 127),(R (R Z6955 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3521,(R Z7251 u82 82),(R u1 Z38 1)⟩,⟨(R u15 Z763 15),(R Z4246 u20 20),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1885,Z5046,Z1885,Z1885⟩,⟨(R u63 Z2814 63),Z6064,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z269 u38 38),Z3729,(R (R Z7527 u24 24) u88 88),(R Z269 u38 38)⟩,⟨Z1064,(R Z4460 u120 120),Z1064,Z1064⟩,⟨Z2176,(R (R Z5202 u20 20) u22 22),Z2176,Z2176⟩,⟨(R u63 Z3023 63),(R (R Z6384 u24 24) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u90 Z497 90),(R Z3906 u20 20),Z7762,(R u90 Z497 90)⟩,⟨Z1382,(R Z4736 u72 72),Z1382,Z1382⟩,⟨Z2358,(R Z5361 u22 22),Z2358,Z2358⟩,⟨(R u127 Z3162 127),(R Z6737 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4100,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1627 u24 24),Z4915,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2606 49),(R Z5687 u42 42),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u63 Z3273 63),(R Z7041 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3579,(R Z7287 u82 82),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4268 u22 22),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R Z5070 u20 20) u120 120),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6148,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z315 15),Z3773,(R (R Z7559 u24 24) u88 88),(R u15 Z315 15)⟩,⟨Z1142,Z4512,Z1142,Z1142⟩,⟨Z2197,(R (R Z5244 u20 20) u120 120),Z2197,Z2197⟩,⟨Z3068,Z6448,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z3986 u22 22) u72 72),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u90 Z1424 90),(R Z4767 u72 72),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),(R (R Z5405 u22 22) u120 120),(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,⟨Z3198,(R (R Z6804 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨Z680,Z4130,Z680,Z680⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4936 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2668 u36 36),Z5752,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3351,(R Z7107 u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z146,Z3620,(R (R Z7407 u24 24) u88 88),Z146⟩,⟨Z952,(R Z4312 u22 22),Z952,Z952⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5094 u103 103),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u113 Z2955 113),(R Z6220 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3829,Z7650,(R u1 Z408 1)⟩,⟨Z1254,(R (R Z4640 u103 103) u120 120),Z1254,Z1254⟩,⟨(R u48 Z2249 48),(R (R (R Z5285 u20 20) u42 42) u103 103),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3096,Z6552,Z3096,Z3096⟩⟩,⟨⟨Z579,(R Z4028 u72 72),Z579,Z579⟩,⟨Z1440,(R (R Z4793 u22 22) u72 72),Z1440,Z1440⟩,⟨(R u113 Z2528 113),(R Z5451 u120 120),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R Z3229 u94 94),(R (R (R Z6903 u24 24) u82 82) u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z710,(R Z4178 u120 120),Z710,Z710⟩,⟨Z1782,Z4960,Z1782,Z1782⟩,⟨(R u49 Z2706 49),(R Z5852 u42 42),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3412,Z7165,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3491,(R (R Z7227 u82 82) u94 94),(R u65 Z24 65)⟩,⟨(R u79 Z749 79),(R (R Z4224 u20 20) u103 103),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5011,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R (R Z2778 u22 22) u38 38),Z5992,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z221 65),Z3688,(R (R (R Z7512 u24 24) u88 88) u94 94),(R u65 Z221 65)⟩,⟨Z1023,Z4364,Z1023,Z1023⟩,⟨Z2163,(R Z5177 u42 42),Z2163,Z2163⟩,⟨Z3003,(R (R Z6356 u24 24) u88 88),Z3003,Z3003⟩⟩,⟨⟨Z470,Z3875,Z7733,Z470⟩,⟨Z1343,(R Z4700 u120 120),Z1343,Z1343⟩,⟨Z2313,(R (R Z5324 u22 22) u120 120),Z2313,Z2313⟩,⟨Z3124,Z6676,Z3124,Z3124⟩⟩,⟨⟨Z611,Z4064,Z611,Z611⟩,⟨Z1510,(R (R Z4884 u42 42) u72 72),Z1510,Z1510⟩,⟨(R u49 Z2550 49),(R Z5605 u120 120),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3260 127),Z6972,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3536,(R Z7256 u82 82),(R u1 Z42 1)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z4250 u20 20),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1897,(R Z5054 u120 120),Z1897,Z1897⟩,⟨(R u63 Z2824 63),Z6084,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u102 Z282 102),Z3756,(R (R Z7533 u24 24) u88 88),(R u102 Z282 102)⟩,⟨Z1072,Z4468,Z1072,Z1072⟩,⟨Z2180,(R (R Z5207 u20 20) u22 22),Z2180,Z2180⟩,⟨(R u63 Z3036 63),(R (R Z6392 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u90 Z502 90),Z3930,Z7768,(R u90 Z502 90)⟩,⟨Z1392,(R (R Z4744 u42 42) u72 72),Z1392,Z1392⟩,⟨Z2381,(R Z5367 u22 22),Z2381,Z2381⟩,⟨(R u127 Z3166 127),(R Z6752 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4114,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1631 u24 24),Z4920,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2622 113),(R Z5706 u120 120),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3297 127),(R Z7045 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3591,(R Z7292 u82 82),(R u1 Z104 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4284 u22 22) u103 103),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5075 u22 22),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u49 Z2920 49),(R (R (R Z6177 u24 24) u82 82) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3795,(R (R Z7563 u24 24) u88 88),(R u79 Z340 79)⟩,⟨(R Z1151 u24 24),Z4532,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2204,(R (R Z5250 u20 20) u103 103),Z2204,Z2204⟩,⟨Z3080,Z6473,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z544 79),(R Z3992 u72 72),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1428,(R (R Z4772 u20 20) u72 72),Z1428,Z1428⟩,⟨(R u49 Z2509 49),(R Z5411 u22 22),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3203,(R Z6829 u94 94),Z3203,Z3203⟩⟩,⟨⟨Z690,Z4142,Z690,Z690⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z4941 u22 22),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R (R Z2673 u20 20) u36 36),(R (R Z5821 u42 42) u103 103),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3359,(R Z7119 u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3637,(R (R Z7489 u24 24) u88 88),(R (R Z165 u20 20) u36 36)⟩,⟨Z962,Z4324,Z962,Z962⟩,⟨Z2099,Z5100,Z2099,Z2099⟩,⟨Z2965,(R (R Z6240 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z421 1),Z3842,Z7680,(R u1 Z421 1)⟩,⟨(R u90 Z1264 90),(R Z4653 u42 42),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u100 Z2270 100),(R (R Z5292 u20 20) u42 42),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3101,Z6572,Z3101,Z3101⟩⟩,⟨⟨Z585,(R (R Z4040 u72 72) u120 120),Z585,Z585⟩,⟨Z1456,(R (R Z4798 u22 22) u72 72),Z1456,Z1456⟩,⟨(R u113 Z2532 113),(R Z5461 u120 120),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3240 63),(R Z6908 u82 82),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z719,Z4186,Z719,Z719⟩,⟨(R Z1788 u36 36),Z4979,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2719 49),Z5868,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3418,(R Z7197 u82 82),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3451,(R (R (R Z7205 u24 24) u82 82) u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z726 15),(R (R Z4192 u20 20) u22 22),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1817 u103 103),Z4990,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2733 113),Z5934,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3647,(R (R Z7497 u24 24) u88 88),(R u100 Z177 100)⟩,⟨Z969,(R Z4340 u103 103),Z969,Z969⟩,⟨Z2113,(R Z5135 u120 120),Z2113,Z2113⟩,⟨(R (R Z2988 u26 26) u42 42),Z6264,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z437 65),Z3854,(R Z7694 u94 94),(R u65 Z437 65)⟩,⟨(R u90 Z1317 90),(R (R Z4663 u42 42) u120 120),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2278,(R (R Z5300 u20 20) u120 120),Z2278,Z2278⟩,⟨Z3111,Z6600,Z3111,Z3111⟩⟩,⟨⟨Z593,Z4050,Z593,Z593⟩,⟨Z1470,(R Z4827 u72 72),Z1470,Z1470⟩,⟨(R u113 Z2537 113),(R Z5488 u42 42),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3249 127),(R (R Z6932 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3500,(R Z7236 u82 82),(R u65 Z30 65)⟩,⟨(R u79 Z755 79),(R Z4234 u20 20),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1860 100),(R Z5037 u42 42),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u102 Z2796 102),Z6016,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3706,(R (R (R Z7519 u24 24) u88 88) u94 94),(R u65 Z237 65)⟩,⟨Z1051,Z4426,Z1051,Z1051⟩,⟨Z2169,Z5192,Z2169,Z2169⟩,⟨Z3008,(R (R Z6364 u24 24) u88 88),Z3008,Z3008⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z3881,Z7743,(R (R Z485 u26 26) u42 42)⟩,⟨Z1364,(R Z4726 u120 120),Z1364,Z1364⟩,⟨Z2343,(R (R Z5349 u22 22) u120 120),Z2343,Z2343⟩,⟨(R u63 Z3137 63),(R Z6714 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z616,Z4078,Z616,Z616⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4904 u20 20),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2573 113),Z5641,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3266 63),Z6995,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3557,(R Z7267 u82 82),(R u65 Z63 65)⟩,⟨(R (R Z810 u72 72) u112 112),(R Z4255 u22 22),(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5060 u20 20),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2860,(R (R Z6114 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u102 Z293 102),Z3762,(R (R Z7544 u24 24) u88 88),(R u102 Z293 102)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),Z4492,(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2186,(R Z5217 u20 20),Z2186,Z2186⟩,⟨(R u127 Z3050 127),Z6412,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z512,Z3970,Z512,Z512⟩,⟨Z1404,(R Z4750 u72 72),Z1404,Z1404⟩,⟨(R u102 Z2392 102),(R (R (R Z5394 u22 22) u103 103) u120 120),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3185,(R (R Z6779 u24 24) u88 88),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z658 79),(R Z4122 u20 20),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1657 u88 88),(R Z4926 u20 20),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2634 113),(R (R Z5735 u42 42) u120 120),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3320,(R (R Z7082 u24 24) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,(R (R Z7315 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z935,(R (R Z4301 u22 22) u120 120),Z935,Z935⟩,⟨(R u102 Z1975 102),(R Z5083 u22 22),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2932 49),(R (R Z6190 u82 82) u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z374 u24 24),Z3810,Z7592,(R Z374 u24 24)⟩,⟨Z1171,Z4548,Z1171,Z1171⟩,⟨Z2236,(R (R Z5260 u20 20) u103 103),Z2236,Z2236⟩,⟨Z3087,(R Z6500 u94 94),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z556 79),(R Z4006 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1433 90),(R (R Z4782 u20 20) u72 72),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2518 49),Z5432,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3217,Z6846,Z3217,Z3217⟩⟩,⟨⟨Z695,(R Z4160 u103 103),Z695,Z695⟩,⟨(R u102 (R u100 Z1749 100) 102),(R (R Z4949 u22 22) u120 120),(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨Z2688,(R Z5841 u42 42),Z2688,Z2688⟩,⟨Z3380,Z7128,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3460,(R (R (R Z7210 u24 24) u82 82) u88 88),(R u1 Z12 1)⟩,⟨(R u79 Z742 79),(R Z4204 u20 20),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1848 100),(R Z4999 u120 120),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2745 113),(R Z5962 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3663,(R (R Z7503 u24 24) u88 88),(R u100 Z187 100)⟩,⟨Z1016,Z4350,Z1016,Z1016⟩,⟨Z2122,Z5146,Z2122,Z2122⟩,⟨Z2992,Z6292,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z447 65),Z3861,(R Z7704 u94 94),(R u65 Z447 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),Z4676,(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R u100 Z2288 100),(R (R Z5310 u20 20) u120 120),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3117,Z6624,Z3117,Z3117⟩⟩,⟨⟨Z602,(R Z4055 u20 20),Z602,Z602⟩,⟨(R Z1494 u94 94),(R Z4838 u72 72),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2543 49),(R Z5493 u42 42),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3253 127),(R (R Z6949 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z35,Z3506,(R (R Z7244 u82 82) u94 94),Z35⟩,⟨(R u15 Z760 15),(R (R Z4243 u20 20) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1864 100),Z5042,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R Z2801 u120 120),(R (R Z6046 u24 24) u88 88),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z247,Z3721,(R (R Z7523 u24 24) u88 88),Z247⟩,⟨Z1058,Z4448,Z1058,Z1058⟩,⟨Z2173,(R (R Z5197 u20 20) u22 22),Z2173,Z2173⟩,⟨Z3012,(R (R Z6378 u24 24) u88 88),Z3012,Z3012⟩⟩,⟨⟨Z492,Z3886,Z7759,Z492⟩,⟨Z1375,(R Z4733 u72 72),Z1375,Z1375⟩,⟨Z2348,(R (R Z5356 u22 22) u42 42),Z2348,Z2348⟩,⟨(R u127 Z3152 127),Z6727,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4095 u42 42),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z4909,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2595 49),(R Z5656 u42 42),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7000,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3572,(R Z7284 u82 82),(R Z87 u82 82)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4265 u22 22),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1957 102),(R (R Z5066 u20 20) u42 42),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6128 u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z308 15),Z3767,(R (R Z7555 u24 24) u88 88),(R u15 Z308 15)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),Z4506,(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨Z2191,(R Z5236 u20 20),Z2191,Z2191⟩,⟨(R u127 Z3061 127),Z6432,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z3980 u72 72),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1421 90),(R Z4756 u72 72),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z5400 u22 22) u42 42) u120 120),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3195,(R (R Z6796 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z671,(R Z4126 u22 22),Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4932 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2647,Z5745,Z2647,Z2647⟩,⟨Z3326,(R (R Z7090 u24 24) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3617,(R (R Z7403 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z949,(R Z4309 u22 22),Z949,Z949⟩,⟨(R (R Z1998 u40 40) u47 47),Z5089,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u113 Z2947 113),(R Z6204 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3823,(R Z7639 u94 94),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1180 u88 88),(R Z4628 u103 103),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2241,(R (R Z5265 u20 20) u120 120),Z2241,Z2241⟩,⟨Z3093,Z6540,Z3093,Z3093⟩⟩,⟨⟨Z567,(R (R Z4022 u42 42) u72 72),Z567,Z567⟩,⟨Z1437,(R (R Z4787 u22 22) u72 72),Z1437,Z1437⟩,⟨(R u113 Z2525 113),Z5442,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3226 u94 94),Z6891,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z704,Z4168,Z704,Z704⟩,⟨(R u102 Z1755 102),Z4954,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2700,(R Z5846 u42 42),Z2700,Z2700⟩,⟨Z3397,Z7134,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3467,(R (R (R Z7214 u24 24) u82 82) u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z746 79),(R Z4210 u20 20),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1852 100),Z5006,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2764,(R (R Z5976 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z201 1),Z3680,(R (R Z7509 u24 24) u88 88),(R u1 Z201 1)⟩,⟨(R Z1020 u82 82),(R Z4359 u120 120),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2133,(R Z5173 u42 42),Z2133,Z2133⟩,⟨(R u90 Z2998 90),(R (R Z6350 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z455,Z3868,(R Z7721 u94 94),Z455⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),Z4688,(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨Z2302,(R Z5315 u22 22),Z2302,Z2302⟩,⟨Z3121,Z6668,Z3121,Z3121⟩⟩,⟨⟨Z606,(R Z4059 u22 22),Z606,Z606⟩,⟨Z1499,(R Z4857 u72 72),Z1499,Z1499⟩,⟨(R u49 Z2547 49),Z5587,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3257 127),(R (R Z6957 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3522,(R Z7252 u82 82),(R u1 Z39 1)⟩,⟨(R u15 Z764 15),(R Z4247 u20 20),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1891,(R Z5048 u120 120),Z1891,Z1891⟩,⟨(R u63 Z2815 63),Z6068,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3733,(R (R Z7528 u24 24) u88 88),(R (R Z270 u22 22) u38 38)⟩,⟨Z1065,Z4462,Z1065,Z1065⟩,⟨Z2177,(R (R Z5203 u20 20) u22 22),Z2177,Z2177⟩,⟨(R u63 Z3024 63),(R (R Z6386 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z498,(R Z3907 u20 20),Z7763,Z498⟩,⟨Z1388,(R Z4738 u72 72),Z1388,Z1388⟩,⟨(R u48 Z2364 48),(R Z5362 u22 22),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3163 127),Z6738,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4104,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1628 u24 24),Z4916,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2608 49),(R (R Z5690 u42 42) u120 120),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z7042 u82 82) u94 94),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3582,(R Z7289 u82 82),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4270 u22 22),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5071 u20 20),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2912,Z6168,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z317 15),Z3774,(R (R Z7560 u24 24) u88 88),(R u15 Z317 15)⟩,⟨Z1145,(R Z4524 u103 103),Z1145,Z1145⟩,⟨Z2198,(R Z5245 u20 20),Z2198,Z2198⟩,⟨Z3071,Z6456,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z3987 u22 22) u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1425,(R (R (R Z4768 u20 20) u22 22) u72 72),Z1425,Z1425⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z5406 u22 22),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3199,(R (R Z6805 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨Z686,Z4132,Z686,Z686⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4937 u22 22),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z5817 u42 42) u103 103),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3352,Z7108,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z152,Z3632,(R (R Z7409 u24 24) u88 88),Z152⟩,⟨Z953,Z4318,Z953,Z953⟩,⟨Z2083,(R Z5095 u42 42),Z2083,Z2083⟩,⟨(R u113 Z2956 113),(R Z6228 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3830,Z7651,(R u1 Z411 1)⟩,⟨(R Z1259 u26 26),(R Z4644 u103 103),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2252,(R (R Z5286 u20 20) u103 103),Z2252,Z2252⟩,⟨Z3097,Z6556,Z3097,Z3097⟩⟩,⟨⟨Z580,(R Z4030 u72 72),Z580,Z580⟩,⟨Z1445,(R (R Z4794 u22 22) u72 72),Z1445,Z1445⟩,⟨(R u113 Z2529 113),Z5452,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3233 63),(R Z6905 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z712,(R Z4180 u120 120),Z712,Z712⟩,⟨Z1783,(R Z4963 u120 120),Z1783,Z1783⟩,⟨(R u49 Z2707 49),Z5855,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3413,Z7167,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3493,(R Z7228 u82 82),(R u65 Z25 65)⟩,⟨(R u79 Z750 79),(R (R Z4225 u20 20) u42 42),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R Z5029 u42 42) u103 103),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R (R Z2779 u22 22) u38 38),Z5994,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z225 65),Z3697,(R (R (R Z7513 u24 24) u88 88) u94 94),(R u65 Z225 65)⟩,⟨Z1037,Z4366,Z1037,Z1037⟩,⟨Z2165,Z5178,Z2165,Z2165⟩,⟨(R u90 Z3004 90),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z480 u26 26),Z3876,Z7735,(R Z480 u26 26)⟩,⟨Z1344,Z4704,Z1344,Z1344⟩,⟨(R Z2318 u47 47),(R Z5325 u22 22),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3125 63),Z6684,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z612,Z4070,Z612,Z612⟩,⟨Z1516,(R (R (R Z4886 u42 42) u72 72) u120 120),Z1516,Z1516⟩,⟨(R u49 Z2551 49),Z5607,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3261 127),Z6978,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3542,(R Z7257 u82 82),(R u1 Z43 1)⟩,⟨(R u48 (R u15 Z768 15) 48),(R Z4251 u20 20),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u102 Z1905 102),(R Z5055 u120 120),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2826 63),Z6088,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 Z283 102),Z3758,(R (R Z7534 u24 24) u88 88),(R u102 Z283 102)⟩,⟨Z1074,Z4470,Z1074,Z1074⟩,⟨Z2181,(R Z5209 u20 20),Z2181,Z2181⟩,⟨(R u63 Z3037 63),(R (R Z6394 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z503,Z3950,Z503,Z503⟩,⟨Z1393,(R Z4745 u72 72),Z1393,Z1393⟩,⟨(R u102 Z2382 102),(R (R Z5370 u22 22) u120 120),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3175,(R (R Z6753 u82 82) u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z647 79),Z4116,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R Z4921 u20 20) u22 22),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2623 113),Z5707,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R (R Z3316 u112 112) u120 120),(R Z7047 u82 82),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3595,(R (R Z7308 u24 24) u88 88),(R u65 Z115 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4288 u22 22) u42 42),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5077 u22 22),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u49 Z2921 49),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3797,(R (R Z7564 u24 24) u88 88),(R u79 Z343 79)⟩,⟨(R Z1153 u24 24),Z4536,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2205,(R (R Z5251 u20 20) u42 42),Z2205,Z2205⟩,⟨Z3082,Z6476,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z545 79),(R Z3998 u72 72),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1429,(R (R Z4773 u20 20) u72 72),Z1429,Z1429⟩,⟨(R u49 Z2510 49),(R (R Z5415 u22 22) u120 120),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3208,(R Z6835 u94 94),Z3208,Z3208⟩⟩,⟨⟨Z691,Z4144,Z691,Z691⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z4944 u22 22) u103 103),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u100 Z2681 100),(R (R Z5822 u42 42) u103 103),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3372,(R Z7120 u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3639,(R (R (R Z7490 u24 24) u88 88) u94 94),(R (R Z166 u20 20) u36 36)⟩,⟨Z964,Z4325,Z964,Z964⟩,⟨(R Z2107 u42 42),Z5116,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2966,Z6244,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z424 1),Z3843,(R Z7688 u94 94),(R u1 Z424 1)⟩,⟨(R u90 Z1265 90),(R Z4654 u42 42),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2271,(R (R Z5293 u20 20) u42 42),Z2271,Z2271⟩,⟨Z3106,Z6580,Z3106,Z3106⟩⟩,⟨⟨Z586,(R Z4042 u72 72),Z586,Z586⟩,⟨Z1457,(R Z4800 u72 72),Z1457,Z1457⟩,⟨(R u113 Z2533 113),Z5462,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3241 63),(R Z6911 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z720 u94 94),Z4188,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1789 u36 36),(R Z4984 u42 42),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2724,(R Z5872 u120 120),Z2724,Z2724⟩,⟨Z3420,(R Z7198 u82 82),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3452,(R (R (R Z7206 u24 24) u82 82) u88 88),(R u1 Z6 1)⟩,⟨(R u15 Z728 15),(R Z4194 u20 20),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z4991,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u113 Z2738 113),Z5950,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z181,Z3649,(R (R Z7499 u24 24) u88 88),Z181⟩,⟨Z1004,(R Z4342 u42 42),Z1004,Z1004⟩,⟨Z2115,Z5136,Z2115,Z2115⟩,⟨(R (R Z2989 u26 26) u42 42),Z6272,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z440 65),Z3855,(R Z7695 u94 94),(R u65 Z440 65)⟩,⟨(R u90 Z1318 90),(R (R Z4664 u42 42) u120 120),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u100 Z2282 100),(R Z5301 u20 20),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3112,Z6608,Z3112,Z3112⟩⟩,⟨⟨Z595,Z4052,Z595,Z595⟩,⟨Z1471,(R (R Z4831 u42 42) u72 72),Z1471,Z1471⟩,⟨(R u113 Z2538 113),(R Z5489 u42 42),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3250 127),(R (R Z6946 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3501,(R Z7237 u82 82),(R u65 Z31 65)⟩,⟨(R u79 Z757 79),(R Z4236 u20 20),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R (R Z5039 u42 42) u120 120),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨Z2797,Z6028,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z238 65),Z3716,(R (R (R Z7520 u24 24) u88 88) u94 94),(R u65 Z238 65)⟩,⟨Z1052,Z4428,Z1052,Z1052⟩,⟨Z2170,(R (R Z5193 u20 20) u22 22),Z2170,Z2170⟩,⟨(R u90 Z3009 90),(R (R Z6368 u24 24) u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z486,Z3883,Z7747,Z486⟩,⟨Z1366,(R Z4728 u120 120),Z1366,Z1366⟩,⟨Z2344,(R Z5350 u22 22),Z2344,Z2344⟩,⟨(R u63 Z3138 63),(R (R Z6717 u24 24) u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z617,Z4080,Z617,Z617⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4905 u22 22),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2575 113),Z5645,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z6996,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3559,(R Z7278 u82 82),(R u65 Z65 65)⟩,⟨Z811,(R Z4256 u22 22),Z811,Z811⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5061 u20 20),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2870,(R (R Z6116 u24 24) u88 88),Z2870,Z2870⟩⟩,⟨⟨(R Z294 u72 72),Z3763,(R (R Z7545 u24 24) u88 88),(R Z294 u72 72)⟩,⟨(R (R Z1125 u82 82) u88 88),Z4496,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2187,(R Z5220 u20 20),Z2187,Z2187⟩,⟨(R u127 Z3051 127),Z6416,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z3974 u72 72),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1413,(R (R Z4751 u20 20) u72 72),Z1413,Z1413⟩,⟨Z2393,(R (R Z5395 u22 22) u103 103),Z2393,Z2393⟩,⟨Z3186,(R (R Z6793 u24 24) u88 88),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z659 79),(R Z4123 u20 20),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1659,(R (R Z4929 u20 20) u103 103),Z1659,Z1659⟩,⟨(R u113 Z2635 113),(R Z5736 u42 42),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3323,(R (R Z7083 u24 24) u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,(R (R Z7399 u24 24) u88 88),(R u65 Z127 65)⟩,⟨(R Z940 u20 20),(R (R Z4302 u22 22) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1989,(R (R Z5085 u22 22) u120 120),Z1989,Z1989⟩,⟨(R u113 Z2940 113),(R (R Z6192 u82 82) u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3813,(R Z7633 u94 94),(R Z375 u40 40)⟩,⟨(R Z1176 u88 88),Z4550,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2237,(R (R Z5261 u20 20) u42 42),Z2237,Z2237⟩,⟨Z3088,(R Z6512 u94 94),Z3088,Z3088⟩⟩,⟨⟨(R u79 Z557 79),(R Z4008 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1434 90),(R (R Z4783 u20 20) u72 72),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u49 Z2520 49),(R Z5436 u42 42),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3220,(R Z6884 u82 82),Z3220,Z3220⟩⟩,⟨⟨Z696,(R Z4162 u42 42),Z696,Z696⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z4950 u22 22),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u100 Z2689 100),(R Z5842 u42 42),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3392,Z7131,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3462,(R (R (R Z7211 u24 24) u82 82) u88 88),(R u1 Z18 1)⟩,⟨(R u79 Z743 79),(R Z4206 u20 20),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5000,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2750,(R Z5964 u82 82),Z2750,Z2750⟩⟩,⟨⟨(R Z188 u72 72),Z3665,(R (R Z7504 u24 24) u88 88),(R Z188 u72 72)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4352,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2125,(R (R Z5165 u42 42) u103 103),Z2125,Z2125⟩,⟨Z2994,(R (R Z6294 u24 24) u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z449 65),Z3863,(R Z7706 u94 94),(R u65 Z449 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R Z4682 u120 120),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨(R Z2291 u112 112),(R (R Z5311 u20 20) u120 120),(R Z2291 u112 112),(R Z2291 u112 112)⟩,⟨Z3118,Z6628,Z3118,Z3118⟩⟩,⟨⟨Z603,(R Z4056 u20 20),Z603,Z603⟩,⟨(R Z1495 u94 94),(R (R Z4842 u42 42) u72 72),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2544 49),Z5497,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3254 127),(R (R Z6950 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3517,(R (R Z7245 u82 82) u94 94),(R u1 Z36 1)⟩,⟨(R u15 Z761 15),(R (R Z4244 u20 20) u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1868 100),(R Z5044 u120 120),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2806,(R (R Z6048 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨Z249,Z3724,(R (R Z7525 u24 24) u88 88),Z249⟩,⟨Z1059,Z4452,Z1059,Z1059⟩,⟨Z2174,(R (R (R Z5200 u20 20) u22 22) u103 103),Z2174,Z2174⟩,⟨Z3018,(R (R Z6380 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u90 Z495 90),Z3898,Z7760,(R u90 Z495 90)⟩,⟨Z1376,(R (R Z4734 u20 20) u72 72),Z1376,Z1376⟩,⟨(R u48 Z2351 48),(R Z5357 u22 22),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3153 127),(R Z6731 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4096 u42 42),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z4910,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2597 49),(R Z5660 u120 120),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3271 63),Z7027,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z88,Z3575,(R Z7285 u82 82),Z88⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4266 u22 22),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1958 102),(R Z5067 u20 20),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6132,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z309 15),Z3769,(R (R Z7557 u24 24) u88 88),(R u15 Z309 15)⟩,⟨Z1129,Z4508,Z1129,Z1129⟩,⟨Z2192,(R (R Z5240 u20 20) u42 42),Z2192,Z2192⟩,⟨(R u127 Z3062 127),Z6436,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z3982 u20 20) u72 72),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u90 Z1422 90),(R Z4757 u72 72),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5401 u22 22) u42 42),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3196,(R (R Z6801 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨Z677,(R Z4127 u22 22),Z677,Z677⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4934 u20 20) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2652,(R Z5750 u120 120),Z2652,Z2652⟩,⟨Z3327,(R (R Z7091 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z139,Z3618,(R (R Z7405 u24 24) u88 88),Z139⟩,⟨Z950,(R Z4310 u22 22),Z950,Z950⟩,⟨(R (R Z1999 u40 40) u47 47),Z5090,(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R u113 Z2952 113),(R Z6212 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3826,Z7647,(R (R Z379 u24 24) u40 40)⟩,⟨Z1181,(R Z4632 u103 103),Z1181,Z1181⟩,⟨Z2242,(R Z5266 u20 20),Z2242,Z2242⟩,⟨Z3094,Z6545,Z3094,Z3094⟩⟩,⟨⟨Z568,(R (R Z4024 u42 42) u72 72),Z568,Z568⟩,⟨Z1438,(R (R Z4788 u22 22) u72 72),Z1438,Z1438⟩,⟨(R u113 Z2526 113),Z5443,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R Z3227 u94 94),Z6896,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z706,Z4170,Z706,Z706⟩,⟨(R u102 Z1756 102),Z4955,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2701 49),(R (R Z5850 u42 42) u120 120),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3399,Z7149,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,(R (R Z7216 u82 82) u94 94),(R u65 Z22 65)⟩,⟨(R u79 Z747 79),(R Z4211 u20 20),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1853 100),(R Z5009 u120 120),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R Z2776 u22 22) u38 38),Z5980,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z211 1),Z3684,(R (R Z7510 u24 24) u88 88),(R u1 Z211 1)⟩,⟨(R Z1021 u88 88),(R Z4360 u120 120),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2134,(R (R Z5175 u42 42) u120 120),Z2134,Z2134⟩,⟨(R u90 Z3001 90),(R (R Z6352 u24 24) u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z459,Z3873,(R Z7723 u94 94),Z459⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),Z4692,(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨Z2303,(R Z5316 u22 22),Z2303,Z2303⟩,⟨Z3122,Z6669,Z3122,Z3122⟩⟩,⟨⟨Z607,(R Z4060 u22 22),Z607,Z607⟩,⟨Z1503,(R Z4858 u72 72),Z1503,Z1503⟩,⟨(R u49 Z2548 49),Z5596,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3258 127),(R (R Z6958 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3524,(R Z7254 u82 82),(R u1 Z40 1)⟩,⟨(R u48 (R u15 Z765 15) 48),(R Z4248 u20 20),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R Z1893 u38 38),Z5049,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2820 63),Z6072,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3735,(R (R Z7529 u24 24) u88 88),(R (R Z272 u22 22) u38 38)⟩,⟨Z1070,Z4464,Z1070,Z1070⟩,⟨Z2178,(R (R (R Z5205 u20 20) u22 22) u120 120),Z2178,Z2178⟩,⟨(R u63 Z3025 63),(R (R Z6388 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u90 Z499 90),(R Z3911 u22 22),Z7765,(R u90 Z499 90)⟩,⟨Z1389,(R Z4739 u72 72),Z1389,Z1389⟩,⟨(R u102 Z2379 102),(R (R Z5365 u22 22) u103 103),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3164 127),Z6744,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4110 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1629,(R Z4918 u120 120),Z1629,Z1629⟩,⟨(R u49 Z2610 49),(R Z5692 u42 42),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3291 127),(R Z7043 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3585,(R Z7290 u82 82),(R u1 Z92 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z4272 u22 22),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5072 u20 20),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u49 Z2914 49),(R Z6172 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3793,(R (R Z7561 u24 24) u88 88),(R u15 Z318 15)⟩,⟨Z1148,(R Z4528 u42 42),Z1148,Z1148⟩,⟨Z2199,(R Z5246 u20 20),Z2199,Z2199⟩,⟨Z3073,Z6460,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z3988 u22 22) u72 72),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1426,(R (R Z4769 u20 20) u72 72),Z1426,Z1426⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R Z5407 u22 22),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨Z3200,Z6808,Z3200,Z3200⟩⟩,⟨⟨Z688,Z4138,Z688,Z688⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4939 u22 22),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z5818 u42 42) u103 103),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3353,Z7114,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3633,Z7448,(R Z163 u36 36)⟩,⟨Z960,Z4320,Z960,Z960⟩,⟨Z2095,Z5096,Z2095,Z2095⟩,⟨(R u113 Z2958 113),(R Z6232 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3831,Z7655,(R u1 Z414 1)⟩,⟨(R Z1260 u26 26),(R Z4648 u103 103),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u48 Z2261 48),(R (R Z5287 u20 20) u103 103),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3099,Z6564,Z3099,Z3099⟩⟩,⟨⟨Z581,(R Z4032 u72 72),Z581,Z581⟩,⟨Z1447,(R (R (R Z4796 u22 22) u72 72) u120 120),Z1447,Z1447⟩,⟨(R u113 Z2530 113),(R Z5456 u103 103),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3234 63),(R (R Z6906 u82 82) u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z715,Z4182,Z715,Z715⟩,⟨Z1785,Z4964,Z1785,Z1785⟩,⟨(R u49 Z2712 49),(R Z5860 u120 120),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3415,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3495,(R Z7229 u82 82),(R u65 Z27 65)⟩,⟨(R u79 Z751 79),(R (R Z4227 u20 20) u42 42),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5030 u103 103),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u102 Z2787 102),Z5996,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3701,(R (R (R Z7516 u24 24) u88 88) u94 94),(R u65 Z226 65)⟩,⟨Z1038,Z4368,Z1038,Z1038⟩,⟨Z2166,Z5181,Z2166,Z2166⟩,⟨Z3005,(R (R (R Z6360 u24 24) u88 88) u94 94),Z3005,Z3005⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z3878,Z7739,(R (R Z482 u26 26) u42 42)⟩,⟨Z1355,Z4708,Z1355,Z1355⟩,⟨(R Z2319 u47 47),(R Z5326 u22 22),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3127 63),Z6688,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z613,Z4072,Z613,Z613⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z4887 u42 42) u72 72),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2568 113),(R (R Z5635 u42 42) u120 120),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3263 127),(R Z6982 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3543,(R Z7259 u82 82),(R u1 Z44 1)⟩,⟨(R u79 Z785 79),(R Z4252 u20 20),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1906 102),Z5056,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2847 127),Z6100,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z290,Z3759,(R (R Z7535 u24 24) u88 88),Z290⟩,⟨Z1075,Z4472,Z1075,Z1075⟩,⟨Z2182,(R Z5210 u20 20),Z2182,Z2182⟩,⟨Z3042,(R (R Z6396 u24 24) u88 88),Z3042,Z3042⟩⟩,⟨⟨(R u90 Z504 90),Z3954,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1394,(R Z4746 u72 72),Z1394,Z1394⟩,⟨(R u102 Z2383 102),(R Z5371 u22 22),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3177,(R Z6754 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z648 79),Z4118,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z4922 u20 20),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2624 113),(R Z5726 u103 103),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3317,(R Z7048 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3596,(R (R (R Z7309 u24 24) u88 88) u94 94),(R u65 Z116 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4292 u22 22),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u102 Z1967 102),(R (R Z5080 u22 22) u103 103),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2926 49),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3799,(R (R Z7565 u24 24) u88 88),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1154 u24 24),(R Z4542 u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2212 u47 47),(R (R Z5255 u20 20) u120 120),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3083,Z6492,Z3083,Z3083⟩⟩,⟨⟨(R u79 Z550 79),(R Z4000 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1430,(R (R (R Z4777 u20 20) u42 42) u72 72),Z1430,Z1430⟩,⟨(R u49 Z2511 49),(R (R Z5416 u22 22) u120 120),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3209,Z6843,Z3209,Z3209⟩⟩,⟨⟨Z692,Z4146,Z692,Z692⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z4945 u22 22) u42 42),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2682,(R Z5826 u103 103),Z2682,Z2682⟩,⟨Z3373,(R Z7122 u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3641,(R (R Z7491 u24 24) u88 88),(R (R Z167 u20 20) u36 36)⟩,⟨Z965,Z4326,Z965,Z965⟩,⟨(R Z2108 u42 42),(R Z5120 u42 42),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2976,Z6248,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z426 1),Z3847,(R Z7691 u94 94),(R u1 Z426 1)⟩,⟨(R u90 Z1267 90),(R Z4656 u42 42),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2272,(R (R (R Z5295 u20 20) u42 42) u120 120),Z2272,Z2272⟩,⟨Z3108,Z6584,Z3108,Z3108⟩⟩,⟨⟨Z587,(R Z4044 u72 72),Z587,Z587⟩,⟨Z1464,(R Z4802 u72 72),Z1464,Z1464⟩,⟨(R u113 Z2534 113),Z5463,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3245 63),(R Z6912 u82 82),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4189 u20 20) u22 22),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u100 Z1799 100),Z4985,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2727 113),(R Z5886 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3432,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3432,Z3432⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35653 ok35653)
