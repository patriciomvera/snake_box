import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s36497 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326221) (lf 1062930883168108564) (lf 90117)) (node (lf 4362346513) (lf 1116999922186387510) (lf 4362346513) (lf 4362346513)) (node (lf 1663171) (lf 9298275991627431346204) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 105015306289202) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624500363) (lf 3547567) (lf 1098968476817227812) (lf 13624500363)) (node (lf 59926403964965) (lf 6862873421732043227152) (lf 59926403964965) (lf 59926403964965)) (node (lf 129755929673868) (lf 9150404814656219037748) (lf 129755929673868) (lf 129755929673868)) (node (lf 8657969261) (lf 990868890009567240) (lf 8657969261) (lf 8657969261))) (node (node (lf 10182836931263069331474) (lf 3539325) (lf 97862440910898) (lf 10182836931263069331474)) (node (lf 29140480991253) (lf 9150666003643397701648) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116066455) (lf 981897974504865856) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440393785) (lf 990895278289027080) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14698373275) (lf 963877533110681628) (lf 7748542341442337062972) (lf 14698373275)) (node (lf 94905178124558541550665754) (lf 8265105198911463276568) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 122610311200776) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345000124) (lf 7305712370893166362636) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1597579) (lf 3490077) (lf 765702100364902436) (lf 1597579)) (node (lf 1368227) (lf 119857706909760) (lf 1368227) (lf 1368227)) (node (lf 1035945575395639430) (lf 1080963973643681836) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742763) (lf 129755190755384) (lf 7315742763) (lf 7315742763))) (node (node (lf 10537279629) (lf 3490139) (lf 8117414160427787976742) (lf 10537279629)) (node (lf 11142328850567594819598) (lf 9297861653864642740240) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 925775) (lf 8855401024664405458996) (lf 925775) (lf 925775)) (node (lf 16443662547) (lf 765702099425329160) (lf 16443662547) (lf 16443662547))) (node (node (lf 6641530511650192507012) (lf 783715955024183312) (lf 9002956961756329164850) (lf 6641530511650192507012)) (node (lf 134702859460787) (lf 83567179038744) (lf 134702859460787) (lf 134702859460787)) (node (lf 1794139) (lf 1135039055815114816) (lf 1794139) (lf 1794139)) (node (lf 140754200477928) (lf 1098989367538040840) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 121506572230797) (lf 102259078152236) (lf 8707755023276515573828) (lf 121506572230797)) (node (lf 35738222026781) (lf 837755296490553372) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925349) (lf 860277698713649172) (lf 1925349) (lf 1925349)) (node (lf 2105583) (lf 9002857861673805905932) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11074117765) (lf 3162411) (lf 8560090981101837107236) (lf 11074117765)) (node (lf 56628003266567) (lf 1080977171206242382) (lf 56628003266567) (lf 56628003266567)) (node (lf 5973254153) (lf 1080977167783411756) (lf 5973254153) (lf 5973254153)) (node (lf 68726792429613) (lf 1098986074036666436) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13892706443) (lf 3228009) (lf 1044928579018096682) (lf 13892706443)) (node (lf 16107552912) (lf 7896017190651223769104) (lf 16107552912) (lf 16107552912)) (node (lf 14430134419) (lf 1008906378532094006) (lf 14430134419) (lf 14430134419)) (node (lf 139104933028083) (lf 1098969576328445960) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1253401) (lf 1116999919636250640) (lf 1062957271447273528) (lf 1253401)) (node (lf 31339772796951) (lf 7896017195049270280216) (lf 31339772796951) (lf 31339772796951)) (node (lf 1567320846489067610) (lf 9150566962934502342742) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16846250171) (lf 666609716570521612) (lf 16846250171) (lf 16846250171))) (node (node (lf 270363) (lf 95668450885678) (lf 8707908146763358076998) (lf 270363)) (node (lf 68723570810909) (lf 9297969746852769595420) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852597349) (lf 860290893927120932) (lf 7852597349) (lf 7852597349)) (node (lf 8658067521) (lf 1044912086343942156) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13356032135) (lf 3424567) (lf 9002857874867945439268) (lf 13356032135)) (node (lf 32438747504683) (lf 1135026963804553306) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698504331) (lf 6863008546213539004462) (lf 14698504331) (lf 14698504331)) (node (lf 7584211023) (lf 129755190755416) (lf 7584211023) (lf 7584211023))) (node (node (lf 5570453523) (lf 3342709) (lf 8707755008982864412714) (lf 5570453523)) (node (lf 133603213631667) (lf 1080943082922835984) (lf 133603213631667) (lf 133603213631667)) (node (lf 120960373522580) (lf 9298239977124063477814) (lf 120960373522580) (lf 120960373522580)) (node (lf 9298276040563618513076) (lf 1098976173398310920) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10738671764) (lf 981891931351760920) (lf 1098999263142838328) (lf 10738671764)) (node (lf 31339772813337) (lf 8855274908481676066840) (lf 31339772813337) (lf 31339772813337)) (node (lf 16980386013) (lf 105012755791880) (lf 16980386013) (lf 16980386013)) (node (lf 139105067245805) (lf 6936723446222775697420) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1269911) (lf 981891933230809140) (lf 1269911) (lf 1269911)) (node (lf 516143) (lf 1080949679992602652) (lf 516143) (lf 516143)) (node (lf 16443547845) (lf 909832139229970470) (lf 16443547845) (lf 16443547845)) (node (lf 3252619) (lf 9002749779680795328532) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 155659) (lf 3490065) (lf 7305793440084505690132) (lf 155659)) (node (lf 10805813393) (lf 927843788759089210) (lf 10805813393) (lf 10805813393)) (node (lf 1876165) (lf 95661806960684) (lf 1876165) (lf 1876165)) (node (lf 8121098345) (lf 1062954527366152242) (lf 8121098345) (lf 8121098345))) (node (node (lf 24740957921293) (lf 3342661) (lf 9003056033251550101540) (lf 24740957921293)) (node (lf 33538124849165) (lf 8264825971336519286800) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695823) (lf 9297996781644673400884) (lf 1695823) (lf 1695823)) (node (lf 16175194345) (lf 738671705165299720) (lf 16175194345) (lf 16175194345))) (node (node (lf 10268876947) (lf 3506559) (lf 8117414167024857743410) (lf 10268876947)) (node (lf 33538930286613) (lf 6641530511643681980440) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108007568553853078) (lf 1135020364117164096) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66527500640313) (lf 891820483057057800) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 51129237020685) (lf 1008913529384468508) (lf 1044938474623008828) (lf 51129237020685)) (node (lf 138001394393267) (lf 8265123213309972791320) (lf 138001394393267) (lf 138001394393267)) (node (lf 140752589668572) (lf 134153237331976) (lf 140752589668572) (lf 140752589668572)) (node (lf 1056891) (lf 882782497342423052) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1089541) (lf 3490079) (lf 7748398213060121411620) (lf 1089541)) (node (lf 10773132750418740527108) (lf 131948912050211) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7047012421) (lf 927843783054671916) (lf 7047012421) (lf 7047012421)) (node (lf 15906726091) (lf 105015977639996) (lf 15906726091) (lf 15906726091))) (node (node (lf 3154255887) (lf 3342685) (lf 8560199068592405823526) (lf 3154255887)) (node (lf 16040452267) (lf 79169132527632) (lf 16040452267) (lf 16040452267)) (node (lf 7583948817) (lf 8855446060660679245876) (lf 7583948817) (lf 7583948817)) (node (lf 16846315731) (lf 882795691481792520) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838675991) (lf 837759150552727568) (lf 891816085010481208) (lf 5838675991)) (node (lf 103915996881045) (lf 1008889885857513496) (lf 103915996881045) (lf 103915996881045)) (node (lf 104576584825608357357961242) (lf 8855401038958056620110) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615675) (lf 127550328864776) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914654638221) (lf 113260637044780) (lf 1044942872669519940) (lf 103914654638221)) (node (lf 68723570860085) (lf 1008892084880769052) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925351) (lf 105013293023252) (lf 1925351) (lf 1925351)) (node (lf 2056431) (lf 8560172032700990390284) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13221798021) (lf 3391789) (lf 891802890870915108) (lf 13221798021)) (node (lf 10847144912192639614982) (lf 981902379597906006) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 860169) (lf 1080981565829988396) (lf 860169) (lf 860169)) (node (lf 13429788193594314407980) (lf 1044943972181205062) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 7600842263877932630150) (lf 3260781) (lf 7453331375972059414570) (lf 7600842263877932630150)) (node (lf 63225878454323) (lf 9150395787665754980368) (lf 63225878454323) (lf 63225878454323)) (node (lf 8929206034056095482002) (lf 8265069186607118663734) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664576181) (lf 891806189405683720) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 48929945329673) (lf 89620398571544) (lf 1044943972181000248) (lf 48929945329673)) (node (lf 65424633258023) (lf 9150395792063801491480) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101305051) (lf 9298167937122211463254) (lf 15101305051) (lf 15101305051)) (node (lf 68727732084845) (lf 6567779557548658819084) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 778273) (lf 981880387217866798) (lf 8560280153176907939914) (lf 778273)) (node (lf 139100906021045) (lf 8855256896282189807644) (lf 139100906021045) (lf 139100906021045)) (node (lf 7315693637) (lf 945860936114782244) (lf 7315693637) (lf 7315693637)) (node (lf 8657969249) (lf 9003001976861882023948) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1138699) (lf 3359035) (lf 8560172045895129923620) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 1117015863829921888) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832722117) (lf 9297978763947629002798) (lf 14832722117) (lf 14832722117)) (node (lf 16175194347) (lf 666609712007053320) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161191059) (lf 3424633) (lf 990885382684606506) (lf 14161191059)) (node (lf 8929061901273753084066) (lf 8043708236831480463376) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 134155184144532) (lf 1080966172667019322) (lf 134155184144532) (lf 134155184144532)) (node (lf 7986667575) (lf 111055640920072) (lf 7986667575) (lf 7986667575))) (node (node (lf 3959644179) (lf 1116982327987077144) (lf 7305793462074738245692) (lf 3959644179)) (node (lf 66524279136281) (lf 963853888912883736) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810589) (lf 105014500835336) (lf 1810589) (lf 1810589)) (node (lf 139105067049149) (lf 765688906225369100) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1564823) (lf 1135006073083625524) (lf 1564823) (lf 1564823)) (node (lf 11806208975238779568160) (lf 8265069172313467502620) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047274535) (lf 1044940128051331110) (lf 7047274535) (lf 7047274535)) (node (lf 3326211) (lf 8560054943508725055508) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204357) (lf 3293461) (lf 990873288056700948) (lf 1204357)) (node (lf 15100813457) (lf 1008908582051905594) (lf 15100813457) (lf 15100813457)) (node (lf 5839118407) (lf 98960341893164) (lf 5839118407) (lf 5839118407)) (node (lf 16712016103) (lf 111063492804664) (lf 16712016103) (lf 16712016103))) (node (node (lf 9887652997286160605194) (lf 3162451) (lf 6936741474914936373286) (lf 9887652997286160605194)) (node (lf 11068316684945203691532) (lf 702640709660016656) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 131405532717255) (lf 1080962874132135988) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153054011731837160) (lf 846758097832804360) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 99516339658901) (lf 95668450910254) (lf 7748515314347014651954) (lf 99516339658901)) (node (lf 64325255864341) (lf 8043483061248158040088) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287348761) (lf 1008926169741606976) (lf 53332287348761) (lf 53332287348761)) (node (lf 113643749955258445145505848) (lf 1062957271447273480) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85837127663781805736280084) (lf 1134996726765027356) (lf 8707854098070271393852) (lf 85837127663781805736280084)) (node (lf 7010609527555859234970) (lf 8855446045267516456984) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 140752589668512) (lf 860278797688422412) (lf 140752589668512) (lf 140752589668512)) (node (lf 1007727) (lf 1044912086343680012) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4630585349) (lf 3227941) (lf 8707628904894762926116) (lf 4630585349)) (node (lf 88255274414894044026257412) (lf 136350381572160) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 581641) (lf 1135009369000722476) (lf 581641) (lf 581641)) (node (lf 16846250187) (lf 909834889686761540) (lf 16846250187) (lf 16846250187))) (node (node (lf 3154239495) (lf 3440993) (lf 801734195918815274) (lf 3154239495)) (node (lf 96218744414351) (lf 1080943082922672144) (lf 96218744414351) (lf 96218744414351)) (node (lf 7584096273) (lf 9298239976024551850036) (lf 7584096273) (lf 7584096273)) (node (lf 2007157) (lf 990882084149297160) (lf 2007157) (lf 2007157))) (node (node (lf 12282175639) (lf 963859940119330832) (lf 990895278289027128) (lf 12282175639)) (node (lf 846776247694688404) (lf 783709902341521432) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9224371956933029675162) (lf 9298140911126400680014) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255135803) (lf 1098999263142838280) (lf 8255135803) (lf 8255135803))) (node (node (lf 121508719730837) (lf 123158389325868) (lf 9003074065242245660740) (lf 121508719730837)) (node (lf 35738221977645) (lf 6715398554930970476572) (lf 35738221977645) (lf 35738221977645)) (node (lf 1990891) (lf 105013293285396) (lf 1990891) (lf 1990891)) (node (lf 2023615) (lf 8560181039900245147660) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2617319431) (lf 3457327) (lf 1062939679261130788) (lf 2617319431)) (node (lf 12282290311) (lf 1080981571400237142) (lf 12282290311) (lf 12282290311)) (node (lf 12175256455500754599946) (lf 1135026961187029036) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175177963) (lf 115455096979538) (lf 16175177963) (lf 16175177963))) (node (node (lf 9731956877) (lf 3441009) (lf 8707709972986590625834) (lf 9731956877)) (node (lf 92487031301390908245950482) (lf 8855256889685120040976) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443400389) (lf 8043744286519220420662) (lf 16443400389) (lf 16443400389)) (node (lf 139104933028021) (lf 1062942977795899400) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 84628054252196339615170568) (lf 819744752580083736) (lf 115454627168312) (lf 84628054252196339615170568)) (node (lf 100617327796375) (lf 7600878297068635340824) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353243) (lf 9298167939321234718810) (lf 16980353243) (lf 16980353243)) (node (lf 68727329366077) (lf 7305649320498383061004) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 516111) (lf 1116988376039227438) (lf 9003074072938827055186) (lf 516111)) (node (lf 138551150198964) (lf 7600896313666168111132) (lf 138551150198964) (lf 138551150198964)) (node (lf 6778560549) (lf 1062954526426628132) (lf 6778560549) (lf 6778560549)) (node (lf 17249050865) (lf 6272631656766815633428) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 5033517067) (lf 3277117) (lf 8707755005684329529380) (lf 5033517067)) (node (lf 129204361715851) (lf 1135039058432458864) (lf 129204361715851) (lf 129204361715851)) (node (lf 14832722061) (lf 9150512897748741242926) (lf 14832722061) (lf 14832722061)) (node (lf 16040943791) (lf 801717702841434120) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161240211) (lf 3539321) (lf 8707854088174666743850) (lf 14161240211)) (node (lf 1482805) (lf 9298086833846011674640) (lf 1482805) (lf 1482805)) (node (lf 48934106587159) (lf 8043744288718243676218) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130743) (lf 127550328602632) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537361555) (lf 783715955829489692) (lf 8560172059089269456956) (lf 10537361555)) (node (lf 66524816023577) (lf 1116976278525181976) (lf 66524816023577) (lf 66524816023577)) (node (lf 794719) (lf 107758515421192) (lf 794719) (lf 794719)) (node (lf 141304224653501) (lf 765688908372852748) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1318945) (lf 107214598045750) (lf 1318945) (lf 1318945)) (node (lf 11806492703664705568800) (lf 8265123215508996046876) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040927463) (lf 801734198536060970) (lf 16040927463) (lf 16040927463)) (node (lf 3178761) (lf 7305712375291212873748) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204359) (lf 3490073) (lf 8707908119275567382548) (lf 1204359)) (node (lf 319523) (lf 1135009371618508858) (lf 319523) (lf 319523)) (node (lf 127007486173319) (lf 1135006070465789996) (lf 127007486173319) (lf 127007486173319)) (node (lf 16712081641) (lf 6376063032) (lf 16712081641) (lf 16712081641))) (node (node (lf 9731940491) (lf 3424599) (lf 91265371144230) (lf 9731940491)) (node (lf 25841409253391) (lf 7600761199080276983824) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071978770998050958) (lf 8855364995867386429492) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986896947) (lf 990873288056143880) (lf 7986896947) (lf 7986896947))) (node (node (lf 99516339626117) (lf 138549404860483) (lf 9002893911361545863218) (lf 99516339626117)) (node (lf 64324987297813) (lf 9297861658262689251352) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120967257) (lf 1080987063388209216) (lf 8120967257) (lf 8120967257)) (node (lf 1153058410315284712) (lf 1044943972181000200) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 86322065875085) (lf 98960543219756) (lf 9003074060844199149628) (lf 86322065875085)) (node (lf 9224227823600260169882) (lf 9298239960631389061144) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942183) (lf 860290892316508172) (lf 942183) (lf 942183)) (node (lf 909407) (lf 846753701665669132) (lf 909407) (lf 909407)))) (node (node (node (lf 2483200005) (lf 3162407) (lf 7231925407792333471780) (lf 2483200005)) (node (lf 1026919682161262724) (lf 963883583041880142) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 729157) (lf 131948912050220) (lf 729157) (lf 729157)) (node (lf 1941613) (lf 990899682979577924) (lf 1941613) (lf 1941613))) (node (node (lf 9731956871) (lf 3162467) (lf 846770192461004842) (lf 9731956871)) (node (lf 1433745) (lf 9150368766067990708240) (lf 1433745) (lf 1433745)) (node (lf 12470512451469747699730) (lf 9297996782744185028662) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13724936103172250681396) (lf 91263223513096) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 12282159239) (lf 1008895936393117712) (lf 891820483057057848) (lf 12282159239)) (node (lf 9002857884217955877012) (lf 6715425574329711493144) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 68725987057755) (lf 9150666037728258162766) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980598971) (lf 6051198665889813790732) (lf 16980598971) (lf 16980598971))) (node (node (lf 8117414157133615939732) (lf 138549404860460) (lf 990900775847395398) (lf 8117414157133615939732)) (node (lf 68723839311917) (lf 810733699129049116) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990819) (lf 860278799299035172) (lf 1990819) (lf 1990819)) (node (lf 2105473) (lf 945832893468000268) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208351879) (lf 3309875) (lf 846766895805202468) (lf 11208351879)) (node (lf 1908903) (lf 1008926174237950042) (lf 1908903) (lf 1908903)) (node (lf 14698537163) (lf 1117024657037197356) (lf 14698537163) (lf 14698537163)) (node (lf 16980517101) (lf 122610311200856) (lf 16980517101) (lf 16980517101))) (node (node (lf 3422724115) (lf 3178869) (lf 882798991359115306) (lf 3422724115)) (node (lf 133602945179827) (lf 9150422809263519252496) (lf 133602945179827) (lf 133602945179827)) (node (lf 14832672917) (lf 8855446061760190873654) (lf 14832672917) (lf 14832672917)) (node (lf 16980549861) (lf 945853783786012680) (lf 16980549861) (lf 16980549861))) (node (node (lf 87971199107220) (lf 107212584779800) (lf 129749620555832) (lf 87971199107220)) (node (lf 1107989974220161174) (lf 8855256894083166552088) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 139103053766813) (lf 9150666047623862812768) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658288700) (lf 8560027917512914272268) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319063) (lf 98966985769012) (lf 1099008059235991640) (lf 1319063)) (node (lf 1564735) (lf 9297996768450533867548) (lf 1564735) (lf 1564735)) (node (lf 15638241445) (lf 860285396503117862) (lf 15638241445) (lf 15638241445)) (node (lf 17248952545) (lf 7231862348601457147924) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13624254603) (lf 3440961) (lf 9002956954059747770404) (lf 13624254603)) (node (lf 1053944578863022218) (lf 684626311150501904) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15906414733) (lf 6863008549512073887796) (lf 15906414733) (lf 15906414733)) (node (lf 8855513644349823500462) (lf 891789696731021320) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 15944596496403) (lf 3391869) (lf 846774590507515954) (lf 15944596496403)) (node (lf 64325255864371) (lf 9298140877041540218896) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038939215151126) (lf 9150593969139103825978) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 891816085010481160) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627475) (lf 837759151358033948) (lf 7748524327043827548220) (lf 12550627475)) (node (lf 33539064487979) (lf 8855364980474223640600) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843423) (lf 111063492804616) (lf 1843423) (lf 1843423)) (node (lf 139104664395965) (lf 9002776796880513089548) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6509830173) (lf 1008906383028650038) (lf 6509830173) (lf 6509830173)) (node (lf 614467) (lf 9150593952646429409308) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 882810541734133802) (lf 16040911047) (lf 16040911047)) (node (lf 3195149) (lf 846758097833099284) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 155653) (lf 3375377) (lf 1098959680723943444) (lf 155653)) (node (lf 6509830161) (lf 1135007172595253302) (lf 6509830161) (lf 6509830161)) (node (lf 1728707) (lf 810743593928343596) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266164902) (lf 860290894866645042) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7453250302387237781643) (lf 3178821) (lf 8707854084876131860516) (lf 7453250302387237781643)) (node (lf 33538124898317) (lf 684626312492679184) (lf 33538124898317) (lf 33538124898317)) (node (lf 129757137682572) (lf 9297978767246163886132) (lf 129757137682572) (lf 129757137682572)) (node (lf 13577380161132323242088) (lf 1044912086343319560) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10182836929063844724740) (lf 3359103) (lf 1044932977064607794) (lf 10182836929063844724740)) (node (lf 64324987412517) (lf 9298239956233342550032) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568553951430) (lf 1008919572671742016) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528306077785) (lf 1044938474622779400) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 8043618171440365453450) (lf 981874339434151964) (lf 8117477222917199183932) (lf 8043618171440365453450)) (node (lf 94905178124558541550600218) (lf 8855401009271242670104) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321753) (lf 127556167467016) (lf 6510321753) (lf 6510321753)) (node (lf 9445872513899808129212) (lf 801717705391882252) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1335443) (lf 3522845) (lf 6936741473815424745508) (lf 1335443)) (node (lf 1400995) (lf 119859854393408) (lf 1400995) (lf 1400995)) (node (lf 8486466157489704943750) (lf 1116992771199516716) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 134153237332024) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537246853) (lf 3178845) (lf 8560136018197622521894) (lf 10537246853)) (node (lf 91277957943849737030778894) (lf 810727101253910544) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 647185) (lf 8265123228703135580212) (lf 647185) (lf 647185)) (node (lf 16443662515) (lf 801730896981164040) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 810737552788455440) (lf 1098976173398622258) (lf 1237015)) (node (lf 99517816152213) (lf 927825091356885016) (lf 99517816152213) (lf 99517816152213)) (node (lf 51133398278219) (lf 1135043453861691456) (lf 51133398278219) (lf 51133398278219)) (node (lf 140754200461544) (lf 1062964968028782600) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 88521223348365) (lf 10939269164) (lf 9002902928456405270596) (lf 88521223348365)) (node (lf 68723839311931) (lf 85766202294300) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990885) (lf 860278798225293332) (lf 1990885) (lf 1990885)) (node (lf 2105567) (lf 7305793435686459179020) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13221601413) (lf 3244331) (lf 9002812838871671652388) (lf 13221601413)) (node (lf 56628540137479) (lf 1117005968225271886) (lf 56628540137479) (lf 56628540137479)) (node (lf 7046995977) (lf 1117005965339246636) (lf 7046995977) (lf 7046995977)) (node (lf 13429788193594314408036) (lf 108858027212870) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11745222791) (lf 3260777) (lf 1062942977796014122) (lf 11745222791)) (node (lf 1466419) (lf 8043591143241168617488) (lf 1466419) (lf 1466419)) (node (lf 16309248211) (lf 1080963973643763766) (lf 16309248211) (lf 16309248211)) (node (lf 16712114419) (lf 93462246801416) (lf 16712114419) (lf 16712114419))) (node (node (lf 13745439023113) (lf 1134996725959720976) (lf 1098986069003108408) (lf 13745439023113)) (node (lf 65424767508531) (lf 8043591147639215128600) (lf 65424767508531) (lf 65424767508531)) (node (lf 1567305453124927516) (lf 9298140915524447191126) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16846119099) (lf 8559955859918876213260) (lf 16846119099) (lf 16846119099))) (node (node (lf 270359) (lf 107214061174830) (lf 9003056051943247773766) (lf 270359)) (node (lf 68723570745373) (lf 6863008536317934354460) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047258181) (lf 846766896274964516) (lf 7047258181) (lf 7047258181)) (node (lf 8658034801) (lf 1062926485121859596) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 891803995751956615) (lf 3506487) (lf 7305793448880598712356) (lf 891803995751956615)) (node (lf 58827026571307) (lf 1135026965952036954) (lf 58827026571307) (lf 58827026571307)) (node (lf 129207314800843) (lf 819750793988456494) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584210991) (lf 134153237332056) (lf 7584210991) (lf 7584210991))) (node (node (lf 10134659219) (lf 3252619) (lf 9002902914162754109482) (lf 10134659219)) (node (lf 133602945163411) (lf 1116971880478670864) (lf 133602945163411) (lf 133602945163411)) (node (lf 134155184259220) (lf 9298276005921082507318) (lf 134155184259220) (lf 134155184259220)) (node (lf 2023543) (lf 103358120001544) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 1008895936929988632) (lf 1062977062656868408) (lf 1269787)) (node (lf 66524279136309) (lf 9150422813661565763608) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101304989) (lf 105013292728328) (lf 15101304989) (lf 15101304989)) (node (lf 139105067245757) (lf 747674509863337996) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1269903) (lf 1008905283517022260) (lf 1269903) (lf 1269903)) (node (lf 1564859) (lf 1116978477548437532) (lf 1564859) (lf 1564859)) (node (lf 16443547813) (lf 945860936248999974) (lf 16443547813) (lf 16443547813)) (node (lf 3285391) (lf 8560036929110215540756) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178773) (lf 8560172037099036901396) (lf 77978150488493595035746308)) (node (lf 15100813469) (lf 963872585778118714) (lf 15100813469) (lf 15100813469)) (node (lf 1613957) (lf 1008901980485435436) (lf 1613957) (lf 1613957)) (node (lf 13282196226605860044900) (lf 1098983324385181746) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 24740957888517) (lf 3162443) (lf 9003074047650059616292) (lf 24740957888517)) (node (lf 59927477723173) (lf 8855121781696298680336) (lf 59927477723173) (lf 59927477723173)) (node (lf 5302214727) (lf 927840484519837748) (lf 5302214727) (lf 5302214727)) (node (lf 16175177961) (lf 765693303332175880) (lf 16175177961) (lf 16175177961))) (node (node (lf 99516339626131) (lf 3539327) (lf 8707709977384637136946) (lf 99516339626131)) (node (lf 64325524332597) (lf 6715317487938654404632) (lf 64325524332597) (lf 64325524332597)) (node (lf 9076798001593970114710) (lf 981902372551442496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943288) (lf 909834881834975240) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51131384569877) (lf 1080953531236483100) (lf 1062952873400926268) (lf 51131384569877)) (node (lf 103916399583387) (lf 8855419023669752184856) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709958095008) (lf 134148203995144) (lf 123709958095008) (lf 123709958095008)) (node (lf 1056887) (lf 891789696731381772) (lf 1056887) (lf 1056887)))) (node (node (node (lf 872488965) (lf 3522847) (lf 765702102512386084) (lf 872488965)) (node (lf 10773348927599370608674) (lf 131952334995520) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4765294601) (lf 1008908577555300396) (lf 4765294601) (lf 4765294601)) (node (lf 15906726059) (lf 1044940129527726140) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301739535) (lf 3318163) (lf 1062940778773020710) (lf 5301739535)) (node (lf 11745419407) (lf 927820693310373904) (lf 11745419407) (lf 11745419407)) (node (lf 925793) (lf 9150593965840568942644) (lf 925793) (lf 925793)) (node (lf 16846315699) (lf 891802890870751240) (lf 16846315699) (lf 16846315699))) (node (node (lf 5838921751) (lf 89619861864464) (lf 909830483788398648) (lf 5838921751)) (node (lf 134702859460773) (lf 1080947480969183256) (lf 134702859460773) (lf 134702859460773)) (node (lf 104576584825608357357895706) (lf 8265123242996786741326) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255332443) (lf 129749620555784) (lf 8255332443) (lf 8255332443))) (node (node (lf 121506840682637) (lf 117658683621420) (lf 1062957271447437380) (lf 121506840682637)) (node (lf 33539064438813) (lf 1080949679992438812) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990887) (lf 860290892853379092) (lf 1990887) (lf 1990887)) (node (lf 2056383) (lf 8707745985290935238668) (lf 2056383) (lf 2056383)))) (node (node (node (lf 882795696851353733) (lf 3457325) (lf 90165859516452) (lf 882795696851353733)) (node (lf 12282355879) (lf 1008923975214694486) (lf 12282355879) (lf 12282355879)) (node (lf 7047159817) (lf 1117010363385823276) (lf 7047159817) (lf 7047159817)) (node (lf 13429788191944845590572) (lf 111063492919370) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1187857) (lf 3309933) (lf 846770194340085802) (lf 1187857)) (node (lf 32439284424723) (lf 9297969740255699828752) (lf 32439284424723) (lf 32439284424723)) (node (lf 14832787653) (lf 8855364996966898057270) (lf 14832787653) (lf 14832787653)) (node (lf 16443662517) (lf 93464394285064) (lf 16443662517) (lf 16443662517))) (node (node (lf 48932092846101) (lf 783715955561054232) (lf 1062958370958917688) (lf 48932092846101)) (node (lf 65424633159703) (lf 9297969744653746339864) (lf 65424633159703) (lf 65424633159703)) (node (lf 139103322218715) (lf 9298276023513268551766) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926889558125) (lf 738667308461096972) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 221199) (lf 1008901984982138926) (lf 8707908148962381332554) (lf 221199)) (node (lf 139100906021021) (lf 9150404801462079504412) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693605) (lf 105014367027236) (lf 7315693605) (lf 7315693605)) (node (lf 8657969217) (lf 8707908114877520871436) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1006739467) (lf 3391803) (lf 8707745998485074772004) (lf 1006739467)) (node (lf 90068884532266470469812234) (lf 1117015865977405536) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15906463941) (lf 1080959575597252654) (lf 15906463941) (lf 15906463941)) (node (lf 16175194343) (lf 738667307118723080) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013723795) (lf 3449251) (lf 1044928579018358826) (lf 12013723795)) (node (lf 8929043885775664726162) (lf 8265069165716397735952) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 1116994970222854202) (lf 1761367) (lf 1761367)) (node (lf 16712130803) (lf 115454224302088) (lf 16712130803) (lf 16712130803))) (node (node (lf 6107127827) (lf 1116999920173121560) (lf 7748515319844572790844) (lf 6107127827)) (node (lf 35737953542169) (lf 981868287690801176) (lf 35737953542169) (lf 35737953542169)) (node (lf 16980353181) (lf 12818251784) (lf 16980353181) (lf 16980353181)) (node (lf 141304224719085) (lf 6936741460621285212172) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1826967) (lf 1135006070465912884) (lf 1826967) (lf 1826967)) (node (lf 11806492703664705601592) (lf 8855364982673246896156) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449927719) (lf 1062954526560845862) (lf 7449927719) (lf 7449927719)) (node (lf 3350935) (lf 8707628896098669903892) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3326229) (lf 1044916484390453268) (lf 1335429)) (node (lf 1008894837687255184) (lf 1008913531397734458) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 47834057990151) (lf 1008905279020367916) (lf 47834057990151) (lf 47834057990151)) (node (lf 136905372803301) (lf 115461539381304) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9887652997285959254020) (lf 3227987) (lf 8707628905994274553894) (lf 9887652997285959254020)) (node (lf 11068532865973856059404) (lf 6641530507245635469328) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 113813078204559) (lf 1116991671687970868) (lf 113813078204559) (lf 113813078204559)) (node (lf 1990771) (lf 882786895388639240) (lf 1990771) (lf 1990771))) (node (node (lf 10537345173) (lf 119857706909763) (lf 882803389405626418) (lf 10537345173)) (node (lf 33538661720085) (lf 8264843990133075312664) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120901719) (lf 1080983764853276736) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955257345633878072) (lf 1098986069003108360) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 85837127663781805736280076) (lf 1135014318951071772) (lf 9003002003250161090620) (lf 85837127663781805736280076)) (node (lf 9224227824150620029098) (lf 9150593950447406153752) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876645) (lf 765688908842614796) (lf 876645) (lf 876645)) (node (lf 1007711) (lf 1062926485121597452) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1409392645) (lf 3260709) (lf 9002776810074652622884) (lf 1409392645)) (node (lf 12148056197) (lf 136352529055808) (lf 12148056197) (lf 12148056197)) (node (lf 7047159879) (lf 113254932676652) (lf 7047159879) (lf 7047159879)) (node (lf 16846250155) (lf 945863686705791044) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301723143) (lf 3490145) (lf 6936777505910978658346) (lf 5301723143)) (node (lf 131403384971431) (lf 1116971880478507024) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728595) (lf 9298276004821570879540) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 1044925280483049480) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14429659287) (lf 963877532305375248) (lf 1044938474622779448) (lf 14429659287)) (node (lf 1098981675319574692) (lf 8264925054926368129048) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9224371956933029609626) (lf 8855446074954330406990) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599027) (lf 1062977062656868360) (lf 16980599027) (lf 16980599027))) (node (node (lf 121508719730829) (lf 131952334995500) (lf 909835982286176326) (lf 121508719730829)) (node (lf 35738221977629) (lf 9297942725255005323292) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925315) (lf 1044940126843371540) (lf 1925315) (lf 1925315)) (node (lf 1958111) (lf 8707754992490189996044) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2617368583) (lf 3506479) (lf 1098968476816965668) (lf 2617368583)) (node (lf 15503646887) (lf 1117010366271782998) (lf 15503646887) (lf 15503646887)) (node (lf 12175328513094792527882) (lf 1080987063388209196) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980484331) (lf 1044950575089516626) (lf 16980484331) (lf 16980484331))) (node (node (lf 10805715085) (lf 3457393) (lf 9002857878166480322602) (lf 10805715085)) (node (lf 92487031319405306755432466) (lf 9150404794865009737744) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14161584277) (lf 8265123229802647207990) (lf 14161584277) (lf 14161584277)) (node (lf 16712114405) (lf 1098971775351734280) (lf 16712114405) (lf 16712114405))) (node (node (lf 84628054252200188107210760) (lf 878301993096364056) (lf 1044950569250865208) (lf 84628054252200188107210760)) (node (lf 135801968418983) (lf 7896026202248525037592) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832853149) (lf 9150666044325327929434) (lf 14832853149) (lf 14832853149)) (node (lf 68727329235005) (lf 7748371178268217606156) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 778255) (lf 1116999921649516590) (lf 1062970465587003480) (lf 778255)) (node (lf 1135011022429913244) (lf 8264979100320919928860) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15906709733) (lf 1098983323445657636) (lf 15906709733) (lf 15906709733)) (node (lf 17249050849) (lf 6567779561946705330196) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9597722763) (lf 3350935) (lf 9002902910864219226148) (lf 9597722763)) (node (lf 837765199679471754) (lf 1135043456478969976) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 15906463885) (lf 9150566940944269787182) (lf 15906463885) (lf 15906463885)) (node (lf 16040911055) (lf 76969572139016) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161436819) (lf 3187075) (lf 8707908131370195288106) (lf 14161436819)) (node (lf 33538930286643) (lf 8265105194513416765456) (lf 33538930286643) (lf 33538930286643)) (node (lf 48934106488855) (lf 9150548933142830039098) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880279) (lf 129749620293640) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537361547) (lf 810737553593761820) (lf 8707746011679214305340) (lf 10537361547)) (node (lf 11511308769138242404404) (lf 1134990677303099416) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 778331) (lf 108864469516296) (lf 778331) (lf 778331)) (node (lf 141304224522429) (lf 8117333081340843999244) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 2214830105) (lf 927841589735833654) (lf 2214830105) (lf 2214830105)) (node (lf 1597507) (lf 8855419025868775440412) (lf 1597507) (lf 1597507)) (node (lf 16577798375) (lf 105014769418282) (lf 16577798375) (lf 16577798375)) (node (lf 3211529) (lf 7748434233061047418900) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335431) (lf 3375389) (lf 6272640672762163413028) (lf 1335431)) (node (lf 352291) (lf 113260637044800) (lf 352291) (lf 352291)) (node (lf 1035945575865442498) (lf 837769590141796396) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1117024664621465828) (lf 14965997624) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10537246859) (lf 3490135) (lf 1044926379994841126) (lf 10537246859)) (node (lf 61026049810471) (lf 8043483056850111528976) (lf 61026049810471) (lf 61026049810471)) (node (lf 1071978770998018190) (lf 9150512901047276126260) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7718199347) (lf 1044916484389896200) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537312389) (lf 734170311808974864) (lf 7748524321546269409330) (lf 10537312389)) (node (lf 93091568025198314593337364) (lf 810731499300421656) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510288921) (lf 1117015860944044096) (lf 6510288921) (lf 6510288921)) (node (lf 1153058410315284712) (lf 1062958370958917640) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 103914386186389) (lf 107214463729708) (lf 7453376426261984362564) (lf 103914386186389)) (node (lf 1548349) (lf 9298275989428408090648) (lf 1548349) (lf 1548349)) (node (lf 942187) (lf 882810539720867852) (lf 942187) (lf 942187)) (node (lf 115457138689183988937637950) (lf 8117414146134136815628) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4630683653) (lf 3260711) (lf 7305712384087305895972) (lf 4630683653)) (node (lf 1368103) (lf 981897979403911246) (lf 1368103) (lf 1368103)) (node (lf 860229) (lf 136347495432236) (lf 860229) (lf 860229)) (node (lf 68726792478765) (lf 1044942878508122180) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11745239183) (lf 3260771) (lf 891806189405798442) (lf 11745239183)) (node (lf 1974447) (lf 6715425569931664982032) (lf 1974447) (lf 1974447)) (node (lf 12470512453668770955282) (lf 927841584031465526) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724918087124272316468) (lf 91265370996744) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14429642887) (lf 1008913528579162128) (lf 945863679390810168) (lf 14429642887)) (node (lf 1098981675319459988) (lf 6862999526919656341528) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 53332555816989) (lf 9298239990318203011150) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315739) (lf 6272559594774731063308) (lf 16846315739) (lf 16846315739))) (node (node (lf 8117414157133615939724) (lf 810743601377476654) (lf 1044943972181147718) (lf 8117414157133615939724)) (node (lf 68723839311901) (lf 8264952078723155656732) (lf 68723839311901) (lf 68723839311901)) (node (lf 8929278100447367282850) (lf 860280998322323492) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067577) (lf 8560235083095773691916) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355835527) (lf 3326259) (lf 8117414159328276348964) (lf 13355835527)) (node (lf 1908901) (lf 1008926176385433690) (lf 1908901) (lf 1908901)) (node (lf 15772278987) (lf 1135039055815114796) (lf 15772278987) (lf 15772278987)) (node (lf 16980484325) (lf 127556167467096) (lf 16980484325) (lf 16980484325))) (node (node (lf 5570207763) (lf 3228021) (lf 8560172049193664806954) (lf 5570207763)) (node (lf 102816485367955) (lf 9297996761853464100880) (lf 102816485367955) (lf 102816485367955)) (node (lf 16443482261) (lf 9150593966940080570422) (lf 16443482261) (lf 16443482261)) (node (lf 139104664461493) (lf 990889780730806280) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 87971199107220) (lf 927848735823216664) (lf 134148203937848) (lf 87971199107220)) (node (lf 1107989974220062870) (lf 9150404799263056248856) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1843421) (lf 9298240000213807661152) (lf 1843421) (lf 1843421)) (node (lf 114852675792889672121417788) (lf 8707601870102859120652) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319055) (lf 927840490224205876) (lf 8707908158857985982556) (lf 1319055)) (node (lf 532543) (lf 927827290380304412) (lf 532543) (lf 532543)) (node (lf 16443613413) (lf 105014500982822) (lf 16443613413) (lf 16443613413)) (node (lf 1157563659344281824) (lf 7305649324896429572116) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 11476787339) (lf 3473729) (lf 990882084149723172) (lf 11476787339)) (node (lf 8633913991695749628042) (lf 6420151563962208682000) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15906611341) (lf 819754092523339828) (lf 15906611341) (lf 15906611341)) (node (lf 1974385) (lf 909804095508938760) (lf 1974385) (lf 1974385))) (node (node (lf 29138736029715) (lf 3416479) (lf 882803388063350834) (lf 29138736029715)) (node (lf 33538661834789) (lf 8855446040869469945872) (lf 33538661834789) (lf 33538661834789)) (node (lf 103367511432038939215052822) (lf 9298167921729048674362) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577650871) (lf 909830483788398600) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111123) (lf 89620667170844) (lf 8117459208518689669180) (lf 14698111123)) (node (lf 32439015923739) (lf 9150512885654113337368) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827035) (lf 12818513928) (lf 1827035) (lf 1827035)) (node (lf 139104127525053) (lf 801717703244398604) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 2214797329) (lf 1008913531129298998) (lf 2214797329) (lf 2214797329)) (node (lf 680003) (lf 9298167905236374257692) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 945860936517435434) (lf 16040911015) (lf 16040911015)) (node (lf 3244301) (lf 81369766494228) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155655) (lf 3408145) (lf 846758099712180244) (lf 155655)) (node (lf 6510092321) (lf 102265520652346) (lf 6510092321) (lf 6510092321)) (node (lf 1613893) (lf 819750793317302316) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 882810542271004722) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 3260741) (lf 9003001990056021557284) (lf 1155085)) (node (lf 59927477723179) (lf 7600743184681767469072) (lf 59927477723179) (lf 59927477723179)) (node (lf 1062970471896088716) (lf 837768491032854580) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 132507192107241) (lf 1062926485121237000) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10182836931262867980292) (lf 3383707) (lf 1062947375842525234) (lf 10182836931262867980292)) (node (lf 64324987412501) (lf 9298275985030361579536) (lf 64324987412501) (lf 64324987412501)) (node (lf 999917328870719638) (lf 1080977167783411776) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528306077753) (lf 1062952873400696840) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1286173) (lf 981891931620196380) (lf 8707773033276978577468) (lf 1286173)) (node (lf 103916399648939) (lf 9150548914451132366872) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510321697) (lf 127550328922120) (lf 6510321697) (lf 6510321697)) (node (lf 9335178535360133824700) (lf 8560090967907697573900) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597587) (lf 3359007) (lf 7231889378995314442276) (lf 1597587)) (node (lf 1466531) (lf 123156241842240) (lf 1466531) (lf 1466531)) (node (lf 581701) (lf 1135007169977434156) (lf 581701) (lf 581701)) (node (lf 16040960235) (lf 882810542942093372) (lf 16040960235) (lf 16040960235))) (node (node (lf 702640716170477700) (lf 3277149) (lf 8707709970787567370278) (lf 702640716170477700)) (node (lf 11745452199) (lf 819734300642869264) (lf 11745452199) (lf 11745452199)) (node (lf 7584096335) (lf 8855419039062914973748) (lf 7584096335) (lf 7584096335)) (node (lf 16577880275) (lf 90163711868936) (lf 16577880275) (lf 16577880275))) (node (node (lf 1677910023) (lf 878300893047848976) (lf 8707908135768241799218) (lf 1677910023)) (node (lf 134702322573477) (lf 963853888912719896) (lf 134702322573477) (lf 134702322573477)) (node (lf 67626072694859) (lf 8043744299713359953998) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056315) (lf 1098993765584617480) (lf 2056315) (lf 2056315))) (node (node (lf 103914654638229) (lf 4496818220) (lf 8560199085085080240196) (lf 103914654638229)) (node (lf 33539064504365) (lf 927827290380140572) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876163) (lf 860280997248581652) (lf 1876163) (lf 1876163)) (node (lf 2105535) (lf 7748515293456293724172) (lf 2105535) (lf 2105535)))) (node (node (node (lf 11074183301) (lf 3309867) (lf 846766893926121508) (lf 11074183301)) (node (lf 10846928735012479320070) (lf 1117005970372755534) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 860249) (lf 1135020364117164076) (lf 860249) (lf 860249)) (node (lf 110016824881924623630630956) (lf 122608834773062) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13892706439) (lf 3178861) (lf 1098971775351849002) (lf 13892706439)) (node (lf 32439284441139) (lf 8264952072126085890064) (lf 32439284441139) (lf 32439284441139)) (node (lf 14698569875) (lf 1116992771199598646) (lf 14698569875) (lf 14698569875)) (node (lf 136905641320629) (lf 846770192460890120) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 31338296188949) (lf 734172511369134104) (lf 909835981346619448) (lf 31338296188949)) (node (lf 31339772698647) (lf 8264952076524132401176) (lf 31339772698647) (lf 31339772698647)) (node (lf 1567320846489067548) (lf 8855446079352376918102) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 9298289549712696230074) (lf 8707529812508821061644) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270351) (lf 927837191689322542) (lf 9002956974950468698186) (lf 270351)) (node (lf 95509714816837451367415836) (lf 819740898383806492) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7047258149) (lf 882810541331480612) (lf 7047258149) (lf 7047258149)) (node (lf 8658034785) (lf 1098955282677694476) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1677860873) (lf 3178809) (lf 7748515306650433257508) (lf 1677860873)) (node (lf 58827831894059) (lf 1080987066810892384) (lf 58827831894059) (lf 58827831894059)) (node (lf 129206509461643) (lf 8043600166933097791534) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449960495) (lf 134148203995224) (lf 7449960495) (lf 7449960495))) (node (node (lf 10403094675) (lf 3375481) (lf 8560199070791429079082) (lf 10403094675)) (node (lf 133603213598867) (lf 1134986279256588304) (lf 133603213598867) (lf 133603213598867)) (node (lf 134154513055892) (lf 927843783054721082) (lf 134154513055892) (lf 134154513055892)) (node (lf 8121147479) (lf 107756703383560) (lf 8121147479) (lf 8121147479))) (node (node (lf 3959660571) (lf 1008913529116033048) (lf 1099005860212703288) (lf 3959660571)) (node (lf 35737953558553) (lf 9297996766251510611992) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103322218653) (lf 81370235961352) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067180253) (lf 8560036924712169029644) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1564827) (lf 1008913530995081268) (lf 1564827) (lf 1564827)) (node (lf 1564855) (lf 1134992876326354972) (lf 1564855) (lf 1564855)) (node (lf 15369543845) (lf 105014501244966) (lf 15369543845) (lf 15369543845)) (node (lf 3293443) (lf 6936741465019331723284) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1106053) (lf 3195157) (lf 891794095985967124) (lf 1106053)) (node (lf 10805780625) (lf 963877535123947578) (lf 10805780625) (lf 10805780625)) (node (lf 15369543813) (lf 819754091852234796) (lf 15369543813) (lf 15369543813)) (node (lf 136905372803303) (lf 105015977410616) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 80999653353768227677749252) (lf 3244363) (lf 6567806593440074252326) (lf 80999653353768227677749252)) (node (lf 59926403915789) (lf 9150269686876188377104) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302214671) (lf 981883680853590068) (lf 5302214671) (lf 5302214671)) (node (lf 17248952557) (lf 801722100888010760) (lf 17248952557) (lf 17248952557))) (node (node (lf 10537312403) (lf 89619861889040) (lf 9002857882564526833714) (lf 10537312403)) (node (lf 31339638464533) (lf 702645109048705048) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510288983) (lf 1008923970718318656) (lf 6510288983) (lf 6510288983)) (node (lf 113643749955258445950812216) (lf 107758045659144) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 51131384569869) (lf 1116982328255512604) (lf 1098981670956761148) (lf 51131384569869)) (node (lf 138001394393259) (lf 9150566928849641881624) (lf 138001394393259) (lf 138001394393259)) (node (lf 1153045214564941984) (lf 860268902083624972) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056879) (lf 76971719983116) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1409359877) (lf 3178789) (lf 8117333094534983532580) (lf 1409359877)) (node (lf 10773348923200854310916) (lf 131948912074816) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 729159) (lf 1080966172666970156) (lf 729159) (lf 729159)) (node (lf 16040943819) (lf 1098983325056270396) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154239499) (lf 3375457) (lf 8707908129171172032550) (lf 3154239499)) (node (lf 16040452263) (lf 981863889644126224) (lf 16040452263) (lf 16040452263)) (node (lf 794641) (lf 9298167918430513791028) (lf 794641) (lf 794641)) (node (lf 16309182643) (lf 945846087204503560) (lf 16309182643) (lf 16309182643))) (node (node (lf 10268893331) (lf 107212047908880) (lf 945859281344233528) (lf 10268893331)) (node (lf 134702859460757) (lf 1116976278525018136) (lf 134702859460757) (lf 134702859460757)) (node (lf 9224371956933029675210) (lf 8855419053356566134862) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255332411) (lf 134148203937800) (lf 8255332411) (lf 8255332411))) (node (node (lf 103914386137229) (lf 119857706909740) (lf 8707908145663846449220) (lf 103914386137229)) (node (lf 68723570860077) (lf 1116978477548273692) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892547) (lf 882810540257738772) (lf 1892547) (lf 1892547)) (node (lf 2023663) (lf 9002893890470824935436) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1105927) (lf 3359023) (lf 990882084149461028) (lf 1105927)) (node (lf 11745419399) (lf 1008923977362178134) (lf 11745419399) (lf 11745419399)) (node (lf 1663051) (lf 1008926169741606956) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314358828) (lf 111057050468426) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1140957193) (lf 3342701) (lf 8117414162626811232298) (lf 1140957193)) (node (lf 92484965266054652776169490) (lf 819734301314039824) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 16443482323) (lf 9150512902146787754038) (lf 16443482323) (lf 16443482323)) (node (lf 139104933028069) (lf 990885382684229640) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 48932092846089) (lf 878297595049787416) (lf 111056580591672) (lf 48932092846089)) (node (lf 93696104730989123407855654) (lf 6863008534118911098904) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709890977949) (lf 8855446081551400173658) (lf 123709890977949) (lf 123709890977949)) (node (lf 70926889492573) (lf 6936714439023520940044) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 778267) (lf 1008913530592428078) (lf 9003056054142271029322) (lf 778267)) (node (lf 139100905971869) (lf 9297978754052024352796) (lf 139100905971869) (lf 139100905971869)) (node (lf 7852564549) (lf 990896932388569124) (lf 7852564549) (lf 7852564549)) (node (lf 8657838145) (lf 9003056020057410568204) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2885787659) (lf 3473723) (lf 9002893903664964468772) (lf 2885787659)) (node (lf 102816082649227) (lf 1135030262339436640) (lf 102816082649227) (lf 102816082649227)) (node (lf 13624713357) (lf 1135002771931004974) (lf 13624713357) (lf 13624713357)) (node (lf 16175194319) (lf 747674506507681800) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161207443) (lf 3473785) (lf 1062942977796276266) (lf 14161207443)) (node (lf 8929061900174174208146) (lf 8855364976076177129488) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 48934106587207) (lf 1135009369000771642) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130791) (lf 5906038792) (lf 16712130791) (lf 16712130791))) (node (node (lf 3959644171) (lf 1134996726496591896) (lf 882808886963765308) (lf 3959644171)) (node (lf 66524816023605) (lf 1008889885857677336) (lf 66524816023605) (lf 66524816023605)) (node (lf 16980353181) (lf 105015977410568) (lf 16980353181) (lf 16980353181)) (node (lf 141304224719037) (lf 7231889365801174908940) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1564815) (lf 837769597188259894) (lf 1564815) (lf 1564815)) (node (lf 96718788228421268288241696) (lf 8043744272225569259548) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7986798631) (lf 1098983323579875366) (lf 7986798631) (lf 7986798631)) (node (lf 3416479) (lf 801722101290909716) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597573) (lf 3408153) (lf 1062930883168370708) (lf 1597573)) (node (lf 1335331) (lf 1080966176089964602) (lf 1335331) (lf 1335331)) (node (lf 127008023109831) (lf 1080962874132037676) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175145189) (lf 5906096184) (lf 16175145189) (lf 16175145189))) (node (node (lf 9887652997286160605188) (lf 3277139) (lf 846767993437749286) (lf 9887652997286160605188)) (node (lf 11068532865973856010252) (lf 6862891436130552741904) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1071978770998051014) (lf 1135006070465888308) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7852679251) (lf 891794094777597960) (lf 7852679251) (lf 7852679251))) (node (node (lf 10268876933) (lf 123158389325859) (lf 8560172053591711318066) (lf 10268876933)) (node (lf 64325524299813) (lf 8855139800492854706200) (lf 64325524299813) (lf 64325524299813)) (node (lf 5973401625) (lf 1117012562409111616) (lf 5973401625) (lf 5973401625)) (node (lf 136905775554793) (lf 108857557303304) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 85837127663780156267462668) (lf 95668450738220) (lf 8707908141265799938108) (lf 85837127663780156267462668)) (node (lf 9224227824150620029082) (lf 9298167903037351002136) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942181) (lf 860285394758287372) (lf 942181) (lf 942181)) (node (lf 1007679) (lf 1098955282677432332) (lf 1007679) (lf 1007679)))) (node (node (node (lf 2483134469) (lf 3309861) (lf 801730897383931940) (lf 2483134469)) (node (lf 15369412773) (lf 138549404860480) (lf 15369412773) (lf 15369412773)) (node (lf 5973270537) (lf 119852807749676) (lf 5973270537) (lf 5973270537)) (node (lf 15772246187) (lf 107764958036036) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301985295) (lf 3514795) (lf 8560090984400371990570) (lf 5301985295)) (node (lf 131403384971407) (lf 1134986279256424464) (lf 131403384971407) (lf 131403384971407)) (node (lf 50033618214931) (lf 837769590544482358) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936103172250681444) (lf 1062939679260966920) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12282159251) (lf 981874338628845584) (lf 1062952873400696888) (lf 12282159251)) (node (lf 1098981675319574676) (lf 8855220865286147522584) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9224371956382669815962) (lf 9150593980134220103758) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599019) (lf 1099005860212703240) (lf 16980599019) (lf 16980599019))) (node (node (lf 6936696433977169445004) (lf 136350381572140) (lf 9002920943954426413126) (lf 6936696433977169445004)) (node (lf 68723839311925) (lf 6715425576528734748700) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925283) (lf 1062954525352886292) (lf 1925283) (lf 1925283)) (node (lf 1958079) (lf 9002902897670079692812) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2617434119) (lf 3162419) (lf 7231970443788607258660) (lf 2617434119)) (node (lf 8486322024707295297670) (lf 1117010368419266646) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175328519691862294538) (lf 1117015860944044076) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 139104396091621) (lf 1098993770618060882) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 87970662170764) (lf 3482023) (lf 7305793452179133595690) (lf 87970662170764)) (node (lf 102816619602099) (lf 9297978747454954586128) (lf 102816619602099) (lf 102816619602099)) (node (lf 16443400341) (lf 9150566945342316298294) (lf 16443400341) (lf 16443400341)) (node (lf 136905641205941) (lf 97860293378056) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 84628054252200188107194376) (lf 837759151089598488) (lf 120952453791800) (lf 84628054252200188107194376)) (node (lf 855784546461073558) (lf 8043600154838469885976) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16980353243) (lf 9298239996915272777818) (lf 16980353243) (lf 16980353243)) (node (lf 68726792364093) (lf 738667310608580620) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 86441664369572614215221262) (lf 1135002774548742190) (lf 1098999263142838360) (lf 86441664369572614215221262)) (node (lf 138551150198940) (lf 8855274910680699322396) (lf 138551150198940) (lf 138551150198940)) (node (lf 16443580645) (lf 860280998456541222) (lf 16443580645) (lf 16443580645)) (node (lf 17249018097) (lf 738671706507608084) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 10403029131) (lf 3375425) (lf 7748542328248197529636) (lf 10403029131)) (node (lf 1053944579064422562) (lf 1135043458626453624) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 15906611397) (lf 9150593962542034059310) (lf 15906611397) (lf 15906611397)) (node (lf 16040911023) (lf 846753699786227720) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 9003056036550084984874) (lf 7748434236364146507923)) (node (lf 31339638579237) (lf 8265123208911926280208) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426781003799) (lf 8265123232001670463546) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577880247) (lf 134148203675656) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550643867) (lf 878300893853155356) (lf 9002893916859104002108) (lf 12550643867)) (node (lf 11511308765289750364184) (lf 8043708241229526974488) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 778327) (lf 108858027065352) (lf 778327) (lf 778327)) (node (lf 139104664527069) (lf 8560054939110678544396) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 2214830097) (lf 963877534855512118) (lf 2214830097) (lf 2214830097)) (node (lf 565315) (lf 9150566931048665137180) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 93464864161834) (lf 15638257863) (lf 15638257863)) (node (lf 3293449) (lf 801722103438393364) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204363) (lf 3391773) (lf 6936723459416915230756) (lf 1204363)) (node (lf 417827) (lf 113262784528448) (lf 417827) (lf 417827)) (node (lf 963883583311200390) (lf 100059853537324) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925227) (lf 127556167467064) (lf 1925227) (lf 1925227))) (node (node (lf 86321394720901) (lf 3359067) (lf 1062940778772758566) (lf 86321394720901)) (node (lf 11142112669538808283150) (lf 8264843985735028801552) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8781650092016033906830) (lf 9298086853637220974644) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 1062930883167813640) (lf 16577896691) (lf 16577896691))) (node (node (lf 12147990677) (lf 734172510832263184) (lf 9002902918560800620594) (lf 12147990677)) (node (lf 103915996995749) (lf 819738698689380376) (lf 103915996995749) (lf 103915996995749)) (node (lf 66526963769369) (lf 1135030259721961536) (lf 66526963769369) (lf 66526963769369)) (node (lf 140754200477940) (lf 1098987168514752520) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 121506572230805) (lf 100066497314860) (lf 891820484265033796) (lf 121506572230805)) (node (lf 35738222026805) (lf 810733698323677212) (lf 35738222026805) (lf 35738222026805)) (node (lf 106994141370981130044981282) (lf 945860934504169484) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105595) (lf 8560136003903971360780) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4630814725) (lf 3309863) (lf 7748434241857140441124) (lf 4630814725)) (node (lf 30239724199943) (lf 1008919577168183374) (lf 30239724199943) (lf 30239724199943)) (node (lf 565257) (lf 138546787123244) (lf 565257) (lf 565257)) (node (lf 62129722662957) (lf 1044942872669577284) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 13892722831) (lf 3342691) (lf 93464394399786) (lf 13892722831)) (node (lf 16174669969) (lf 810727102059282448) (lf 16174669969) (lf 16174669969)) (node (lf 14698602707) (lf 963870381587300406) (lf 14698602707) (lf 14698602707)) (node (lf 13724936101522781798452) (lf 1044926379994693640) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14429905047) (lf 1080953530431176720) (lf 107758045659192) (lf 14429905047)) (node (lf 1499191) (lf 810731500105793560) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 8265123247394833252438) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315707) (lf 666609714423037964) (lf 16846315707) (lf 16846315707))) (node (node (lf 8117414155484147122316) (lf 819750800632234030) (lf 1062958370959065158) (lf 8117414155484147122316)) (node (lf 33538661785629) (lf 8855247889082935050268) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876069) (lf 860285396368900132) (lf 1876069) (lf 1876069)) (node (lf 8658067569) (lf 9002956940865608237068) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11208417415) (lf 3424565) (lf 8560136017098110894116) (lf 11208417415)) (node (lf 15570616484) (lf 1080983768276009050) (lf 15570616484) (lf 15570616484)) (node (lf 13893197963) (lf 1135043453861691436) (lf 13893197963) (lf 13893197963)) (node (lf 1135039063399416036) (lf 127550328922200) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 3422740499) (lf 3277173) (lf 8707746001783609655338) (lf 3422740499)) (node (lf 133603213615283) (lf 927820693310537744) (lf 133603213615283) (lf 133603213615283)) (node (lf 16443285653) (lf 9298167919530025418806) (lf 16443285653) (lf 16443285653)) (node (lf 16980549813) (lf 1044932977064558600) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268885140) (lf 963859940656201752) (lf 1044956066809086008) (lf 10268885140)) (node (lf 9076653868811560468630) (lf 9297978751853001097240) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980386013) (lf 9298276029010826690656) (lf 16980386013) (lf 16980386013)) (node (lf 114852565098911132447113276) (lf 9002749775282748817420) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1564833) (lf 963877534721294388) (lf 9003074085033454960744) (lf 1564833)) (node (lf 516155) (lf 981870486714056732) (lf 516155) (lf 516155)) (node (lf 15906676933) (lf 860290894061338662) (lf 15906676933) (lf 15906676933)) (node (lf 3162371) (lf 738671708655091732) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11476885643) (lf 3506497) (lf 1044925280483475492) (lf 11476885643)) (node (lf 33538124898341) (lf 6641512492847125954576) (lf 33538124898341) (lf 33538124898341)) (node (lf 129757137682628) (lf 8264961099116549947444) (lf 129757137682628) (lf 129757137682628)) (node (lf 7584211053) (lf 945832893064773640) (lf 7584211053) (lf 7584211053))) (node (node (lf 29139004497941) (lf 3473789) (lf 891810587452309554) (lf 29139004497941)) (node (lf 33538661834773) (lf 9150593946049359642640) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804116164807) (lf 9150666026733141884986) (lf 135804116164807) (lf 135804116164807)) (node (lf 9150697582724241866934) (lf 945859281344233480) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550627467) (lf 107212853215260) (lf 8560181066288524214332) (lf 12550627467)) (node (lf 67623924949035) (lf 9298086838244058185752) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827031) (lf 6376062984) (lf 1827031) (lf 1827031)) (node (lf 9445872513900345131228) (lf 6936777489418304241676) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 4362346521) (lf 1080963977066709046) (lf 4362346521) (lf 4362346521)) (node (lf 1614019) (lf 9150666010240467468316) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 105014769680426) (lf 16577781959) (lf 16577781959)) (node (lf 3260685) (lf 990873288056438804) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 548871) (lf 3457297) (lf 9002857866071852417044) (lf 548871)) (node (lf 10805813401) (lf 107214866481210) (lf 10805813401) (lf 10805813401)) (node (lf 1459221259480481796) (lf 837765192095219756) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584161893) (lf 105015306551346) (lf 7584161893) (lf 7584161893))) (node (node (lf 15944059559941) (lf 3293509) (lf 8707908128071660404772) (lf 15944059559941)) (node (lf 59926403964941) (lf 8043465042451602014224) (lf 59926403964941) (lf 59926403964941)) (node (lf 129757137633420) (lf 9150422829054728552500) (lf 129757137633420) (lf 129757137633420)) (node (lf 16175194349) (lf 1098955282677071880) (lf 16175194349) (lf 16175194349))) (node (node (lf 10182836931263069331460) (lf 3408255) (lf 1098976173398360114) (lf 10182836931263069331460)) (node (lf 33538930286629) (lf 702645107706527768) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108007568553951382) (lf 1117005965339246656) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528305946681) (lf 1098981670956531720) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 33537050976269) (lf 1008895937198424092) (lf 990895278289256508) (lf 33537050976269)) (node (lf 103916399648923) (lf 9298122867041077215256) (lf 103916399648923) (lf 103916399648923)) (node (lf 106390194929471084095537184) (lf 129755190755336) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9445872510601273245884) (lf 846753699786588172) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 7158066364012550996100) (lf 3408159) (lf 7305676355290286866468) (lf 7158066364012550996100)) (node (lf 1351717) (lf 123158389325888) (lf 1351717) (lf 1351717)) (node (lf 5973270597) (lf 102258876825644) (lf 5973270597) (lf 5973270597)) (node (lf 16846266603) (lf 945860937725395004) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171471) (lf 3293533) (lf 8707745999584586399782) (lf 1171471)) (node (lf 11745452175) (lf 837748699420786704) (lf 11745452175) (lf 11745452175)) (node (lf 6510206993) (lf 9150566944242804670516) (lf 6510206993) (lf 6510206993)) (node (lf 16577880243) (lf 846766893925957640) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691192343) (lf 819744752043212816) (lf 882808885621522488) (lf 3691192343)) (node (lf 134702322573461) (lf 981868287690637336) (lf 134702322573461) (lf 134702322573461)) (node (lf 104575551798932480008470554) (lf 8265105228598277226574) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8389615707) (lf 120952453791752) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506840682645) (lf 13086752812) (lf 9002956971651933814852) (lf 121506840682645)) (node (lf 33539064504349) (lf 981870486713892892) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876131) (lf 860285395295158292) (lf 1876131) (lf 1876131)) (node (lf 2056439) (lf 882782498684698636) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13221666949) (lf 3375405) (lf 882795691481956388) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 1135020366734786638) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 729097) (lf 1008923970718318636) (lf 729097) (lf 729097)) (node (lf 13429734148749317144620) (lf 1044943978019749958) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13892968591) (lf 3244397) (lf 7231970447087142141994) (lf 13892968591)) (node (lf 32439150206995) (lf 8855247882485865283600) (lf 32439150206995) (lf 32439150206995)) (node (lf 133605361377491) (lf 1135007169977516086) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980549875) (lf 882798990016725000) (lf 16980549875) (lf 16980549875))) (node (node (lf 31337759285257) (lf 878287699444989976) (lf 108857557303352) (lf 31337759285257)) (node (lf 30239992635415) (lf 8855247886883911794712) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305051) (lf 9150593984532266614870) (lf 15101305051) (lf 15101305051)) (node (lf 2072701) (lf 6272631652368769122316) (lf 2072701) (lf 2072701))) (node (node (lf 516129) (lf 963865988708352046) (lf 1098989367538155594) (lf 516129)) (node (lf 103916399665309) (lf 8264961085922410414108) (lf 103916399665309) (lf 103916399665309)) (node (lf 7852630117) (lf 909832139095752740) (lf 7852630117) (lf 7852630117)) (node (lf 8658034753) (lf 8560280119092047478796) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 9739988966106397196292) (lf 3277113) (lf 882795692824231972) (lf 9739988966106397196292)) (node (lf 90067113590792198824411146) (lf 1080987068958376032) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634058124478159274122) (lf 8264961095818015064110) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449731119) (lf 1099005865245966440) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013707411) (lf 3408249) (lf 9002956957358282653738) (lf 12013707411)) (node (lf 6863008549520194945170) (lf 7896134284241535614992) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1098999269451923604) (lf 1008908577555349562) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8121147447) (lf 108856349229064) (lf 8121147447) (lf 8121147447))) (node (node (lf 6107144219) (lf 1080953530968047640) (lf 1099008059235991608) (lf 6107144219)) (node (lf 66524816023607) (lf 927825091357048856) (lf 66524816023607) (lf 66524816023607)) (node (lf 2072797) (lf 105014366601224) (lf 2072797) (lf 2072797)) (node (lf 139105067180221) (lf 6567806579146423091212) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1237135) (lf 1080962877555081268) (lf 1237135) (lf 1237135)) (node (lf 1564847) (lf 8043708243428550230044) (lf 1564847) (lf 1564847)) (node (lf 9003074085041038983332) (lf 990896932522786854) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3318163) (lf 765693306419363860) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 8560199058696801173524) (lf 1138821)) (node (lf 15100813465) (lf 981886984287633466) (lf 15100813465) (lf 15100813465)) (node (lf 1630279) (lf 837768490630152236) (lf 1630279) (lf 1630279)) (node (lf 16175145191) (lf 107764957872184) (lf 16175145191) (lf 16175145191))) (node (node (lf 9887652990688889487364) (lf 3342667) (lf 765703199876530214) (lf 9887652990688889487364)) (node (lf 59927477723149) (lf 9297843639466133225488) (lf 59927477723149) (lf 59927477723149)) (node (lf 43435743043599) (lf 1008905279020466228) (lf 43435743043599) (lf 43435743043599)) (node (lf 17248952553) (lf 81367618715656) (lf 17248952553) (lf 17248952553))) (node (node (lf 12147925139) (lf 89620667195420) (lf 7305793456577180106802) (lf 12147925139)) (node (lf 64325255864357) (lf 7895909108658213191704) (lf 64325255864357) (lf 64325255864357)) (node (lf 66526963769431) (lf 1117010363385823296) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643491687329514818043960) (lf 1044942872669356040) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 85835946946058649289785356) (lf 1116999920441557020) (lf 8560280145480326545468) (lf 85835946946058649289785356)) (node (lf 102816351084699) (lf 9298140881439586730008) (lf 102816351084699) (lf 102816351084699)) (node (lf 1153045214564941984) (lf 860277698176778252) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056863) (lf 990868890009927692) (lf 1056863) (lf 1056863)))) (node (node (node (lf 2483101701) (lf 3195173) (lf 8560054952304818077732) (lf 2483101701)) (node (lf 10773348927598900822020) (lf 131954482479168) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 860231) (lf 1116994970222805036) (lf 860231) (lf 860231)) (node (lf 16040943787) (lf 891820484734795844) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301723147) (lf 3408225) (lf 9003074048749571244070) (lf 5301723147)) (node (lf 16040452239) (lf 1008885487811002384) (lf 16040452239) (lf 16040452239)) (node (lf 925713) (lf 9150666023434607001652) (lf 925713) (lf 925713)) (node (lf 9224480056519836713138) (lf 90165859352584) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268893319) (lf 927831143100301328) (lf 103359999082552) (lf 10268893319)) (node (lf 134702322458773) (lf 1134990677302935576) (lf 134702322458773) (lf 134702322458773)) (node (lf 8191345281055680184474) (lf 9150566958536455831630) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255266875) (lf 1062970465587003400) (lf 8255266875) (lf 8255266875))) (node (node (lf 121506572181645) (lf 123156241842220) (lf 9003056050843736145988) (lf 121506572181645)) (node (lf 68723570860061) (lf 1134992876326191132) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892515) (lf 945860935041040404) (lf 1892515) (lf 1892515)) (node (lf 2023647) (lf 891789697939456012) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1006706695) (lf 3408175) (lf 1044925280483213348) (lf 1006706695)) (node (lf 15503581351) (lf 1080981569252753494) (lf 15503581351) (lf 15503581351)) (node (lf 12175328519692063694914) (lf 1080983764853276716) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 139104396091627) (lf 115461539430482) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10035172900632860393480) (lf 3285391) (lf 8560136020396645777450) (lf 10035172900632860393480)) (node (lf 92487031319406406334308386) (lf 8264961079325340647440) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 14832787605) (lf 9298086854736732602422) (lf 14832787605) (lf 14832787605)) (node (lf 16980582645) (lf 1044928579017981960) (lf 16980582645) (lf 16980582645))) (node (node (lf 84628054252200188107210772) (lf 878300893584719896) (lf 1044946171204288568) (lf 84628054252200188107210772)) (node (lf 93696104730989123407855638) (lf 819738699360550936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810651) (lf 9150593986731289870426) (lf 1810651) (lf 1810651)) (node (lf 68727329366109) (lf 7231862344203410636812) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 778263) (lf 1080959579020197934) (lf 1098993765584666706) (lf 778263)) (node (lf 103916332548252) (lf 837755296893321244) (lf 103916332548252) (lf 103916332548252)) (node (lf 7852564517) (lf 1044940127917113380) (lf 7852564517) (lf 7852564517)) (node (lf 17249050873) (lf 9003074034455920082956) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 5033271307) (lf 3506491) (lf 891802892078989348) (lf 5033271307)) (node (lf 129205167055019) (lf 1135030264486920288) (lf 129205167055019) (lf 129205167055019)) (node (lf 15906611403) (lf 8265069182209072152622) (lf 15906611403) (lf 15906611403)) (node (lf 16040943823) (lf 765688905285599240) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013756563) (lf 3506553) (lf 8560280135584721895466) (lf 12013756563)) (node (lf 8929061901273685835922) (lf 9150512881256066826256) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 65426915254355) (lf 9150512904345811009594) (lf 65426915254355) (lf 65426915254355)) (node (lf 16712130775) (lf 120952453529608) (lf 16712130775) (lf 16712130775))) (node (node (lf 6107389979) (lf 89620667007004) (lf 8117450201319434911804) (lf 6107389979)) (node (lf 66524279119897) (lf 1080947480969347096) (lf 66524279119897) (lf 66524279119897)) (node (lf 1826911) (lf 107764957872136) (lf 1826911) (lf 1826911)) (node (lf 141304224653533) (lf 7305676342096147333132) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8191210140627507527822) (lf 100066497396790) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11806492703664705601568) (lf 8265105201110486532124) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6912794663) (lf 860285396771553322) (lf 6912794663) (lf 6912794663)) (node (lf 3383707) (lf 7231925398996240449556) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138823) (lf 3424537) (lf 1098959680724205588) (lf 1138823)) (node (lf 303139) (lf 1116994973108994106) (lf 303139) (lf 303139)) (node (lf 118211393151111) (lf 1116991671687872556) (lf 118211393151111) (lf 118211393151111)) (node (lf 16712016101) (lf 12818513976) (lf 16712016101) (lf 16712016101))) (node (node (lf 86321394720907) (lf 3293523) (lf 945847186716295206) (lf 86321394720907)) (node (lf 1433647) (lf 702640711002193936) (lf 1433647) (lf 1433647)) (node (lf 999912930287337614) (lf 8265069185507607035956) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679219) (lf 81369766199304) (lf 7852679219) (lf 7852679219))) (node (node (lf 12147957909) (lf 123156241842243) (lf 8707746006181656166450) (lf 12147957909)) (node (lf 64325524299797) (lf 9150287705672744402968) (lf 64325524299797) (lf 64325524299797)) (node (lf 66526426882073) (lf 1135026961187029056) (lf 66526426882073) (lf 66526426882073)) (node (lf 141303956283625) (lf 990900775847247880) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85837127663781805736230924) (lf 98966985670700) (lf 9003056046445689634876) (lf 85837127663781805736230924)) (node (lf 9224227824150619963546) (lf 9150666008041444212760) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 827459) (lf 105012756152332) (lf 827459) (lf 827459)) (node (lf 974943) (lf 7231970430594467725324) (lf 974943) (lf 974943)))) (node (node (node (lf 4630618117) (lf 3326245) (lf 6936777502612443775012) (lf 4630618117)) (node (lf 15369281669) (lf 138551552344128) (lf 15369281669) (lf 15369281669)) (node (lf 7047012361) (lf 123151745286188) (lf 7047012361) (lf 7047012361)) (node (lf 9224444023324234301610) (lf 107758515585092) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731956875) (lf 3539297) (lf 8707664936990316838954) (lf 9731956875)) (node (lf 8781505959233624260750) (lf 6641611572038928285712) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12470512453668972421186) (lf 9150422830154240180278) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 112434676557187077582389300) (lf 1098968476816801800) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14429642899) (lf 981891930814890000) (lf 1098981670956531768) (lf 14429642899)) (node (lf 1098977826827436180) (lf 9150368770466037219352) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810525) (lf 9298167932724164952142) (lf 1810525) (lf 1810525)) (node (lf 16980599003) (lf 1099008059235991560) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117288054694580748428) (lf 136352529055788) (lf 945864779305205830) (lf 8117288054694580748428)) (node (lf 35738221912093) (lf 6862999529118679597084) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990851) (lf 1098983322371915796) (lf 1990851) (lf 1990851)) (node (lf 9445859000902036996286) (lf 8560199054298754662412) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4765048839) (lf 3227955) (lf 7305757420083579682852) (lf 4765048839)) (node (lf 1368229) (lf 1135024766928781398) (lf 1368229) (lf 1368229)) (node (lf 99740291233317385788735498) (lf 1135030259721961516) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177957) (lf 120959097602136) (lf 16175177957) (lf 16175177957))) (node (node (lf 1204243) (lf 3539313) (lf 7748515309948968140842) (lf 1204243)) (node (lf 100617462112403) (lf 837748699823554576) (lf 100617462112403) (lf 100617462112403)) (node (lf 16443482309) (lf 9298140897932261146678) (lf 16443482309) (lf 16443482309)) (node (lf 16712114357) (lf 846774590507466760) (lf 16712114357) (lf 16712114357))) (node (node (lf 87971199107220) (lf 89620398735384) (lf 127550328864824) (lf 87971199107220)) (node (lf 1107989974220161190) (lf 8264961083723387158552) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832853149) (lf 9298276025712291807322) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672658419772) (lf 8117306059743079727116) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1319067) (lf 837768497676632116) (lf 1062977062656868440) (lf 1319067)) (node (lf 138551150149788) (lf 9150422815860589019164) (lf 138551150149788) (lf 138551150149788)) (node (lf 15638241477) (lf 765703202493775910) (lf 15638241477) (lf 15638241477)) (node (lf 17249018081) (lf 6936714443421567451156) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11476770955) (lf 3408193) (lf 8560199067492894195748) (lf 11476770955)) (node (lf 1053937981793255562) (lf 5756068777307456864272) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14832672909) (lf 9150666020136072118318) (lf 14832672909) (lf 14832672909)) (node (lf 16040714415) (lf 882782497342062600) (lf 16040714415) (lf 16040714415))) (node (node (lf 1220629) (lf 3375485) (lf 9003074050948594499626) (lf 1220629)) (node (lf 31339638579221) (lf 9150566924451595370512) (lf 31339638579221) (lf 31339638579221)) (node (lf 103366625961301253300994070) (lf 9150566947541339553850) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577781975) (lf 882808885621522440) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698127515) (lf 819744752848519196) (lf 7453376421863937851452) (lf 14698127515)) (node (lf 1531963) (lf 8265069170114444247064) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 122608834625544) (lf 778319) (lf 778319)) (node (lf 139104664527037) (lf 8707628891700623392780) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 4362346525) (lf 981884785264377910) (lf 4362346525) (lf 4362346525)) (node (lf 581699) (lf 8855446047466539712540) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 846770194809847850) (lf 15638257831) (lf 15638257831)) (node (lf 3178765) (lf 8560090972305744085012) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335435) (lf 3473693) (lf 6567806592340562624548) (lf 1335435)) (node (lf 1351843) (lf 117660831105088) (lf 1351843) (lf 1351843)) (node (lf 1035941177349128326) (lf 1008906378532012076) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742795) (lf 127550328922168) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731940485) (lf 3391835) (lf 1098969576328593446) (lf 9731940485)) (node (lf 11142328850567594852366) (lf 8855139796094808195088) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 794703) (lf 8265105214304626065460) (lf 794703) (lf 794703)) (node (lf 16846332147) (lf 1098959680723648520) (lf 16846332147) (lf 16846332147))) (node (node (lf 12147925125) (lf 89619861700624) (lf 8560199075189475590194) (lf 12147925125)) (node (lf 103915996995733) (lf 837753097467297816) (lf 103915996995733) (lf 103915996995733)) (node (lf 8120901657) (lf 1117024657037197376) (lf 8120901657) (lf 8120901657)) (node (lf 136905708437736) (lf 111056580591624) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 103914386186381) (lf 102265520603180) (lf 8560181070686570725444) (lf 103914386186381)) (node (lf 35738222026797) (lf 819740897712635932) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892581) (lf 105012756414476) (lf 1892581) (lf 1892581)) (node (lf 2105591) (lf 8707709956493916209164) (lf 2105591) (lf 2105591)))) (node (node (node (lf 10000375941) (lf 3326247) (lf 801730899531415588) (lf 10000375941)) (node (lf 56628540203047) (lf 1008919579315667022) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047159877) (lf 1008919572671741996) (lf 7047159877) (lf 7047159877)) (node (lf 68727060930605) (lf 1062957277017636932) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11745222795) (lf 3178857) (lf 990885382684344362) (lf 11745222795)) (node (lf 1974417) (lf 7600869285471334072336) (lf 1974417) (lf 1974417)) (node (lf 16309215443) (lf 981884780365217846) (lf 16309215443) (lf 16309215443)) (node (lf 13724936103172250566708) (lf 1062940778772611080) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 7896026202252887867526) (lf 1116982327450206224) (lf 1044942872669356088) (lf 7896026202252887867526)) (node (lf 31339772796967) (lf 7600869289869380583448) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057693) (lf 8855419057754612645974) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250203) (lf 7305577262904345001996) (lf 16846250203) (lf 16846250203))) (node (node (lf 8117414157133615890572) (lf 837765199141748782) (lf 1098987168514900038) (lf 8117414157133615890572)) (node (lf 68723570810925) (lf 9150395794262824747036) (lf 68723570810925) (lf 68723570810925)) (node (lf 7315726437) (lf 105014366765092) (lf 7315726437) (lf 7315726437)) (node (lf 8658067553) (lf 990868890010189836) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13355901063) (lf 3359031) (lf 8707709969688055742500) (lf 13355901063)) (node (lf 1400875) (lf 1117012567442522202) (lf 1400875) (lf 1400875)) (node (lf 15772377291) (lf 9297969756748374245422) (lf 15772377291) (lf 15772377291)) (node (lf 1957999) (lf 127558314950744) (lf 1957999) (lf 1957999))) (node (node (lf 3422773267) (lf 3309941) (lf 8560181056392919564330) (lf 3422773267)) (node (lf 102816619585683) (lf 1008885487811166224) (lf 102816619585683) (lf 102816619585683)) (node (lf 134155184259268) (lf 9150666024534118629430) (lf 134155184259268) (lf 134155184259268)) (node (lf 16443547829) (lf 1062947375842476040) (lf 16443547829) (lf 16443547829))) (node (node (lf 10738671766) (lf 963877532842246168) (lf 1062970465587003448) (lf 10738671766)) (node (lf 35737953558581) (lf 837753097870065688) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101304989) (lf 12818571352) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792886373586534460) (lf 6272640659568023879692) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1826977) (lf 981883685752750132) (lf 1826977) (lf 1826977)) (node (lf 516151) (lf 1008892084880932892) (lf 516151) (lf 516151)) (node (lf 15906676901) (lf 882810541465698342) (lf 15906676901) (lf 15906676901)) (node (lf 3187075) (lf 8707601874500905631764) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13624369291) (lf 3522881) (lf 1062939679261392932) (lf 13624369291)) (node (lf 24741897609229) (lf 6715299469142098378768) (lf 24741897609229) (lf 24741897609229)) (node (lf 120959836651660) (lf 8855256909476329340980) (lf 120959836651660) (lf 120959836651660)) (node (lf 7584194665) (lf 76971719622664) (lf 7584194665) (lf 7584194665))) (node (node (lf 83417800140907063963435012) (lf 3506557) (lf 945853783786061874) (lf 83417800140907063963435012)) (node (lf 64325524299827) (lf 9298167898639304491024) (lf 64325524299827) (lf 64325524299827)) (node (lf 118211661586583) (lf 9298276008120105762874) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 103359999082504) (lf 2039929) (lf 2039929))) (node (node (lf 14698111115) (lf 927831143905607708) (lf 8707755018878469062716) (lf 14698111115)) (node (lf 94902964506261946789871642) (lf 8043744270026546003992) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827023) (lf 14965997576) (lf 1827023) (lf 1827023)) (node (lf 9445872513900345131196) (lf 7231925394598193938444) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6509830169) (lf 1116992774085738550) (lf 6509830169) (lf 6509830169)) (node (lf 1630403) (lf 9298239962830412316700) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 1044940128319766570) (lf 16577781927) (lf 16577781927)) (node (lf 3293453) (lf 1044916484390191124) (lf 3293453) (lf 3293453)))))))
set_option maxRecDepth 524288 in
private def p36497 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1df2957c40307fa1392617cc2f17c62f5c1cf8bac9a1f2dc45b1839f165933ce68783a119e54ab62b887cd0b0e20bc66252a3880218d42dd4c2fa54630ec1d08c2ea55700fc326439587c60e52954d24d040e07840dc52a785de009c136817d072d4a962ff85fb0f6d0b4610e82d0a5470eac1db8ceaa5431ce41ca47e18fa21f823fac8ab0fe94a7e05482a08fd717b434c83490b3a09243f588bca53b08241e5856d25310e5e1f18396a5370f8c39c8396a53305d40dd52978c6a020413c52958f761acc3ac4239843e178c1928238a527086c0368266a52319d433885baa51f086c036826a8b231f642c84841850e2102640cc81029a052479e4c819f1a051c7a04b49a40a1fda59ccb4f16722d2463d837119012d261b2836919252ce65a78b4916720d9c59e528d808a0482945c7a70f3a1c82944c7bd0eb14a1e0998506a50b00dc203528383ae4a060f08158a4ff086c038826aa4eb087c93a44078b92101a420c5c90c420fd410d806d006e2102443c8ab110d49f60eb81e102bd49ee2f186e0a4f3036c01c83192462489c08148119156204293bc68f0d121eda93ac041047149ce2ed87770dc149c6444881390e6204a937c5a90b561d12936c5a10b461d121f7c7bf07b608141dc83eea4d71f041f6525980da4962934c5c70ea2192a933c69701b2040c168926590aa202a931c8c70f9e1eda92ec1490205491e038826890ab23cc42a523f817a03520b0c1610b9e172c8d84161a0d6171c836415d82ba07640b0523d81e613221a7c3df069d1fce1ed87f285c7009c8fe82e306b148ae2be91ff004e05c40f7522190ea2136482884ca42707740f680d49c2b22bc40ec8fb103923d6099815e918f1cd439985ba9167059c29544998afe031c24c488b8e76130c298482f90fa203e45a88b28fe708141f847ef807e483c01347e78e6205bc1c047e387c61d043f0c6690f6d1f7e2bc855f0b1917663678780837f1ab407982ea837b06f40eb81be8b7b20bc027c8f50fe50086027802122ae20d43f388870bae44f42ec83f5209600f4445404f8042455c2eb913d0bb2412c01e82170baa456c2e991590b7a169c2d0822d045e0a043f7923e80431814932825d1dda491c92e914d004242f40389265209616f493185dd22b2484c11688330fc6203c41887e1118e20b43ef88910fba187c91e915b009e19fc322404f8c3e085c1fc8e151c321d3c3a89155099613648a88ffb0d2a036c91592210632013c0b384ba80433bb492392630bba456492e914d0b4e1684152802104ed484e2d385a105021fbc90990bca4c7498c77652659dda1794931c44322791c8e39c87b68e3f1c8c3cf871ea48f00c40179247227949863e8877ca4bb48f48ad85bd24ba44f42f285dd20964564234846d22aa3e343a7828d0cfe08b42c9925fa49220c292ec4431dd9496e3a7864aa4b300ac066808e8043187c01052578e9e1af292ac217006a0a3411852538c3e191a928c3f5080d493e3a88592a49b081c0ad524b814a06640d181eea493238c463523f85160c0c91f90bca48f17948255245862a490e3a886bca48308340af523f84f244bc1c29100a47b178440ac815227948ee44387e7247320d411652378fc6237435e484184d621043ef8883080d48d637d813d06b1222e2de8406902b10f477640218bba45642f2904b0fde175c8ab85bd0b3e01a41fc867f0042191c42b84528fdf0a0414690bd00ee3e32010c021002e1224245841f228d1fb644588f3105904962e6803b080d013e0828103001607cc0928193103620743f787ed104a20540ea804f02a548ce06d8104a463173c18c8230a45f1bec09e8506a45b07e40ea8587104a2414456522b842e135c265915b22a20c6406d823124530414913c833244b233c40752218b9600d410b83f92442456c18c8231105a20c43ef87e111161fec46384532447023c2548646a4430fe426884d722a24554291818908aa024c44588f30fed487e38a87170f6d4876388921b903222d447752198e6e14c2326c077014919262bc85908b2719342c98648a42f187c325521580ee484e1528276a423048400e920f01a60292907c0e501c607ba3c3c85511e6236224cc67709311e163c2879d0f0d47ce112832723e548360988156907f15fc24c47eb8fd620fa905c8f31115482619792078bc64802902c8f3108122563f18894a4072234471889290af222c47988c4907323cc41c484390ae238c4215201843e08e2403c8d5100d47fe09b813b004d47f609c8135004d47ee097812d004d47e639b81770a6147de2bd8459093107460e881cb0e520e0c3ad91f590d2241447b4cc587b60fba5adc089019d2d3e5ad8cc506de0d8c5a74cc596b633141b08b7096b70db41af836b16b547ce07386a305d547c60ec81e1037547be103813102bd47ae0ed81e3037547a68b08315209945c68f4916d088a45c28f4c43d08763c0a116c2170459441e11085ab05c20952821d043220e47a2886cf7d1e9a0c0c7d05107a3d6418417a910ca087441c18582f3060e410a8f6c7a50f3a05d41ca51eb85f20c3c81b51e9a3d2441e88382ff062a40d2883d05305f6441a8f4d04521f20c0c89b51e7a26619fc89a51e580b201740f751e3826205728f0d1e123c600ac0178f38a3c7478474480351cd147860168033007239aa8efc20507d9) (ReplayFast.packedGroup 6 0x4d863a08396a6bf1cdc2a58782a6bb1f4c2ae535b82ca0e840c9531787764c5a9acc3b7182d329e99b85370a761e0c39b8ca6a6af05949aac72907054d063ec858ea67318ac13a5337a6820afc9a09339266e32ac9a9c7d90fbd4d463e0934f998a1d6c9a6c8dd10ed4d2e4398528a69309841c15341a6724c249a045658fa615929a0ccaf268232aa9a3c11302b94d1639b934382ee4c1a9a0d339096212945648c9b267f0824050923ea67b028c08d81b6a6771dec2c4533987ae4ce465585618fa615842c45339895632bc15f9337895a2b2299ac7d325ad4cce117883711114cc61f6881902a54cbe8fe835aa65b1d0c29a532b82620d62172c73d02f20b941cc5329830214ca993c81d104d4c964118900a64705bc3988382a6433dc414690eca5db213443492ed053d4c7e363877ca63b05bc295531b83b6079c0ac531982620d6a98bc7c119894c562fa8494a62705dc29953118c021082987c1e301a94c360b3853d26171c9c29553098416157c2c5530788b214ca982c5cb26070a3492a9301a4be192a97fc207022606da97ec45d01054bee22c849883a31ca43ad81d111ee213414f52f988b24bde0c087430a654bd63d68508a5e707dc978c7cb19894bbe1088648a5db1e441c145658aca4b52975ccc5052a212c43d52e98f9a3312973c65b0db21df2972ce1503254b8e3ee880b02054b860b38192a5bf005c13c52dd817a4b4296dc7891989235e43f88d6a5b308442c752d78422157296ac20b0b1d206640c887ca5a7157c0db52a7841e163a94fc895110949e639385289167329c22688b2a4d7079c0af48af91ba22ba933c20f0c91491e33692d1248e20fa92ec8b91159496e03d8081107d49660ea88ba8b3b233c2ce52578136009a925c66d0d21491e653844d0e4e22ca922c7bf246314fc2c3522d81e61ab417652158eb2171c3ad5211844a4a9a8efc03f24212d6e01f924a85c70f94171490b8ae248b23f5c2190fd5242610e9266920f00b492e49058b8e495a481c5cf248923ee2e3925a91f307d45ad455d8af215723f0c7350fc123ce1f0929e91d70f6c93548e3842e49e2203c3f5080d23563119246916b0a1c92c48b38ae622ca455c039246117663e785d89143088c90a42cd843a0b32114c21704510fc61ed83f0853f0f8414f426b843609aa134c21b04d1115e1fc84568493086412442478432091a122c21904890a861f082a0853b0f8414e445387f2114a1a6c3df06990a8e1f082a2845f085c117422b842e08aa133c21b04cd08c610b823085a7087416942cf843a0b3a440c3db23bd0fb61ed83ec87d70f6c1f543e987b60fa225cc3fb097112de1fd84b68a4f15cc293452b8ae614aa412c881104921fe440887e83ab22d40ea4821916a2082439c8b51141202645a8808903322d440c400b90e6002a41bc873106d2006439880090b721cc42d47e591561f92453c8ab114d1ffe45587fe912f22ac44b48d391aa234a428c8d510a1212e46a884a90bb23ac42e489991d6226246ec8fb11f1227e47d889e90d723ec435484991f6212245cc90511711fa648287e8913b241444e4869920a21a242fc90510bd233e46788dc914b233c4524871919e21c2433c8cf10cd2236471888c8ff7238c3fd482b91e620aa3eec8f30fb9224647988908f37242c3cd48bd920e1e6a45dc9090f3522e6481879a8b3b22ec2ce482b91721672414c8bd0b39075641481d4904b20ac0ea47e9904a0752005c7e900151f963f2800a8fbb1f74005437f87ba0dfa1c0c3dd07010e0e1ee83828a5315cc29444f98aea13e227bc57509ed13ee2ba84fa88a30fe4228445587f21152227c3f9089d12ee1fd84ba8b0f15c42c352c984464b222c6c2050b194ae61f192b8a43315ec90c45918af21642943c57d250d4a8e11192a2a5430f8c950529d81424a723f9c7cd0fe549fe311927ea47b1ab491e412587ea049292ac5cb24a91f7e10587de8fcf0f743f3488b8af6222a8fcc55923f10ade1f382b6893b15fc24e4273844609ca13bc22304ed09d611182748a5b15ec29644678802119a24bc57f092d12562bf8494893715fc24d435787ca0d5a1adc3e506b50d761f2835c87330f8c1cc439387c60e4a1c8c3e307210956110825484f3088c13c42e7844a0b9a175c22505d5132620184c888430ffc210450b8afa142a284c57d0a11141e2be850686ab0f941aa435987ca0d62177c22505dd0ba611282e885db0894176427b844609ea211c3ff0845107e1ff841e88370ffc20d441d87fe1072281c57d0a0514162be8504a5a319b48fb45358af614d2298c57b0a6114be2bd852e8a6715ec299458b8af2162a2c4c5790b11163e2bc858ea58b0ffc962529784464a5a917c57d245d06fe11281bea46b0f9491a52cf8baa1b82932c0d905a24994082481791d6205a966c11302b1209e41381d4913722d444d486191d62182965c6bb110e237a964c2a700f609da963c81111bd4b16030860108454b0e06180bf004d4b061f286f102620d622c6c5710f9a161a2aec55d0b194afe62c84a518854af639b85590f014aee0fb83a102ca0642411c88110454ab610292aca5731ce41c952b78cd619a42dd52b587ca04c41aa48e991d623a2959cf031d06061c74d4e99a5663a640c5818d1cd13a6674c81871d014ace7488e7503123c02958c79f0f4e)) (q (ReplayFast.packedGroup 6 0x48042d085df04ea37ac6ea942f03621df41e85431a6d6024aa17c6391bda1eac1f187a51bba1dfc17f875106f23222a16c06d0125481e5a58db9008a481aa05c3e307ce187430f827b010237826f2c3790c424a3a3fdc7fb10612d2e6b48de5169611046ef4b4ba81637645a583011b460c0ca0f542b836e0f3aa14c1b5030e509e5dc8bb707462f02a12c3e307a1508e03b8272a84300e40819227a44e08baa0fc4dd1bd9507626e871c9697505c5a5541b8bea1082a0bc1e903ba057a5a5cddb282e37945a58ddf088235a2a0cc14b02052d2e6f283e516721eac3d281dd03ca137436784d709a2368c6f3858f0a62052c5a1cb45168614e45a5541787ca376c59c94158f4a1ec438e5413919e1aeaa05c3e307ca0ba417393a10d46035c6d18ded063200e42e7822f106a20cc40888cf0206502c0a086ff1672376aa08cdeb051a3642a07c6970d7550363bb83d0a8170f8c1f282e90d261a8c35d8deca813045c0ad44f98a2e13e2a03c3b511d50f761ee87291171501642f8874a6cf1aac9b354038e521d6aa00c03904514ffe3ec92d8a7fb1b1c36c9290a7f71e7c28453f98f4219229fbc13302b14fd60508209037516f62de822ea7e706043a18530a7e31f3c367871c915f1efc45753ef8fae1c729f6c0b70172009a9f5c55f25ab1f5c96a53e9841e4d729f3c1650e520e029f2c7d70c914d5e1e1826126ad4f8e29f819289f304a437284f8a7c30b0c9efc6b106712c8e2528b22a7bb47f401382d706b11fbe03b82230fdd31c62558c70a7b712ac24f8beaa5cb07e40b3853b25ca161a99bc1f9266d351e6a391630e0e47726a3c7030e12459a5c0cd471726144c5c04d478a2a147c6a353d998aa147c59453d78a36146458b4c51831606347a04ba7974e314429d8bae974f14e429f8ba69a9714642868d410a72352a5c2c51b17094f5609e850aa7a714e458c4b858a3214345c253d18dca1c32078c0f101da07ba9e5c1fd076a1f041b583eca7470f8c0ba81ee9a7305d41cb4aef95de128c2578d3895df2c042508aeea72305dc22f8532a59b01949ba412d840e04b496644f783c6103c24984f7096614ba974c569267a4e8c0134c71893e34e24a0c565128231c49e552bf84960ada954c111255131c6638933f27a131c699f8c709a6b09dc337939098e315946388cef894234d2638d3d10aca25049e78209257e12942b680a1253a035415c8cef014e47ac63882610736341c33192e9053d4f462b28941279e08246ac8c591a7215b4050929d057233f406a8c7704c2029c8f593650736347c974c84d040a21d497453cfa79e356458084a71a714f3e9e784b1095234d29e7cafd094a2bba9e6c677018e126a9e5d3cb15fa12ac58053cb895e12b46ac52fd81824bf2991c39f04c24c8a9e4c32326c54f1e30d825ca78b069490753c385e24e8482153bd87064ef466253c1840a09841cf873102de4ba41c193bd90d621da9dbc07726e718ac13b4941857e2502910d221053d2b661e59372957308149744941a77a4edc9de93c115c6081415d8ab91566250449f87d10cda1964348860f0c2a231c2b693450f062bdc1cd83cb25d22b6443a82610e6205bc4348382a78312b49de53458aaa4d129dec56505762bf468d93bd18e94efe32c8690a77709841cf8293108e212c426887b27754ef605482010aca31545348a6b0fa2128c69a866d0cb215b434893450c1e18546a788c70f060e6c1e58cf904c21cc40b7838310da21a4428887527770a7c3c68cc4a7734edc57e84a31a694ede256849f15dd4ed61af8ad2a66f0594398853b07064cdc0c953b38212045401353b1897a141a9d7c5db0dc14eb60288248a75718cc13c53a98e4e1d6a9d3d33703214e9609a8354a74705c408681b6a743039c173539f827a1422457c587115e1d620e8c26103a14e769ce84bd0f4e14c292bc403080214ba096c56903c204bc09692ff267a495a9cec4bd0a5e141c23091fea73711840bf8532a7330064090539788b21e743d0935b8a664d660f1883ea6834c940c95337904221ba923c03f014932ce0f18532995f20444224c87897a48ba564c209247d22ce56488b30412321c99b80a1195747ac06a4ca79f3603347804c9b84164d02649c20b0b15321e2b488b2982f201c06748b39592491c4598cab177f08442c548b3993632cc9238bbf192607dc99b88b3010a305c1db92e910fa20842558caf0fa219643c18ca70e724d6c64348b399262efc9ac8c9b1966491c5df8c9303ee4cdc974887d10e612ac65787d10cb21e0c2418ca70e4a1cdc4594c9b977e2b2464981f7262e21f4439853f19354e561db9380a727205c43c83f0a48f159c92353918c6a20fa9c7c5fd0841491e5df8c9303ee32cc98b887d10e614dc564855b1956326e2558caf248e127c64d5247817a491a9c4c7d30b114c1e39b930695932b249c484ad195612bc657938d8fb216229c5c4590b1616240eb879d0a654e26256855b19554e1e43981670e4e07542788528a65309dc139863526514e162ef9200a70713742435381998a4dfe0c9937d904221f29bdc567090d4de635386fca6ab05949aa537782e205cc0135355875e4d529bac12702a54dce0ba929aa6e31e7c1ad536f8f3e1e9c3c1536d8126192c9b5c80111994da637987b6a6cf1a9c3db53658cce0a7a9b1c0452401) (q (ReplayFast.packedGroup 6 0x306c1d186b6a90f2cdc10c83e307ca30746139485847e0994415544f966e0f9c12283651811510e3a886210c89240e1f283e327420bc401e8903289e23826c4c3e307ce510a481c3e507c64e8417894630d2647cc48186bb087a3622481c3e507c64e8437f831f28c6168c34985ab23e610f46c18d891ada186c481868b1b0d520e38286baa90310eca3f5445a88a20d2a3fc4491add51f61f183e70c56510aa3dc28d045923ee31088faa8f3148c22a5477906e08aaa08c22b1bcf497c3234da38cfe187c6b9c6472822233259bcde7085e379c59b8da3089235caa3ac3e7058151ce6cd827f1bf1391e03886230916114a6f3cde71b06379c59b8da30862391aa38c02f0459210e1bc8842a8df379442287ff2859378e01c8de31ac551b618783191b5151ae3aa9454a8170d945524e5581b60f8c1f2943d05de1a8c72a4e3180da01bc6fc940b1c6151a6187822e84d74814135546786d20dc460e4b3b87c60f941f38275167609ca6e7cdcf0b8a170c6e24dcf9c7617446e75465805e35baa31c3e307ca518607382eea437486c0a754138d2e504aa2fc7a50f62517636b871aa8b716c437054598eee5092a2bc1471acd514e1f183e51c8250d4702544380ee09eaa0fc06d011d504641b822ca8170f8c1f38ded8c6a020413d4deb913622ea6f3c259166d378e017802d1b4137866ea8ddfa58e241a6eac5c1060a37526eec577016a07526ecca7f06ce2a0a6eac697288536e63f288349b470f941f38d918c02018412a4d699ad2364473187051cb5364638487071ccd35a670b8e1d0e06388a59dc5a9002e095259bcd691bbe2cdc6dc8b3b006a364423c8deb0b96502c6ee8da324162314a2b864a9b4735a46ef8b371b722cec01a8d9108f237aca058ded08da37840008de71bb2378c6d14b3b9ad2377c1f183e728a637ac23c846b1b22378459d94590c3a188c13a8dd496773644a088d691bbe37646d18b371b722cec17882310b9e507aa2cc06f1ad2377c6f68de71bb2368c416920b1bc7115429184d31bc5504659b8db9282209fc6ea54539ad2377c59b8db916760bc4a298d9108da37846ee945528af50441408dd4a8ab172c118925f242d37766f68de71bb2368c59d874f1bb9514ea058b371b72172c6f68de71bb2368c59d82f1051a495441892490c9623ec6eec7551bb951461789333a6664942a27c837045d37b6a278d691bbd37766ee832d1bd9513e6ec84d91b45488e41688351062482c3ff92492446114a6b4c43d1ad151369be8190a89701bca24c8350ffe024aa23c0710c4611526edc77b03660f526eccdd9166e36e401c8b3b05e235a4a238ddf289220d44088103028e376aa24cb371b7200e459d82f12892500459b8db90b9637aca088dd504fe11e46c85449966e36e459d82f1045d511e59b8db900722cec17885d1288e20d41175447966e36e42e88039288b221c92854438e061aeaa20c3af184d50fe41988cf0d6d504659b8db9286e50bca084dd981b603646f18dd9287b0f8c1f2943b81e61ab4177542b845e48dc419540b8c42502c6ea4de984521fee3fd808e90870004001826b10860b4a5b1cd1f06d2330a59bc25b285650dc6ea8ddb16760f8c3d283e50f6237a459b8da3065e0c8c1948ded0e3637646ee8705185e0de465b811119d60d946874b37a85650dc6ea8ddb167607a41f181dd07ca03dca1d8b37064a0cac6ec8ddd06f235a40ab8147169a2c7c1b383b91a1e1b445b24b3781ee37a4a1594371baa376c0f483e30f4a07743d883e71bda1c6c3828d6902ae051c59b8b2d04c22d8aa1dc0f7285650dc6ea8ddb03d20f8c0ee83e71ad2055c0a38b5f16620984590543787c60f9ca11542b9bb62cec0f487a503ba1ec4a1b83290656368c6f6942b04b637a438d87051ad2055c0a38b70a85750ac12d8de8a857364459d94370652368c019832b1bda0c746ec8ddb05e21704a1554379b22376c59d83e303ba07941f28ddd286e50ec1978da3036a061c5cf8ba117460d9c1d18c2f0da22ebaa1dcd911bba50dc6ed83e30f4a07740f283e50f6250ec6d181b5030e2e7c5d18367185e096c38d543b9bda3644a1b8ddb16761e943d8825b1bd21c6c38283e3185e50ec0888b2ca86f0a3c1419436a8770f94a1ccc3b06ca308aa1bcdeb1baa50be1f183e7267150ae34b80d9284e0b4442c88551022236408183710d75509e1b38365240f040c96386ba969706b41e74b3d8bca49d259dd2071b462d2c6ee942f03d20f8c0ee8d6902ae376c0a38b3d16760e7c58d4b4ba40e509c5a58db903d20f8c3d281dd03ca0f943d894252856096c0ab8ddb079e2ce40db87790e3550ae3d583e30f4a49d41e785e303661df2a13c3e328560f44a158b4b1b7250cc6c88da307c607740f28ddd036a061ca13942f87c60f94a1b542b9b462d2c6dc83e307ca50ac6ee942f286f0c5c17e8ded1bb250d635182e8a85f2d2c6dc94331b22368ca158ddd030e07740f281b5285e2ee2a15d43307c607740f2877b285550be5a58db928660f8c0ee81e51bba50bc0da8bb7073e2e72a19c5df24e950be1f183a1076e303a903cb4b1b72011490393851bd5481ea1792071bda0f941f193a11bb21eac3d28639286637743bf82ff0ea232545e083a1191150cea1783e3079d50be90383e507c64e846ec8b4b1b7201143d587a507ce) (ReplayFast.packedGroup 6 0x533612985baa7a74f4ca668b890a7e2e3aa66c53b0a7a2e529b2c0b526c948260229208a6c704449b15221816a199c91054cb8f960faaa64c2050f9a1c9c29c83b5280e531e9a687589cbf397c2248d7ea98b233c46154c381ce4a3291ec4032479530618c822ea97f177c9b154bd8bbe52ee1949362a9731efc3af54b78dca04a43e3837107e221e440b889911d2054c27d84370e2152d63a18181072d4d3e3e08727269d4c460309310a9670f2495053d396224f4c58954b18faa1c82391c7d10e454c3e0eb930ea95f1f5c96c54ad84224f9244bc811112e040c28b84b8a9570aec13b547980de51e2a54c28d1155529e13f8ed0a94b529418183051d11529674683191d45528e2cd84baa4731ffc91c522380de187c91154a18bea107a94fc289253d527e91287fca93b0e1494b549b912e2162a4bc7d50e3252463d68690a8af0c541448230a88b0e1413c5443862e061c919540d8e6e14b29eac2a526e54cce2e2822ca53f0c4c0c3922904614a3e06680949c1701bc04742478bd201441234e09870a0bb2229c06f0c3e114a6e7c3171b12061c46f8811246536d63108287251d36ae36d877e9b4f01fc04083969b4b1bec9ea4d97806a00bc73b4d9581c20bec1699491046133ce94f9250976b52441174887865a0f8c0d89456899b36640928dcf110e36d46ca84cd05f60c046d544cd899a10e471444cd9b2a2cdc2668bb5067e510a266c03d0ba208bc41a8811105a20dc6ca84cd087236c2266c3f501b20414081818b099a10e472b44cd8dba1b5c42a81e90f620f9c266850719e6393c34d82d305a20de41d783a11bfa09ec6364cf387c6147c28a8cf29b2b174401e8da71c060c4c9994c7b8a3e2fe25dac3e303ba07941f28bb518f231ec0dc856b0746320a443cdcf1b3204946da85d1007a0f8c443943729320bc4a068da49b1b174401e822e910f36546c68d9701b20c044434def9bfe1c326edc3e31bb536d66da94989b6f51141184db59b6e369c18c8e0a9b4b36946da83011c1136962e8803d24a2222441b8def1b4a0a04a434def8602525c6f754998ba25222a4bc2812475373e6cc8125166e38146cd8dad1b9e394e19f8e0e9b9f036418080392926390471a8dcf1c4a525c7298228a92f0364416883510aa204416881050d36062c71984cd1c71373e01c830101b2524c7208dcf045e20d440881030296383a6e7c3e30b96373c71f87772486525605083d4a927173c34b822f05a2524642a882ca91f4c5c3f48874a70307dc9c04db786060c046db542781c2509aa43c5d1007a08b291dc5d1007a48ec92854578ef20f4aa13c69b097509ee59b821907c60f9c11f823d10521f7430e806904f5399e1f18c0f18220e845ce4e5384fa50dc6fc4e27874630426ffc87f11e1216e169885b105137ee3e383f09b670eec6184daf830a0f3a6cec32d07a52ed61f183e518f231ec1d08bb48feb166416841258fea04946cccdc5087a359a481c7dd1015165e3bf847b0f0104961f183e5024a055e17382e90022168c900412582ae51b42cb943d05e20c744818d991c1e36a470981251c193666481831d05e2055ca46946d0b2e50f459b82191b32366c7198e25286e0fec34a8d891bf22364310882b0bd2096c71d4d9985e22cdc10c83f51b3236bc6c68dab0d2a50dc3a88da50d7a188446c882b04b617a46d94d9987ea1e9431c87ab0efe0bc41f287b1007636746fd869501b63664a1b825b0e3637fc71582850ea2362471388d918ba521c1b38c249b333664092c1251b11389e1f283e718da509c6344dfb84b6394a6cec7a50c721eac3bf82f10f621814382871b1cce1a546ce8e27286e1d446fd828518b9399e35d8125824a237a481d48d0fea240c12d843b1ccd055ea4687f502ae240c21d9456a91b0f8c1f286a3064a0ba20abcd8302ad51b61f183e506464e826c1c25b0876343e21e8d8282af1ac40f483e30f4a07743d88d9b1c7e177ca1993c9063a36b47128e0f04b638ec38d8d6f02ae1c140a38d0e8b2f1fd42cb85c10b9a38ec12d8dc48b2f1fd41f183e51206170ca2b86a305de0ba4192832701ae165c6d054579ba6096c7334597807617242cb8b3704320f8c1f286a305d20bc41928d8f1ba236fca3e8dbb28ae202c2398dc700e21f740288d66a8af515c081490385863714a2983251c811fd616187f50ba2173c2e58d9b28a6390471f82f106420c9ca3e8e0f1c4a36b46fc80391caa09f4a0088351022040c0a58e34910f08bc41a88110206051c6b047f58fea240c443946c9c4718843234887807a388c18c822f106a049644381249c4700f499983e307ca0bc418682e90d46388aa36cda928da36ac1839489807a4ccaa36c3e307ca51b4351832105d151b601e8db728da4ccaa40c03d061a4cca72ac0d71ca9510e21c8e168feb240ca4082c31c76366c6d694892886032c161948900722cdc707822f106a1fd46b7948b80a2051c033548985e2513e18c9452a887490c71f83e7286e0b046fc867b05021884a08524387ce1a2c1604d898d2a490a481d481287a0f8c1f291f328c64e8434985b105e20c7c4818e3b1b3638cc7208e0f1c4a36241fd8df904fa08ac4168835106620c43fa88cf249235bc017944f1c4a09f472083e7058219ec34594431c7d513e59b805110720f8c1f280cb00ce513ca43836506e2)))) (q (q (ReplayFast.packedGroup 6 0x1ec13b53258e4e059c3ac932503214cc60949330963757bc1b8836d163557be590836f182157b61dd8ba8abd705dc2ab8532a627156498955e9a4361c32af3c38504e9579637383dcabc70b5491a55e1827a0d72acec4b1094a2aaa70ace150b0d5296a52959ca9732374a5c55df8f421eb438d55dd83ae14c2aedc51b0a3e356266fc37106ca337aaecc55b0b11575e07b84e6abab0b54a5955d383c20d72ae8c1272a9113ee37284faab9f049c0a7459d8b3a1af22dec5bd00cd573619b82db07a9572e2508d02ab931b9c1b487108dbf1b7cae3c4090bcd571628a8c4aab8712842558c3eab830dac1b28c0ca2c31d543a89160ab7f04f41ad55bd89562abaaddc02f006a3a12adccac7094632628e0cf33235a10ac8e055b787961e0aadac1d90c91565e25784a11555564eac99590a9eb03bcacb541f83ee23ae1dd88ea913f227c43b5239806a48e4a0f4091806a48e4048534182ce4d049d451a1a9ea468421a91aaa9eb10ac22091bca94b089ca528e9f06023b823f6c7ed08a9065e1c28336832b06540e081969b5700e411641c38ae253d49f141558f521e846d5415182aa070c0a855b399322b1c2538ca8ab6315a424255af870a0f52ad6cacd06c62af2ad5c7c7266156a65b7836f1a3d38261908e08ab4f458c779844322814cc60fe9330ab1f01d4ac755a58982009aad1c5550ef9567eacf95a1888e10e4754559f9d5e10f483352cd83020e6290ec6e7243a4b32aced4a51d6d566e68284a71a3156661f68dff0e21565e1c382ecab07205c43088e92a92053c182870c816700340594c23ab06308c1af8c3aab2b2ca42878b24ab27147428b8c46ab232cb462a85111895563e0cf80a4aaef00fcabb558dab1a563c75484271d55563e21a844120c51c0638088b8ab1b3abc833842b20dd562e1b38b1cab131e843d686d50c2e1c6a5a4c2691692507aac3c02d1d5156161c58278ab070d8c1b68c1cab0306cc274557f81ce0baaabed20f024155ee21b8443234120be2c6882f110155e638291d8a4bb1cc492e5577835a048400e80a4aaeb045c19d557384960d6a04ac6e70e21024604a8001012155c62538c40986305d41ca48d191d22342159c2b30cf10ea61d483b5073a30c21d4cc27075230f2ab7c0eb05d555b610481b4aad71a5cab4c0d905a5002608280090125559e06c951eaacb01f413b54fb87f653eaa08c5cb2821365634d8d94a8df0a3ca3742e38b6e0b8aa41c5c129051ad62e386b4aac700ec92854b78a2652da6c4c3171b11524e18194929b9f171c6e7528f80564a3a9f1c1f927c54b360fd92cc92130c1448455438be2550a4afc1f912bd54a629d9528a8f700d4a3d54a38072528aa83c5db2a0d1c8e1f18722a953085ca5454438066510aab0c03724a1557e2e492169bbb0f846ee4de5850a379299ec56926794b9e2b392e684d30a1c134553f827254faaaec3b725e5556e01793329b2f00f46cb53e7875e4f9a6f1c2271bc555662ad858aa723155c9c8531783ee4c5a983c555260d4d0e10788f4a50b155c9a148d587ea4a1210dc21b11a922ae10b88aa91031f3444051f98af647e2aabc9db093e278aaaac2250446554e1e8955187ae553e0ba83989b6f17446db426980da18841345451807a5142655c2091955553622e80c1092d4e7e37d939eaa9717c42f987b6aa931b9c1a7454d8a9a326a8d9d1b9236e148c8d94ae995d212b42518d2a95d32bd424f8ae8aa8f0c341888eb69d2b3aac773830d1d2946763d687a90d5e4ada699c05f08392bee57d843d0862467257dcf15084a3c32576c1e103b206da575caed15d6128c2578d3295d72bb457584a115f555163168466aa8718942e985ba95db12b4255849f15d9550602d81eeaa7f09441ad553d8946340aa9dc209017207baa9cd53b2a7a54e42178f0eaa7b54f4a9dc43d2a7554f6a9c8f08aa771124218919eaa7310ec2128f18aa6f07f40a7495f8a76161a4aec95d12be16eaa90c50f2a4154d6529851114d154ce33785baa71715249c5539583f21f349ca4db7807a36daa98c07704f154be3d087a90ef954b63e78718aa571b5c38f552982ce5492a93c1f9032154960fc8192aa470d9c1b28b92aa431f149e8551f8d2e0b423cac5290f2a1fa2a8ec6a10991546e06d9420aa331a8c3705229807248a41175517835a4aaaa8ac3851129544e2ed95118c56541aa51c30d045d51e629194a328f1543e00e80110149543629e8beeaa170bc4900550987961e0294fc039253d541e3bb865caa0b06b492354c180725302a0cc0db2831540e26484e4aa031b3c1eb480d809e2032a7fd2490c8553f603b8276a98b1aeca62860a9aab06b41eb4819829e20641f64bff9aaa2ffaa7dc0e10d36216aa7cc2bf0cb953de0c68092a9eb208c3cd46b58e9e1ad2a79c6950d7553c600e81209aab355429d8d5aa9df039c09054ed89b21202a75c62b04f153a610287cd07e220bc2c64413896a104c3ee54e78c561972a72c5c5006a08c2a71c523284d53862f1832b2401225635180e7064e0bb2203c61f11262254446888508aa0004203444f8c3e148c22748fb850e23eaa6fc0810c6a119aa6ec6a305d902ce00b80a4815f02bc05987dca9b74d343ab54d98bc649d2a6bc38507a1489e91380fea9ab0e141e754d38dba1e02a68d2c70d79533e1ac835b05b2) (q (ReplayFast.packedGroup 6 0x1636b20858c8f671ecc5e9839f17515ade3e58682ad6b05247fc56b18f421eb4b57c6d10e35163615f87a10f5a59343d6862505720afcb14865b2d961634b5a96b10c721e8432f87212d5e2e0443b887b2d82212446996b70dba58641cd96cd2d73146c59656b79ab21f2cb5b5675ac4e54ca2c6c2bf0f421eb42c6964dacaa33e6368871c98eb1f2c34188d725e130b61db83a118591ece1db83a1185516363d6862505720afcb14865b2d965ad4b5886390f521e8432f85670dba1e0438d83c92d5e09d443e887b101e234c63a858d2d7246ec3d9825d065213a423c964c8f6759d43d9931098eb31d462a8d592d4a33e43e586830892098476156b989562ff2b5ac7c72d625aac15f87ad2d6a0fc466283712d725aecb2896bcad6b1bfc15f96550f8e5ac432d82b92c52189431c87a90f42197c3d6887710f6212446996c717025ad4b5994cd076e1b742b396c10f025b3631286390f5a097410f8227063a0a54b0380850b765afc2fc8508ad8f0afc32d82b92c5218943d696c72d97586ca6781d903ce0354b64c099013e47f2a67d61b299d5336b0d813d2b7e57dca6656c7857e5ac4b5c86ff2caa5b168ab96c388923bb291cc27f24715b06b3a87b2ad730dc41b396b8ac6b11e427452a1a57258d4950564dac9a062480984491d2d59367e084491cfd1ece11085fb0f6619e4030964cad7f07640f380d4ad5f5aacb5796bf2ca230bc55c92f11ab15afe5e596a515720edca1c8b2cad5f0fa41f887cb2d5d5af61db83a1163d5aee58984ab16295ae65ab84ab16b15ad6b5a96b7888a1a0ab5ad5db16295ace28c93d8ad631e8496b56af97fa0edc62c56ad8c121a0ab55d67103fa07dc5894cfb99f60e8c1dd8bd299f733ec1d08bfaad5303cc27256a78e4e059c29e852897972f2c1b28b16ad4b548c66d4cef8a7a4ea2638cc7119de3562b41d68312d55a8e5cd836519c55a862ed9518ac1f1c4cb07569f952a2b92b4ec49f157d1c3e6ff870e82a3147c0a8569b95ca0f0455e5699858a22f443593e680af015c124415180ca0542b4bc11d037948c608e961c98df1eec28e9230952b2a5454b83af15ad23be4779354815702ac0548c6ead2b1e2c5c0564f82ce4dfa54ac3a307762a529e8cdff27a12f7629c8bdcab5b3fe487c830120895666acc95ad15c60dbc54155ad86d60db4546559991662af41b88a7ca76b4ed4ad68ae2a76b4ed41b6836715754ed69da88b29bb30b54b27839495a71b9c1b39598959b2b4c6ec837106d22b32569cae3151a0d945695693ad260ed41dd8a92ad272a841d98acaad23105c031568f893e2bc2a81c54f2a0554f6a9e8adea0df3abc218906ead1b03a426f568ba45a225427043c58eaa0f12b44c1d906b55a1e26986aea63f1ea43d0931e811f1ffc0474b0b961a0d9c5855685ac8e0d9c4a9568394660d945004b77895612845bb568194d2146c4b4567f8f8e0fb2b14c3ff2c5159f65ef8ce7075e3472b3dc6a305d558a620096292cf302f424b55998f8e5662b3bc0b900c5337e5ac836716dd2d8e66f8b62aceb01743d956738982141a8ddd1bb089210bc78a51bb9e5210c48dd5671840a07e40ff8b0cacdf54fc9ee51a1a3423caab36d39f170159ae2eb9614acd3007417655a9ab523242b33c5f90835599600d8017001a09448fe8062ac9b1eb4285964d080654ca5c2cbe50a76345a5c0cb8517010b8ea9f82e28f1757ec3c5566396da07cc5ef5661acbe5984535565f8a32597ab30c50d14a9597e2898a4cacab174cb0a563f8db254ba9bfc1f707664dfcb1f56298b5a58a23d9c7b50f521ecc3d09654a4f71a8c93d565d80ea01cc0f7565b80860292b2cc62f04ed595e03e81eeacab4a9412a5653863a0e62b28c2d52966593e0f08358abd3100c1fe84dea7c7100cad2525d888639fa90dc54f0a5923be8fa94028e5f03f40f987bb0d6657a2396c12306b916762b8925d12bd0a8e37383e1016a377442988ef11760a8c04a870d0e5a1cbc11f85c10b39242e29d81671215385629f8e1527c51c4690d8710ac9b12fc285564b808219322cbc7a90f42165ab24c3c705ba30c2ac1c1270dce560ab23c95906d227c2b22c3611839590e2568aaaac83045c0ae563f83ee0ecc1f6563d8b5616c433c55e9824e1b9caf4563b84be0e62b1cc36b11652e865d08b9d0742303a5d0c3b3073a2e82b1bc6e1208555961c99565072958d60be8276ac671964b18c5670ef937be1b893cb0d6637bab17c4bf0a0d58b632c877cac57078490c56298b6619e2b13c4c308b214b2b12c03f0241588e312865cac4305d41e382d50729587e050961d8ad206f2b0dc221044a0d5ab0cc7a90f42585e2b38780a74f4f9c1d78165274d58562f8861aaa6719cca99561385ba0e52b08cbab0776316ab07d5fb0b7558361b28c2490330dac40c560b87822e8ab04c6c527dd20660fe8818ac07092cb0156078f521eb425f86cb0d5d581630495f4903303f41d98818ac070b641ab56018f421eb4362871aabff12fcafec5070a0604ec20f55fb88060ffc2815439a8ce50e2afcc22508061ab42dd49b7936a26dc2dd49b1935e26c42dd55f785b20d62afac367012957ce182903e989757cc62a850d189557ce28c8513188d1e2e8ff85088e2712fc943470f8e261e2c3874591841e1642af8c5550a652aae24f8aaaabdf) (ReplayFast.packedGroup 6 0x349c2b98d3d149a1ea4a9984c324351cee39d873f0b755dae336883eac5b173c3a983152d9939263e8962c8e231e5c0e481cf0f1e1c4271ece49084a38f2bb4c0bd09355d9eb0a861b2ecb17d424d57638cda5852bb0c5f30de616eabafc31d24015d7602080a4aeb718a42dd57598d0e1edaa41c31129055d5e72e84471b095d5622284491af95d4e3ea8690aea31024ba4524f851e493aba7c62126010b3e34b8303059d5d3621d84391cb95d2e71e84451c6d12de34a85730aea12daba4d7491c6e35c62238d70ae9310f421c8d7c8a831d3c2a04e6580e601e441f4d25893634926c5ce651b155d1e3ec924a9ccb111c73257458d360b42ba1c61f08a94dce02485e52401496e336925b26e55d0625884a9192d5cfe36086cd2a655cf61f286f10f6d487628f921cae77147cae4573380c25ccab9cc20f0b155cde3d0849aa3cb479412a5735a1aa436c21b8ec6ae67180420f57318dee14229d5c38d27551aa69b382e88d4b1aa435287b6ae5f1bcc3db86a90a1503ee03380fb280147d68fa8382ae5b1a7c34e87b6a7a308043e393d107e15cae0fa83c30112064ab13c73b2c4d5ca639c8398ae4f0804b92c3b919895c8e100839f1989386e1dd95269c2f386c70b81eeae43174c30d571f8dda1bac2dd571d8dde1c6227dc1290a2e13eab81c2c1018e19dcb818498ae371f3c3be47f386e21fcab8cc77b036d5c5e27f805f08415c5619594d8ae271f5c2c457118232028c0de570f8032107ab86c62908cd5c2e2fe87b6ae13552c30d57078fae163ab82c221056d56e6adc84af09422afab81d297056d5476274951d09c1107602d841cae03080466252278072489ab7fc2010e1d4f1e11085af0b4e087c9e356fd88020ff42d985a50cba11f2b7dd6f109295be635182eeadef167c2d4865cadeb1bf43db56f388365bc6210805b107d389e6078e2718315bbe0fa83c301124d02a63c3b50f82531c9e556ed8c4e1972b75c56b0f095ba63d4879d0d214ef636e87848c271b3ca96460d8c26183446341c5873e09843e586632dd20a7c0e281cb27795ba6427884d10d621d41c181c125e124de39b8935126e1ea43ce82c10d225b9e3078615118d546e10793e4820f1744a8d4101820e000c08056e5842e01446dccdb9045159f606d80d9222133ee67d967c8f931f243df8d20ad0b2f7c68e853d1a2159566a68d5b0a7a2fda5e5cbcb227e10948a4548b805a522a6c4c5c71b11373e0198dce856718bc15945c38ba2170ab24c6392d0958be379962ea4f70c9493d54c38646530ab01c6852ca957de37a95f6aba31bd4b0155bf86d257422aec20f0ab951ee2e5947aa7231cf4b2453138e6e4c4a389c6f30e254e1e37d95be90b71cfc9c844138ae64e1a1fbc3f70825087610e885a912f036c44b539da4ae4e72acac6dd0675564e1988777066d5646ac895932b295b8e1469020adc31f142c34de9806a37a2a9ad6e12a6a25a2b70d6e112c6145c52556e18a3a143c4ae4c2d985a5b7eb7096dead83421cb608fcaadc30a3c142828b1e8d5b7eb6b8f4d05023daab6bc28d2dad5b760f08530ad8b5b14990c439088e3b92673d32119cd5b56b6e96d8a9a7084491f45fbadaa534a159c5fb05655b7681082871e955b6e1448f76adb341447c9827f21855b5e143828f20455b1eb6b96c6a6434c8481582871ea95b5e143828d1d41339e8768fc304fe41fa3d9c7b319cd5b5646b96b6a96f39e42148e82920f07f4a5b490380de240c483484597aa30e2047c08f10895b4e7cc905904fe432a527c967149e144453256d188ee1df28eec5c523b9170e2e485c3210d5b3e2e285cb0ba246b2203c407284d5b3634a86bc82ab1ea43d0877f02aa1b2495b564d87425932b65d00b087a3a6a2cec59d1d8e10ec767459d88921672b63ce6f050239aa5a8c36716a15b0613f90f2a94f3a14a538eb4a6430a0499056bd9fba051c82550dda0d6437413e9172ad7747ec0af567184fa462a151c2a32ce15ac614693009bd301b413f8de8ad5700e474956a58b9608bab42c5c902c15a0e7829195088645ca673cce717bd59d676182811d4959c63d487a12c631b74b18505dad564172b31d4391641339e67383ab186d59360b29380ac8f045c9415629843e08cc0134cbb86d232eaac5d4392b162cb25e5c43b085e44e2585cb0b17954176b3896629f3f3e74146905c985b3e7c868827f20bd1c3e3e3870f07e12f566168bab073e2f52585c3711615572e10281fd12c5548ea9196a506e22d5a655ccab2d05549e0b3853b2a4d534e3e583f099575a141b89646869b1b9c1a64a2999b20d945c848d188563ec2151d64105451a0e110821f04b9167621e90da85471ea43d082a3079a15b4a6942a38cb60ae415f96290c4a1eb4b6582a28b1b1634255849f1a091636ae58d1885470afc15187a10f5a5932151d6b1266a0afc2c6859d2d62196c99a82b9057e58a42c686390cbe28a434188d109562d8c36e856705465862341cb6d19820da43414bd3814228b62b68caa9453147c5e9459d9a3e12ac68d42a38f8a07fc2b883c90e8e0bc43d4865f18d6330c5158a2d145230e45f08ce907c21b9c093816504c216741518d132cea3412341cd1919821f0c304868297a72dbc2558b6c91a312ac5b74683812a2344341458d8b1a0f34050856d2d2d25461b8836712a1))) (q (ReplayFast.packedGroup 6 0x2bdc350c55b177d142e285837106ce2d52285cb6b06d232fa249c4630a161f4c3ec87d7092612dc351879f0d621e4c2b981c90f1e15d43508d431a16350438997390a6e2234397836726563342446c5730aea0e6c1dd83a317da47b4678472f8eb24d34b3f47138aea15cc2d185ab16fe15d42b98d3f1a82186c28f86091cb91a86231850b096e1a843cf97788a17124c25b86a10b7216dc23187a10f3e15cc2ba85711a7a141c917928703c207640f38cd3171220fc22e91ff0d961b1c361933d194635446a78bf106de147c3974493896e1a8423187a10f3a116424a8493107d118e23184c3896e135cba4446388c6576425b85730ade15c47268a5b14b2142c38984150922130cba897748e27118c25b87130d422232389d5d908c639342b985710e26142c52c8a5b2a66126c0f3845b1a491c4e25b85e10baa35f2285d5d90ae215cc7268a5914b6118c25b8dff0e26142c24a86a12a651c4eaec8e4d0ae615c423184b70f2e1e3c6b886cb0d8e1b0c3898ca31aa2353c5c4851f1bde34426b8d5d91c9a37fc2b8857314b2296ca998d709bff12dc2f085db08f935c62b88e4d2bb215cc23184151ca2296452d84b70ade1e3c41f81db03ce07b405e87b715ea1bec37784af19a6353c6a68dff0b76194423e924b09ba18140ac8d709ca357642b885731c9a296452d8463096e1e9c3d4869f107e12540f380bd082a2bd42578d4d1bfe16ec313847d09a2141a726c46308b212f4bb84e4388b24d6a231ce432bb215c42ba8a4b149a15cc69e84b71c9a589c22c977109a211f42ed953326b2118a726c5730ae215d469e84590ae615c42ba8d3d096e5dc4bb984d10bea2b9a231c73b0b76118c2994e43abb215d42b885730a9e34f271ec5730aea342c1b88b7e9c6f06043a183949c5f240443f8cc49bff176c2ea86909b170fc46ff870a9a3328a468c4d858ce6105424d4d7d9c7a10ec2178e2e95cf5d34ba547118802176cbad44c3ae5a1a8434e81e90a0d12de25b84c30e222b9c26184b70f3e151c9d88d7583b2162a573c4c3096e15dc2ba8d750a8e16242c587d9042234a42578ae69aeb130c9c584b68e23151c2c444c389861c42263c73b098e16ec22f852c8e231c4421684471ae91c4672184311af9131e2638e36898715c42bb84c30aea349c6c587111b0a38de37995fc9b175d542fa97569b0b15c42bb84c3147e28f42ba8d27096e5d4439d85bb0e22351622f921a8e2312f425b44c3896e1c4425e84c29a4b5cc42dd4c17982e38dc2128e42982f10b421c8e2e89875d2425b84591a4a5d54ba88c171cba17d42614d258aea15c46a24c17896e11643888447182e132cbb94c17896e1164baa9751182e130e210805b0985305e2fa8d848e2312dc22c87108987130c41f4711896e153cbb8449383c6124c29a44b7aeaa5d442bb85730f1e15d42b88c171a4a34f4695922f19a612dc44687111b16393428381db017a1bbc57a8d4f1aca057c5c447119a4a305cbaa97510f5a1e8438e87109c9b15c46928573182e15d469e85771a56223420a84b714b2296cbaa9751107e362c28386f32ee9362e2b9857114b629642ba8d3d0aee34ac20a88c70ade07a4099850124c62e243db8d4f0a3e1f4430d8e5c911b141428181e70f5a126a388c5730ae2353c2bb8d2b0aea34f43d6866d250e58545c4851f1cb912de6c58c171a4a15cc2b88d512eaa15d469e922f19a612dc6a786b319461c4460b84e509c611a444647118ae615c407b811717120da4388488d9a4a15cc2b884b71a9e305c2ba8d3d245e334c2bb8d2b2eaa1e3c44685070f5a20fc0ed80bd02b22bd46b8cb891acb0da490e488d896e15c469285730aee34acba881e7107e5d8cad244b7982e12dc07b84e309ca11a46b844b7982e15cc2b885751a4a34f4377850714b215dc6958a5b096e111c4468d711aca011c22e91fe9ae315cc2b885751a4a34f42bb8d2b182e1bbc28381e7107e224e3d0871c911b10e46b844b79a4a15cc2b88c170aea34f4377850714b215dc6958a5b1b16394425b8893111a393471b843d1af939362bb8573081647fc034845d08a23932692c5730aea3494bbb8d412ef71f5caec57778aea15cc6928d0b182e5d542ad973909c62dfc07b97769a4b349460b97798a0e0764aac577786e21c4628f87109a4b1e7caec4c17982e5d442bb85730aea4f8c2ad85890b161e843eb87d903b2569430d85f52e623492ad2d7552ead4f8e0ed9558982f100cba885770ae615bc0e681c903a615d42b88d3d1a562964bbb8417082a13f4bbc81e303b607b405e80c109262bd42578d4d2b4a4f8cbbd85bb0ca21f8499e848108fa35445f88085007e14dc62693f72e562e2440f8065182d4f8e2b8857314b215d49f18d3cab4b15c42b98a590aea34f4201840b2b495de62bb85730ae234acbbc883f0aea34f4bbb841514b2100cba8845b097e16eabbdc5730ae215d425f8d3caef315cc2b885751a7a29642bb8d2b08065d44bbc57778ae215cc52c85771a5615d469e84032ea25ddc24d9779897e54cabbbc5710ae629642bb8d2b0aea34f4ba881e72e6214243d686f3092a5dd622d85ba8a17125424b87ad03ce142a6a2c4952cf219b457984af1a895dce24a84970f5232cabb8c52d0a5e1ea49ac576f8bea142abb6d22324a94cb60c0932c898715d42b88a4b0aee) (q (ReplayFast.packedGroup 6 0xfdc41586bb02061b9427d874b0bd637aa2f6c85504321a5c06c882b0fba090ca8f416b906e2cdc10c8d5f07b232fc6e5946d1c0e1a5c41585ed0bd635ec028800b01c205ac67886bb0d7a1eec3a4874f269622ea678c1e903da07740f282f91c2d32fe1f183e524aa0bc41818cbe99a333446e58cf11c0e1a5c2e48cf724a200c46bd4cf78c4217241fa8b370432220c41585e919eb096c72d4cf18c42172420283f5166e0864a36943d024a36c4727803700da235406d869511061f74902882b048209a2668c3e307ca0a046db82f106320c0c6d88cbfa742381a651cfaf084a3e9a63cc2c521f131ce2be936898cb1a5406d9206898b05ec262852e982f173ca2b4c0996c62e5a603c1e1072930163e081670a7a4e02601c849109d2fc639e961280f709cc03d965697db1bc43904ae78b962b9a5f3c1fd27252ed607097449763184430b85ba973f3d6c13e8f7696ff11fcb86848696eb16bc2d3861a96ab0a3c7a54af7ab16598a573c035051a5db24ccc5a90b42186a446c2232e090c6e1b683b50d660c6a414c61929611666378835886e70b5c1aa4007806a08a4416920504d20a6431085cb1062492442a8839106e086491c8e2303ea1ef41b98249000e0154573882886e716642f682d1117603740ea42cf8f821eec1b9411195ee3714167888d02222d54718803516ea36b44cc8e0528a60c645f34999966e0f941808b7f133230325bacaf71b8a2d5401a8e31111a04441678b3707c60f949d08e0516fe26645ba8c0c9333086416582c5047a26646dc4b7f87ca0f9c60182c518092d564468111059e2bdc1f18d9b024a1334a1b8e051bf20de45a58e24911b0b3c57b8dc50f561e940ee81e507ca0f9c5aa8b7f1c4a366c26681ad286e2ed46fc828104c238fc5d8888d1bb638e4299858f18ca14ec6334111822235bc70781e903ba0f9471a815f029a2c72088c1111c0a394c59b49a5966e08641f389a51812268611e87dc82230bc41678af71b8a2cdc10c83e307ca0f9ca1d81251c6600d41fd89a11b5a0c7ca3183271c1e389434985b11c8209d42e782291bf220b441988cf02222e7ca428c08973f0e8c1b386b682230bc41f28c1d07420e8c5cf86b70222519c58e49a187ca0f8ca1d8e3307f62bdc6e28125006a38c417889a1166d2f9e1f283e3287638cc1fd8af71b8a2cdc09280351c62268606d96e51add0b3e57b8dc5166e08641f183e507ce0b3c5f38dad099a00e47188b7f180e268411e8bed05e208a441687dd01b2036c702943b1c652fb657b8be7099a2dfc6d68dc507c6303c180944e97cf0b3c57b8dc507c60f945da8be72742303c5ba8e0497cf0b3c1f18bb5184e07a40ee8e0f06ca502458f4bb5966e2dfc0928e531c090b3e57b83e307ca306c5bf8125099a0b3c7024b7f95ee3714042828d28e650bc71f42cf859e0f941f18c1b16aa389457b8dc516fe0cb4720946529252dfe1f283e315ee371463c8b7585ea383a167c3e507c6306c5aa8e2516ea38141678e0e96eb035c1f183e528760b9c18f8e3301b636b2167caf71b8a000c1f183e501b20bd46d68c79065a39042e78bb5059d2d5657b8dc5051609f471f942f1bf12bde12d947f1c752b9e34c925891db0bf40c38bb691cf0864028814725c5239601981870125234e2e58de728f522362398d9a8f3307f41008a888c9718843254797a6d650b23c9d49f02051e3e17893728e2715f42bf81cc8da712a461f46c3819a48e2263ce59088e3602261c5d30d16197225bc03d00763f4a231c6d30d8616ea0e7c3e70cea1eda0e6c5f50835072623184b72e920724261858b03ae134426341c9896e5d2426b8577039a15cc2318d01096e1ac43c981c90f1e5ce4649858916ea2f9c3eb87d90fa634bc69681cf1a611c2e3e985fb8a961622263c5310f3a1622249c5552735118eba48571039a15dcba88a3f147a15d469385731a5612dc26b84bd0816131c9ce86f703c24ec21c0c3250729074e25e852e839b0734231854f272d073e1b883bb03a6536cb3f41cd88c61e7c25b81cd039e124c2fd83812e9117ee71e856f8ab65ce2249c5710ae6118c0e681cf0aea34f43cf84b709262e2494384d502b9124e2b8857306e234420e7c493039a118c2b985710bf6073c6a887d11a22074c6a641cf839a1c2c478887f11ca217c24984630f3a15cc0e481cf0ae234442b7967e8bf7073438588ed11a6124c23184b70d621e643c985730392073c3c785710bf65ab46a645fb8fa235442fd8d108e1712dc35887970f1e1c34222870a8bf71e7447288e711e2217c46e887f0eae15bea03839b07760e8c6518bf119ea47b4b1082c32a92334a249c1cd08c61e642b981c90aea1f642498d0b1a7e074c30485fa8927118c3ec81cd0dfe1e7c25b97510702305c57384150c350e0626884d71aea141a0e9c4b70d621e5c0e4878f0cfe362a0e6c46303a607342b741d388c61c4c24987a10ae615c452d8a591a9e1f546a69751095e2bd405e8d852eea20fa0e6c7130f3e1e643c98573039a074c3eb87d31aae34544468b8d06d60d944598cd5246a4e1caf182c30476092c67b8c7307460e04436885105412236099820f2e72056c26792868e2715cc2ba85711a7a1f5c6a0456f8e26118c3d287a10f3a12dc2b9856f0ae2353c90f8e1f088a3862389c4630ae61f5c3ec8d53095e) (ReplayFast.packedGroup 6 0xee460d42c787c60f946638cb9073e309207fc00702220b1c26c8b3703ba07940f481ed0592372c1638e17067e1ec43d2832f0e3a398c07f8e290f560f8c1f28e570f021d4c6718cc719720dc41d08b5d25522f32163c0ff1c522cdc10c87ab07c61e940ee81e507ca0f9c6d880d907ee395c0dc818b058e37f46f6942f286e392c73087831b3e0fe4037828f0eaa00cc1fa8bcd176626843fb42c7966e07a41f181ed03ba07941f28379058e2f0a1fbc0ff05860b3c19a43f580de53da167c00709ae0442164c0ff1c520bc4003811107c60f9c0b582c91bfa50bc6f68275286e3984725861d1b3e172c01a930328d61d4472b84d71cc50b2607f8e29059205ae145827d080e398207fc1e903da07740f280ff1b9605ac1968e1707ea3984167828d0502367ca1b8dfc87eb03fc6e581dd03ca07a40f6816b1c2e0cb4167942f1bfa001c088827f08f2367a167c7b10f4a1c741f2811715ed05ae0038111059e39840b583f908d6392a0b5c16b1b3e03fc6e582cf1cc250bc6fe827f00da36c406c803905e22cdcb728d7a859f05ac6cf80ff1b960a34167416b81fe05ac167c2c303d207b40ee81e507ca385c0ad83370dae2bda0b5d4371bfa03fc6e5800702220a0423c8e6081ff0bc459b81e903da07740f2832b0652398c6d88e170d2e036419f951f10aa2364a418cf4800f2cdc0f481ed03ba07941fa80071cc250bc6fe816b006e01b41678db107ee0bc407f8e0701b2385c4738d7a81ff0b3c07f840508a90fde16780ff080a0fdc7038455a91a50f427243f7800e39840b58085059e1154714942f1bfa0de41fb445587c607740f283cf2e320f421fbc2cf1b6205ac04283e303ba079471481b511d90b3e0b580071cc203fca178dfd297a38a4141946d1c0e0b261bc8b3703d20f8c0f681dd03ca0f94164416b800e398407f942f1bfa101459b81e907c607b43d281dd03ca0f943d881251c0e05ac7148379059e482470b871d067e32dc1ecc25b1ad10b3e0038e61285e37f420281251c0e05ac7148379166e07a41f181ed03ba07941f28db11c2e056c19f8b4d0487051c6bd416b880a03fc0038e611b3e50ccb8a83291bb613a207fc40507b203fc0b58d9f099a0cb4121416b800e398407f83d90eee05ac178942482d7372c00383f71cc103fe71482cf1b9605ac7038e29000e39841ec803d0ba210141f38d9f099a4edc6fe837904fa03fa167cdcb02d6381c17d82ce87b30f647314407a85e37f21fbd42f1bfa09fc6db43d99b9605ac703830329310f161bc8c0e84870f8c5a5416b87c60f940b58e6304860bc418c93a11b61090ea1e816b080a0f8c1f2824327421392121c405024a090c18f8e29059f0a246db4243a87a05ac20284e482d7101409285d107c60f9435888950d4636c41748e5506424a7c7144007880a0f8c1f2816b1cc6001c703948d024a1a8c6e582e9051a0bc46db405385e25362003c00700a637f40b58e630486372c2f182cf1c520cac93a42cf966e07a41f181ed03ba07941f2828506f20b2660d82c7867e385a121c007010a014c6fe85c9080a089c01e8281099a090c118883310e20b1c0c281ad035e38a472b837907890b1e0298dfd0502172401e8243046220c49248007010a101411384cd02d6398c32582810e8e0b1c714837901fd0b1e1f18d9c8487001c0428405044e13340298dfd050200f42e483e305e20bec71481ad07a609063a3974f0459001e0298dfd0c4217241fa8b371b3e00dc143806d0486372c0038185285a1fdc3ff9205106a36d413482410461001e0298dfd1b3e090c6e582cf1c5201b414380370c4217241fa8d5f166e07a40f683d903ba07941fb92051b6a09a41bd837d0536090492a9303106a1ffc0498e17067e001a120c21905920b1c41582410fb90fde1f1882d118a08c432582f10e8e0f4a167cde505f6481441692548487367c01b80531bfa05ac73185c9048606141678e2906f22102167c3e306560f3a121c28707c650b4a3788011c522334195864b00ab1d1c1e8405380a600dca1b8d9e80a7014c71483e707c637b4725816b1cc6172402a94371b3e090c9048dca848701bc147861f05f6495498188350ffe024c1d780ff89aa3654727405580a638a41f383e31bda392c6d880d9286e0fd459b82191b3e0a3c037818701261fdc3ee80511af5014e1f383e31bda05ac7318639080a50dc02984070ef21212029c16b1cc60f9c1f18ded1c962cdca1b8d9f07ee36c4121839b1abe07a40f683d903ba07940c281b70ef2385c19f852500a60a341e8832b1b95014e17b833f01b201bc01b861f0b920fd410c80930fee1ff44008855241620ac3ee922510ce2334166845508a61cac34c805500a603fcaaf816f0cce0514167925884870f9c1f18ded07ee36c406c94371b3e0e6c0b58e630c72101459b84850ef2101c2f58243048214922f5c3e707c637b4725806f006e17241fa8b370432002c44492508a4b14dc1f183e507ce31846348c630ac61ca46338205115d101e1f183d487ef392c0b58e63110e395c26a8e4f0a46101a0b5c5c907ea0f8c1f283e719a237f46f68e4b0c3e50dc6cf803711aa01bc4418889110a482c40988cf08aa114c0b58db107ee0bc418283171c0e38a417485b12bcd0fde448861f166e08646af83d90bda381ca1e8e4f0d2a036c25c96cd0a4a))))) (q (q (q (ReplayFast.packedGroup 6 0xf8432f85730f3613d45138cf5104a242c50f81290ade2562485c12319e122ee20084030e522f0a27ac65f091628cc3dd8c83038e270c1f08401080615c40fc853f09ea161c456880f11760f745e1465f838e270c1ff84010cbe199c24a8a1c89eb143c28e8a1f18c22562245ccf51972289c3df853f0916288c3938c6902ce32d450f81f90ae2071c4e183e10b0e242c456812b113a27c429486f109ea22e44148663145d33d60e389c307fe100405480b5057a24b2245ccb9144e0ff41ff840108064cb42a7852d24ae1ea40f1849d143a122c36b84de8917281c1d7853f030a1d1c1ff840107a645ec245918299730614631c7d70ab6499c65f499387fe10045a542bdacf228720e3cd0b19ea28dc0e38993057a28bc5d98a1d0b4a16cc1ff8401134e0f5432e863f22fe122c8c241c79326342c67a8a37057a28bc3de8bb3143a19842bb897d0b4a16cc1fe840108064cb451181670e4e14f44d3865d0c7e4ea447f88f71042120404295252682289c0e381f311722564641951b1465264e67a8d0b146e25f41e189a6857b0af46314985930a32e44c94d0b9a02342c5138bb3143a344632c84a5145d342e99a8c62996f152c65b4d0187fa100467bc56708f933d663182bd18c633d42d985a50cba0ff420080a12b6133d663183fd080202842b6847e99e30ffc201850499a318fca014c678b6e16941fe840309c2319c26f4cb9997229ba65fc02507fa005420184e109be1b5c0904cb98a76298a65bc401080650324c2c9850a7a14fc52d4985931214e44c24cb58dde57ea641c3ff08061b9c37289f11b4a287a631c2bb18c531a620185190a361434519895907ea287a633c11d0dc1318e4968bb3143a12a45174c6187fe100c62fc1330a09306e1079706981f1b3caf44bb38cee2eca5e1ca070e4e4cb45114bb387fe1004063849c96b307840ec81b8969b076c15b4b4b8cda12524f5d3532df9269616a85989343537491680ef243105c60b8810b037123b60cb833a8ecb1dbc3b287b691d7147c28c8b4491cf0e8ca01407f80fe119a46ac49f195122be29f88eb077652e443b46258c4a189c3db4889a02e3f741818ff4910f0c3c183918c910b0edc55048718f3a1aba415c6f127e1204e558957118a517b62d0945a8b9317242f6836506c232423fec13707b11d2e37796728e571eb43d08720880b030420245c3ad9e170c83585bf20d11aee36086cd0b751a6683e870521011916abc91d68bdb2d1c1af8b6e8bd75c54ac045c998fe2d641b58cc28a4b18cc1ca4465a4121c7a22ac69705a5101e827870320a51016232883e87ef02f4bb543f582660f66377850685ff1becaf042cf8fa6163a164c4db1fdd0b1e300923504a909ee040863504ed090e2d585a30c35090676d84cb1db105ae378931881ff14f49a0408d8cda105c24d405586ca4dd2003c0071cc20b1c6e5816b1c5201546cf94371bfa0a042e580ff07c6090c0d68db1007209041e8405587ce0b3c6fe806d058e372c01a80071cc20a3416482ff106a1ffc04680cb07c603fc0b58e2904f6172c4189249058219ec02a864485ff0b1c6e5800728f63982167c0071cc20b1c6e5828d006a172c13d82c902d638a407f83e307ce37b472583d100de1d1c9b6400781fe001c08882cf26e6372a167c16b1c5203fca2c8e630b9e05ac714942f1bfa03fc003811107ce509432c84790582367c0659238859305ac71480ff07c636ba13dc3e307ce188430f8dfd1bda392a121c0ff07c605ac1e78e2882d7001c08881dd03ca0e6c1218db102d60b2413d818b09ae395a164c4d7037109ee13d80ff07c62edc5dc839f1ccd09ee0b582431b620c4c17e8dcb291a381a0b5c2431b6203fc1f183e507ce398c18b82c71b9600e42e782c9045e20b44198837119e09ec73087511b1232244f58c8318be393ca1e8e0701b21a5c1bc816a84f7090c6d88e63062e0b1c6e580390b9e0b2413d822f106a204407f800702220f8ca3e8dfd04fa0b3c3a98e570996393c91983bb075e3212167c0ff18310b261638dcb048636c473183170736001c08887ab0f4a1d1c3c082c90996393a163c0ff000e4dcc088427b848636c41cd80ff07c607740f294291b3d090e003811109b20f8c07f83e52742381c1218e6305fe0e6c3d587a503ba079472b87810ea6322464a8379074237f45e094370375090e00384dd022105ae13d8dfc81ff0bc407f8e07287a393c1218e57058e38a41678db128da0c9c6e58e632c5a173c470883702d608aa167c24301fe381ca1e80f7059e372ca4684e2859f03fc703943d1c9e090c72b82c71c52062c06d82f100720414912883302d65002163c0ff1c0e50f41218321063e138a121c0ff1c0e50f472782f103d207b40ee81e5059e398c1638e29063a0c7c6e58db11c2e173c06d824328410b2634a82c8858f0b1c003847702210b1e163839b059e398c07f8e07287a393c003811103d207b43d281dd03ca0f943d88d9f07b2398426c8db1036a036c01981872886202ca178e170e3a056c6fe8b0b050601b44d243d9859e398c07f8e07287a393c00381111b9e13646d842c7800e044426b82c71cc603fc703943d1c9e001c08887a509b236c434a874705e20f8c3d8856b0592372c38e83d9185d0b262e7803928550b1e16383e307ca0b2465a83ad18390b261f183e50746) (ReplayFast.packedGroup 6 0x283452b872927ce1efc1d793a710d203dc47b92af0d621d62083c0a70a1a041a057c3fd07fe100c05741078a9e296a057d16b09da45a2053c31b020e14dc1ff840102ce02bc2478a4d147e2ecc4e683e1057a07dc135899314ce1f2c6628413014e125a247c0af0636143451c845787fe100422b96791265115e258899314a1104e2b983ff080621f443a81d509e613c48bc43f3a89a5c021a7c51b12b902be18d81070a6e159c24f816707e60ff41ff8a4d122a29bc39382bd07b607dc1dd834f0a1e208443984130322064c294848f0066036c82b9169015e220c22b450f90fa4c5a24ec51512c909ae2db85a50b6616b4135434f87fe1004201917709da460218dc3ff0802100c6d295fb0a0a32d463086e30f4e1eb409181e103ce14d424e8cab06360d3c431885f10ea143c4b58a5f148a15a44c781f302ce37744e981c7283e159c53a450f87fe100c6d28cb518c232ac2ae851d0a1e15a44a3450f98c214741ff84030a0a079c20095fb0f5a12744ad81e10f4e14d44b086e302460c6c1a7885f10ea218c0fc81671bba143c4a6455d8aba57ec37183ff0806369465a8c610a0a32ac091831b069e217c43a886303ce10043d6849d03c21e9c29a896514b628fc2b4898903e6059c2878ddd13991576afd879f07fe100cada85048a1f37ec0e3431b87fe100c6308cb51b4a254c500851d0ab627ea135c3b71361041e1fe8403020e0bc41358cb518c21e5418d877909c90c6e2db85a507fa100c37084e484d7041c17885b70b4a09ac37f831b255e1de4370431b84d606c418d89810a1e25d218dc107063609aa1f6d053218a09fc7ca431b85e200540d88025024203dc1cd8537057a0db43e381f707da21e443e885d10420c6c41588410a1e15742a98a629083100420192bb105628349968a488abb0e6c29b87730aba15444c48a5b105707dc0b381908ef7157c4c046238e4e1f043ac45538802100c996855307a50b262db85a50b6616b44ae8a4914ae1c9ca63426b820e0bc42db80250ad20b24175826b14aa20ac1eb426b85e209ac3bc83d684d716dc178802505da0e141bb83fd0802100c3bd862309da47147de907921ce09ac8d3462387fa0ffc20091b51f6a468c83990e304d701bc01a85d104fe188c13592508ef70bc41fe83ff080222bc3bd85cf061e45147c590bb227201bcab0827f0c4609ae13588828ef70ff41ff9063204e3d4442090710ef60f5a457c3fd0802100c27688af061e419483a8f5320521734ab088832416391a457c3fd0806109c89d42c9820e0ffc20182c9129e266c26d88af061e2782457c3ff08064484276911c8593159c083856914aa16cc2d682c90b4a16dc4ae88af09b61c7c2d984c3117922be457951b149922be957877914ae1ac496089f5130207e445e8639057a0d7c457494f87fe100c4a7899b061a278687e84ed21fd266e1ff8403207a13b481d42c9820e0bc42db85a502821e5495786b10ef21b8428a82c8929f0ffc2018ff309da3fc23cac025002a287a164c10705e214dc2db80250802100c16482eb05da20ac9968a5714921c9ca6382bc8593041c1fe8795207243ec88c830d05911e560838795124b15a44c0479582820bc4012801507fe061407e8121084e3fc225bc95d0a36156c5264107896e041c0d88795124a0c7c4a749758ab626224a7c42d07fe0ff4887903b0ba25142492c025002a048463089dc8f2b16dc0128925063e0bac289850d1166279437893ee89e722742ba84ed09e61e52492c92507fe100c28984272076446c7c0911d0ba21a549659560924b0ff41ff8403222213b488744b7820e4aba25ac0892701041e2db80250b4a1de426d8a330dc212dc17582ed070a100c200932d13c20ddc65a89dd07fe266c27684b5146e041c8248fdb029605744a74107996a277427683ff124a3e2c79f814b020d249665a89dd124a253c288855b13c92496906820d040e24944ba80891b6d28de1fe83ff080244e47d1906321aa466c804814b006a09fc0818caf24fd266e20183fd0872435c7d2906504fe266a519c321096f0ff42018a33096e13b451b90391efe3fbc87d80352cfa50644059225112220cc25c8595294528de5198427096f0ff41ff910f20763fc487e84b70ba2558c938941894670ff41ff84032222109c88d4a2f851a4162511c03d0ba2288a513c28d1f19288e67994e2943f06c40904a1d8de20d5a503c11709c927c60ba839088af1744ab0400b8016223c22b49c3a2020c0c8ad49a7805e172c6b9497d8f7e38524acc3fd07fe2bea496c2d506ae0d543d38c0692170ca427248bd87fa100424048bb89ca1de42704829835a0292412c6f11051197e2d28015240117be3d3879d0e3913d63e78cf880af17bc02b44ef865648240de42bd89ea289c27782bd146e0ff4200865f143a344467b465f87fe1004b3c44f5857a28dc99a84ef838e0b0415e8a370cb23402245c4ef0a510af615e8a2f09ea289c245897d07fa10044c98a1d094e24b4050856908fd07461d681d0857b13d4513865f07fe100425282bc8cbf12c449644f5891625f43a3856313d5122e45d81c713860f842458a3319061eec32f84f5144e209448588bd10d64d5c4d3490b8ae615dc511938b1439209641281f109ea556451348259176100c2008a07265a288c0b3848b14661eec64181c71386)) (q (ReplayFast.packedGroup 6 0x23fe4318223132a434447f867b0c7e0b044ea93350956272a47fc22310c6265410f8c2d003e004c4e782bf1242029445ed353115f12b44e548838142159449084b11395218e4ca89c1073e0ee41d889bf13aa197c4dd4861810a593242fc225043e464c82d8303221121764e0822106d60db41af894b13a205ac4de4841823a0cc23e1c53d0c451e56302825c8ef702247b08f87067e3df23afc7bd0c7e1d5a3aec11d06711cbe3de8cd089cf0604273470da66a272c3e889cf094a4e5c4e246e993aa26ec373c6dd044a087c199465f844a088c1e492b884d326fc4b880cb0cbe275498b887d10ea208443492bb006609a232fc9bf12e20e8499a89cb157221d443486e70956273c32c8995137e25c40b2821f0cbe09fc2b390828cbf088c878865f07051b9e0b2821f04462654143828d070640b432fc7310aaa2722134c1f707421ca49aa9351050e2d22047c1f70742331443a886910fa20840b280cb266a275439493550b6e4e049a892bb050e09a40368033011d16de10885370b1516ce33882b68b5b082c96945a58ebe1e243ae455d83f214fcb70455385be0e62287c015261e02749bb40958f8a02520a7c6e7024e205c43088e9029e56fc38680f727c10e561ca83910c6653f2278cafb087213c2279c447085a3c5a278c447085a3c22273c22504461d0c1cc44b783ee07d4495449d8a7e1d6a245d04b22b20a0485e4457acea3bca209c7cf2d5d1046b6394a688071ea43c044018886437a1ffc3db02ce523a1fec6f106b50ebe05493272e550d3e3d38780858b07048fa42bd8f8618246b2426ba1d241ec14091d2838f159c27341078fa64b62057c7c512bd029e1b7881711d2053c18b870c804b095412e401592b20ffc20180a7002a57ec282879f03b2163c2094015814e0ff42018015015e0ebc1a78c1b1312137c270826b058a1ac407b89e514de0f04012898514b6041c41088ff0c460af2083c82b057900961d780a7002a0d3c60d802514ce100c200852d0c324a2a012c3af014e00541a78c1b058a29bc13589e5038e02bc4c481070aea16dc01284010806143c3de8411265a14b450982ed0e4a4b044fd86e92d3110461d780a7002a0d3c60d82c514de1ef428780af131209ac4f283c108060ff426f86b1038e041c2ba898514b6059c393928911fe23dc439848b11710ebe2868106858b029c6074107815e005405383fd0802100c4c084df09c21ac407b811713ba041c52681f9069e1b3c52b853f0f7e0f049928a49265a283444a93a725820b144fa434f802a5984083c403014e0ff4270811709be16dc2d2820f2e0e4d7437040af802a029c1fe84030226138200ac0a7015e041c52680150aca27aa00ac0a7015e041c15e85b30b5a16942db895d004a0ff400a84010806260426f84e1197e048452a86dd065e0cb4193837114ae0eec893912b21f244c48228a232259041e0538107197e1454289896a820f029c08384b70aca319a083c0a725aa1272057c5b70b4a16cc2d6850d069d029e20880af0a1a029c2ad8411093a02ba053c4110ab6597cb3080a709e209ac4f282bd09e606cc22b856b13f60ebc1af810689e7029c2ad84112cc20af4278826b13ca26241d984f28a6b186412e44f3931202142b3854f14de301452d44f18822143405744b792ca145c535448f87763012208c3ff080614140ec95fb0f3e192420940af857a16cc2d685a50b6e12dc05784111499115e0d781ab2419104622b849f147102beb2089dd2a36029c042853714aa1f1c1b680af0aca32dc4c0964f149102be52a80a7010a14dc52b877b076a1acc1b687c70802100c0fb937f0e5e058c0b387250a6a2922053c0af0b0213c4b2f84f1015e029c2088a550a2259044b54427840e4a040da4411815e143405784f1014e09ac2db85a50b6616b41a740a78cbe029a083c3fd07fe109c89340af814e169400a855b09e22934057810714d6145c2088964820f02bc05385a5002a48041fe84030dae242a057c55b09e2293408380af07fe109e21384411df1041e2ad856714de15a40838988882348041fe84030656281a135c3fd080609aa053c0a70a1a13cc2ad80a707fa0ffc2478993147e104421c8445233d123e1fe8401091d13ce2798552838f0f6c1f081c71399154e2ad80a70a1a299a279c55b09e6154c1ff84012cf2128451f4553895e24ea287c6610cc628fc5d989cc89e71434053c0a709e3156c209448f8d161202209ccb50826146c28f8a6a8827318465a89650a3225aa164c81d10ee2ae2053c48f014e29342af8c62814f029c20985670b6e16942d983fd0b5a100c16486d709ca045c1a742c9857a081452b839b058614dc1fe840313ba154c52482c90d620be418284e5280e06c443e89811042549a164ca4914ae0b24a6492c106be27d2276c1170661104e209848f8ab65982209c5691302029c29b82bd0826159c52b4413858616dc2d285b30b5a0eec18d89dd082627d4960895d01fa4f2c9be884088271f041dd840108060b141af8a0d283e4cb443e88771492208446e872710560c143ac431b8dae0cca053c31b014e2494053855b0ad214344c443af8b6e16942d985ad14d629bc1d789e5077e26c21d7c11d0dae4aba135c6d7140d041e2db85a50b6616b41e189b0814f156c18d85370802100c0538107149a29240fc932d0aa2) (q (ReplayFast.packedGroup 6 0x4e0a4bac9a31372218c420896f262e21dc46e8225043e088482189750d6228743e1899d135a2624273899e930b157c0dc4841930a267c4dc8863134608941108841132e25d44c48a1d13392106112821f108126261af8c78930b089411189f090c7268c112822310c60eec1c8817512dd26061a488b892eb16e4112821f0b4e0bc4b1b4971844a087c0ca85a501ee4f7a4b5d5cb144a07fc4ab486390c6268a396c6e30e59259650c8539141d0ce63588225043e03dc182833913b1258637288b892bf1f64aec48438d36210c6ca495d844a088450e495b844a0884111839307221e9cae94959a122407414090a492a7023c110822304c20eb4848494f84c226d24a6c979011224a2276c225043e13b218dc225043e0c6a4a5c94b129a267c1de8978929b0e941d3896e9297265c4eb83ab12e5242e112822105fe16e42d385b50b5e4ad450e95348e030e7c48f42698d9e1c7a047c08f0e020ae44858269094e0aec49e426984d20aec52047018e02023c15d8a650572242a4a3c37d068e0d2492c493b91ce4d3c1ed4925ae520f3a490c7c12e4d24463e893be92171c040478269121622f645e893892171c04047826911ff12c42548a3c91af24ac49483a1123922f6252892e90c328ac3e68a71142a26cc2d385b50cba087c11183d5131630b429f8860915f04740db488dad6e235ca654883844a088caa7485d94b221744c348638746267a3f5c7eb131629c46028a5c8fd71f2c3f5899114c221760b393808fd718fc4b78c0513591d7e3af896f0742267a3afc39f076e25e2391c21f04461042386c9a3146a0eb45024701abb2088c110808f0f424f8c15b46e9894612bc520466183b619222ecc089078630122dbc1e7056d0f6e49a84e712510dee1d1970084d3031c33b888c811f218c4e0808f04d20dec2b089cb157214642c1856710fa274443986cf07b50dee4e7808f095616da134c08f06f6272c99a82c1011e09a44ca821f04461964673437b86f625c443189c1255a14ec25584ad093e27244e7892125ba27122dbc5611395131e37793f087b7023c32c87d104d2120c26392b10efa54bc22687230e4a1cdc4df931d13910dee488808f87b6272c37489c909ce023c1e8837b0aae05dc134811d036e08243f543db93aa1ba44e484e7137e1ca41bd855713821f0443185b7198a21dc46e887504d226541ed821f0b4e16d411193530bb24e2c4e7865d1242271431f875f295e15dc33096d90e022742374c37b13aa1ba429c930913951ba64ea89c10f82218c2db8cc510fa21cc1bd8269132a4d3c31c863f139e4d4c4e592ad0dd226fc0ba856925fe146c4a546e993aa1c9c1bd8269263a113431ec56909050dee4b889d5011e0f5427389c9132a270443187c102ce14f425a89210b6e4d3c31f890a84d316dc047863d04d20dec164c4e707a909a6009801f0c7a029443189c1266a272c1648013003e18f40529335139625c41348085011e218ca9489c90e6e139c2aa83cf0dba1c343be463d8c7a1ba42b289ca8dd302843f5463d814224842db837b115e17669a9938b139e12a44e245b7938208140fb89cb261225c21bdc9d5139227040428863132a16dc31f89cf06f630144b845b793821f04042886301fe25c4050934f0a72272c9a982c084d302140478863138218e413489d50f8216dc4b883d503ee139c07f89c88b6f09a42d385b50cba0dee05088bc84d319644e78269110625c2134c995138219644e7808f0ee21d9c239847b010a218c00f8013030a5574052887d25b220844e595291392139caf883cf03c60a8c41f84a51389023e43189951382007c009863d0c7223fc4b881f706f60214052847b08e616dc134808f1396272437489d515721cdc42e887910fa21dcaf8852d0bb223a4410884902c612f44e88295031e271c18c952086f7270447f897103ee18f431c8863132a0dec16089210d1602247ce8659087627547cb87c101fe11d44e48f9b0a7e272c251938b13890dee431821f0b6e272c49289d50dd221741bd904510ba218c4ca8223126709fc85c437b8c7a19644e788ff12e2218c112821f04463dac7a6837b1ef909a611285b50b6e272c49289d52542218c4e08ab910fa208447f89710a7609a4a9445b7938223fc4b881f70c7a18e443185a70b6a16dc99a89d50cba4d3c9ff85491391249643189c1157221dc46e87cd11fe25c431e8639044a088c047853f093a09a4392839291ff18f42d385b511fe53e4488c8ff0aca272c15f88ff139e129499f89c48fd712b4490463d8c7a1fac47fc2c1117b22f449047eb8c7a218c10f8223132a0284616463d8446087c43188ff2046417c3108225206e088480e8dc3132a30b404289c107b6244400f85b5002625c40528ea700a2023c4ea92a1266a26fc4e5837d0f9a249455c89cf10ea18f433e87eb117124964318223132a087c6168013003e245615f80a4811f218c4e087c1180a272427389bf2c9a023c29f89ca91ff218c1118995043e30b400f8013122a029448a892111fe22f44e7491591fe242e15f89ce91ff0894431899511fe0a048858223043e30b433d82c1014219ec16089c10f962654140808510c625c40fb955d10ee23741bd89d501fe272427389bf0e52023c24e89ca86f726544e0955d10fa20840fb8863044a16d43a392a1137e0dec3748301031d) (ReplayFast.packedGroup 6 0x57620e0c6a1025606bc0e182631082023c1fb8261057e07021fbc9790a7e28420e2c97b0a7e28920e0c12b03861c3413188410b4e16d4111865d21a218fc4308a648257169c2da81c10cba0afc047884102560984111870d0b4e16d40e0865d26a606bc0e283f70446087c386808f108204ac13090230b6a070426190cf0b8a169c32e93530c72089485982630e52254c0d78537042a1f044c7887510ee21a442488dd26460e0c149875701be05b404280350606524c8f5822f047a4b4441689130fb90fde420808f02560984111870d0b4e16d40e0865d26a618e410f9023044a42cc1318729035e14dc1f587c1131e21d443b884d109223749b282930eae021418181bd023a276a1f5ca251256129c50d41c1811e0a5c1118841043e1c3461680a1025609841609353035e07040e2c2c514490706047884102560984111870d052e087c61680a121a20b049a98263035e1d3431d8085044a42cc3948953131e21f443a8809109a21a49b293230706072c0e080df02da0714162c58321950716111821f2046085452c8917127228f40678459005e014400590c8825721040e18a0504c606bc29b85a70b6a071432e935314220fbc4b2887902ee22649fa8929025647ac96884a7141104ae29b8225044211cc253852f0a66160c50484bd0f4e1ea496884951416079c27b835d025627b20e2c841011e070c3868297043e088c61680a112520b049a984ad142106be0e182631082087c11181c5035e0b1431f96df142a4d4c05083af942212b449442c590820ebc0e181af140a07143868263043e16d4162905b232209fc2618f9b231e11e421d916e858b158c16243af838606bc50281c50e1a098c2d385b504464334868865d26a60b162ab8a11141e08149a741af838a1c34420808f0b6a088c13090cd035e434423a90c7098610ec86741af8446087c386808f1082098481182252166061413196df0c8206bc7f280d9060248a20e2c1c30e1a098c420808f043e007c1118013075e25ec4bc82610e5207144c582c5122a5b7a162c7290f82239c1629350875f0ebc0e1870d04c6210404783f7140a09840b2935710de21b4434882110a223dcb95872f125628ac96e83ea87ef0ebc38682631082023c10f931710ea21dc426886910924d5c1fb849d0502153c82d449d9082023c131931710ea213443b884910d24d5c1fb88dd10fa20840fb81c30e1a089410f801f0026169435887eb093a02944a68971221a275a3f5c70d04c6169435881c31082087c82d885f04fe25c44eb449d84c61c3442093510f22070c10f85a70b6a088c15f865d142a30b463a860508ee5a0a1fbc3af03861c34420808f0b4e16d411190cd26ca28241fb90d10526197496e894c87ef070c1318841043e007c11180130c7e5b7c50a80a508e20fda1d7c84104c61c340e183af011e25ec4c189790e4e0984991816f038a21bc4368869131621cc42888750a564d944ba844d07ee25fa1d7c1c30e1a098c420808f043e088c1d78a21141e1f0413088ef2c9a0a3481143af83861c341318841011e1c9c0b383af140a09849ab886f10da21a4410887310a223dcb95852b0e5e24ac2268a2b07ee0fae9b28a1a875f059c38682631082087c11187c103ee0fac9c041c38e1a098c4208225043e088c273839112b605d40e183af13ee25dc0fb853d180a0faeb6b934e875f0ebc112822307261e741c8817509ce098c1f5853725b20d2624e853f06910fae1128223072205d44ac8085075e070c13187c102c60e4c39284e70e1a4e041f582bf0fd50fae3e093510eb608140fe8901130e251443f951b07d60d9c4c6495993260ebe42081c304c61f0411282230722075c1c9879d0e4a05d4273870d043e007c00980a512ea5b7c43b88dd0eb614dc2c783af093b260c29c8986875f1d6c24e83498a7a29620e1c22504460e440b1817512b6139c38682631082023c1f0801f0442004c51089ef12f615cc29e81c31256029425b8089075e3d841a38f7c83870894111839102ea25ec13184e7144214f42b9895b13de0e4c392870d1082087c11089930386256438682631082088c1a490d10c7e260615f8a2a8693023c386826310820f84112829b057e28ac3de863f0eb6442c4c088f683870894111839102ea02144bd826309ce288429e895b13de075c0b183930f3a1c94386808f07c2088423d858f221243348508a2506920a6c3df81c293271c34420821f0b4e16d411194f918591c361318841044a088c1dc83c30e1a27c44bd4263908208941118a3504c60e7c1db8a1913e22642131c841011e28d411282231336098450c84e70722256c0ba8a6102c6280c4c8857303ee098c4f4835f132621f41f44263844a023c420899b04c2098c10f83330dae087c11283330662286426a82f112b6280c51a808f042a0884539836709ba43e48229095225a449c11f85d129f5266e51a82250442088c84890b321720cfc501895d256a29cc1b8896c932b27b44ae8a169327023c1f082250442088c1af90f9212a42e41a3829903a9263e55c97011271262643a884d10fa0f84054820111e60d2c0ea49758f825c0498b891c90c70d941b389689083089410f89a313721f04431884112de07dc98b887d10ee208446e8975132e0cc419980f70d621f0c4d684e7133e1ca40b292bb0eae063c29b8639010a)))) (q (q (ReplayFast.packedGroup 6 0x1f343e444058a9e589a1f8c07727550e7633784048707005414b808f25850df6a8184e885c71bd4171431b8f8e5812162c5ab2bfd0a661b895aa84c707cc63741c58dd658220e1c7c72be904ae3d3835c814f121c2ab84668017098c095800b0aca088c0538225011e0a640e182612166088484881c50ada19649b790b906ae0cfc4fc4263811e0a640e182610446029c005812b0ada0b120e1c1c504c6247c25681c2838b0ce409580a1025607148f583390412035214cc08f052e098c160800b0256098c111822525724d4c1d7426382562f4c00540a7814e04ac05080a7025628b4005423d857e26ca0e2c00b0ad604aa0a7c0bd107d029e053814f038a0e7c1ce823d0ae605bc100808f01520f841128221132e13b418d8949136a1f1c1b883f110fa07540938129133a0bfc4d5423d814e07141ce839f00160ce43e8812b135a4af436e8996838b029c19c89a3074a2764095800b0cb215b49de41c3825607069a989ae829f029c380892a814f0894111800b2572029c50b8a05133e0ec418d89d6814f0894111800b2572029c4aa8a0509da0702053c12b044a088c00592b9014e1f140e140a7838a0894111800b257224a40a780a713d90716112822300164ae41b88a04814f0894111800b2572088417f8a0b0dca04a40e2812b043e029c4eb8a0527a21ac43ae40a7838a07ec112822300164ae4053887907e228120a7c1c5044a088c00592b9125207ec10f8369140a0fc443c9583029e275a0e2c12b044a088c00592b90a3a070e2b28a108383275c1d8899e835f254443189fe82570714112822300164ae40958979011e25bc130823c82570704112822300164ae40478297043e007c00981af123e235c052812a835f06bc99a800a83830a6406582250446002c95c821f003e004c13180a50382070c4cf41c186fa070414c81af09ee059c2b9808f03ea02a4112822300164ae41f0849d0fd207541c1887510a621bc4ce970107d21f9c3c6833f11e5127611282210a42267417f89ab02521272290c127093b4fa44a4437d8532032c00f8013093a02941be800b044a088c95c822113da1dec4cf437d838213dc13181af001626b432c837c89ef032c00f8013014a148224ec1c1053207d406581af044a088c00592b9011e007c110801305fe029424e84f7070615d46fb8a0b04c226aa27bc00b0fa613dc29089ad1356152c09492a7129114860fa808f0152087c11180892dbe4eea27bc00b0fa6089411192b9141e282c2a58129254e255224ec00b0fa6089411192b902ca17ec5074383811e02a41f0822504421fa40ea887510a65c043c687c7053e28744a78a1686fb1f4c9af4263811e032c13141c18196070214dca3112ba27ba0e0c2250446002c95c8a05011e007c00980a5134609840e0429985320e841d589a285330894111800b25721d7c5024265a56a255a0e5ca0502ca25ea0d7c1af038b0894111800b2572252c373800a835f072c4d7896f03f20894111800b2572267c0b281af038a0894111800b2572267c10f903706fa023c110901d05320a6c132899d134615c404783e1044a08843e68ab910fa21d40ea872d117109960478299053615c41f08520838b072c4d7849d039626bc4b781f9044a088c00592b9133e05940d7808f04ca007c00980a5038a19ec1c184f71efa1964469910a89ef023c14d891f015215c41f0837d09ee2674290c9470f9a268a27bc571011e0f84112822105fe26ac4d187cd1572257443a896113690e0e33d8013003e029400582211ec2196446990a4839706bc112822300164ae4047821f003e004c1308a110706072c0528929185a13dc2588a1489ef196400541cb857e0894111800b2572072a1c1c2250446002c95c808f04c225e41db8a04838b247c4d784b1136506be0d789af038a06bc1c1849d857e12ac4d94383844a088c00592b9011e268c4b7891f0ebe05940548ab925da21d219cc08f04c70a5c16041c5835e0894111800b2572267a0d7c2250446002c95c81c5142228140d782bf039712ac50a41c58446087c13183ab2046089485981c500160ce485c82f50396278a19cc3ab057e0ce40429337070612ac52e43838446002c2aa82c5858a433219cc22307560afc005821f185a13dc515833914421cdc24e84a514350ce611182252166059400587310a760e0c866886f0eea208486983392a4d13de11183ab057e087cb6f81f902ca002c047822115724f0443a886907061c943c88521093a13dc52e449d9ed6155424e90cd03123f92290c08f157221d44269365057e087c1108a4109ef1e5463a449d8aaa4e5c22c878107ef137423f4263847a0e7c4bd423d8446087c81182252166002c85c82f512e6072e36e8332838b088c005821f003e004c05296df035e07044c3891d0962262c0e28659043e088cb6d9030838b002c10f82230387196461641c184460eac7b58089125506be009801f014a0894111800b2572023c14b821f0ebe04ae61680df8cb20b02005c08f044a087c00f82150446004c42082630e1a070c0d7812b03820294b6f849d069207141fb85210f8225d413089530e5221d443b90b320463dac426886911ba00d49b2935707061d5c487897f0396037c0b6949308b20a7c11e90c90cca002a24ec5a70b6a2104111821f0e1a004c00f812b03820294616865d0d1a) (q (ReplayFast.packedGroup 6 0xffe42b800b079612b425b43eb8672089411086050d1618641ab83eb095a0ffc4a186b3127d0fae53683eb0d6629a21d7c08f05e2215c00583d10aca15c413083ae8ae30d2c33341f183e2215c19c834b0ae21c6425685768e33002c112821f193606c44354577843e088c4d780cd08ad15c60f8885706720d2c17886390d1619642b893530f4e12b41bdca6d06f61acc38c8a6883e3215c19c82f10ab207c432c84b785e20ce42ac892b0016250c2b883d126a61c942738939126a081425b45598f3a1f442b841f1925615640f882050c9224e22acc92b123e02d419c866d06960bc4005839b07d221d44348559128615c41e8872509ce15dc49a44b7816a0ce43368539096d1566047829700160f2c4949323126a24dc2ac877c90d70334a52485785e2002c19c83d706960f3c39c87d12c65213e7a58f9506063dea229c45310ae494a414c3191fd91e264ff835f14611c3e377871c8e170a1c84546e9844a08844ce92b512911b8e005801f002620a2333c225043e088c8589021060643122ecc517266115fe10392ff02264a021aec53d12e10d2e1ae857f2ef60d2a2bfc35d0d620bc405a800b0faa186492586390eee5dec1bd857f128625741eb83d11256249c2b492f906be532449a457f8d6202d43ea8619249618e400587772ef612b41bdc00b073616e42d385b50b5e24e44d88a6d144a15c43e089210e4a536a1aec6b105e2002c2dc82250b4e088c93986e10ec61db41ae837b06970d2c53284ad12790dee05a85b9044a006c11085af0cda1a44302837b05fe0fac1ffc3ff095a24aa1ffc2f1040a12b449f93b50a321c3a1f5c5b9043e169c2da85af044624e453489b1144a08041b6870f07bb111c22b437b8afe108424d81e703da0d54b7a435d8aca0dea1a5c4af095624e205ac35d0dd202d41ae935309460f7205ac0b5003e004c05282f100160f5c1e7801f0b6a139c23386590ace120a05ac35d016a002c11282230696279c4ed84a713c64d4c1eb837b879e4d740eb972886970ce41ae800b06f6197c1e6834b0ac20f762568a3c86971f441ae84a707ba0ffc1a595d907d50d2e1ae84a704020d2a1ffc7d12bb228421eec7d12bb226ba1a5c00b0736023c1a582610f124d94427886b26924c8c0b289830e16261a1bdc35d00160f741e3837b148e28d450c89b9094e08041a58a6d0f721f7a1bdc08f06ba0ffc50d8a0913520dec43a8869264628ec2a68a3d095a0d721ffd35306ba129c1f589af142208043e0834a87bb0d741ee897f094e257c4c343dd86ba0f7452384a712be29b21eec35d07ba129c005839b0bb2139c1ff887d12ea257c1f543ff83ea002c1cd882107fe268c51080890a7a4b821ffc3ff0112123c4af8a588bb30f5400543dd86ba002c1ea84e7135225fc5238a1b0bb228ea1aec3dd12560d744a1892f016a24f4333820526a624e2333c91f12561f04005834b1252139c1e38883126a248c392879d0f5215de25b85370a72326c49c44b792561f04005839b198a21dc46e893b252a18e449f86190d210f76495835d128624bc005839b011e247425b891f07aa139c4ba893510ea14f424788ff269d0d764978561093e24e21a5c00b0736023c1309221198902d645e834b125e02d42b08942816b023c33187bd044a088c98495d92ab224743ce81d7016a0e64494434b811e198c0e484a90ac2291c3de8a1b00160e6cb8088750ac2291c1a5977b14850d2e112822104465764aac879f0f3a075c0ec835d073227ccaf28a088543192c42b9446816b059404780b50aee002c1cd8225044212dc4958cc510fa21d46ee884d07ba048c15086e306960d7449343ff80160f54273808f01520f842d385b5135a25bc4dc89a9134615cc393816703ea4c5c33387c107fe21d409188b90dc62624487899c91ff21341439364917b23fc45e49ab8c7e31d24cfc5d30cb9266e02f9540932714f4b77412bac420b543cc812a92fb03140134551897a4ec42a8962a92e3059c93c889f283d2596281939f0de60baa4b0cf2b087a46aa4adc307045525662a3858f03b24ec24a9c32926e517e62fc970a8d77096415b4015802a1aea4a8c0151761118e00a84628e77005439d494f802a5d824a6c01526ed252e00a96e68c1b00543064947802a5c7a4a2c015265d245e00a973e922b0054b5d4155802a0552489c0152d91243e00a94ce92030054a6648f7802a58a2479c0152cc923be00a966e91cf0054a9948d7802a4672463c0152a8521b600a93fc90c700549f64861802a4f72096c0150259217e00a93b290a3005497447ef802a1fba420c01525211fae00a92b68fd3005490847e7802a498a3e4c01524551f0e00a88c68f3300548fe4795802a47ea3bdc01523fd009e00a80268b7700542dd475f802a487c31984628ebb1d3c2c94265844a088413289ee8eaf11640a7474d8e9a14642868a528e9b29a42898a4a8e63089411092b48e5f1e7c324472d8a764e5210ec0d90d2e0872394c9f913e612944fe470d843e088cb6a40a7814e1202380c9e30a72277a373c6ef29611b9637f96b28ccb07e44be437b8f820dea320c3bb0f850b1e03082c68bf71cdcad142e38b720b8a162c6eb0589171637982c48ae35554005455382f2154a046c0c50119152e39b95f08a4300d460b44f7825e4902276c2050f310dce09a8372893b) (ReplayFast.packedGroup 6 0x59405a80b1015a037404587e510b220f43ee882d0442048c0a1822f0b2a0b4406f96d9067e424a06fc0a902ee250c047829701bd050e0e180a9124605dc4a1891f011e197c4948261052e087c11180df2061048e10f8221044618e4146901b0e1a0cfc3fa824881bb3d1c7b3818f01ee00e406c95930fba3ddc41696a4816b02a40e18923001605dc4a183cd123a197c4948165123e08140478261125607dc1f082250442088c05a892701ba42346f8819081bb023c1f082210446037411f81d481bb08841118dd7067e37d205ac0a90386248c005817712860f3448e865f1252059448f8205125607dc04783e1044a088417f83551262048c2ba81d4815305dc0e180b5015227a44ec80dd0f961f1c4f388b30cda186448840dd932e002c1cd822504465c0443e8875104221a406e8973079e0224273972913be058c0eb9529096a278c29b82ce81bb265c047800b0796275c991934513bd02a604780a9016a002c1cd801f002605a432f83cd014a05bc06e896f12f209840a1970110ea2134434829f26461e444c1934902c64c1a0a1c00b079a1f2c3e3898b131a1864368871e81bb05a406e85b90b4e16d42d785610695037600581690cbe0f3400f8013014a05bc0b680b501ba070443e814302c6059c9838a0e8383002c1cd970115720fa43e38a11142e2654a8d836512a9050e044808f0152002c1cd83e1104220240c788f901ee07240ea814302ba255206ec0890386002c0b4865f079a007c00980a502de05b404780a907360f84112821f044609840b293bb1e8e3d9c6c982050b96208440481d5031e23e406e8143284105be0b6808f01520f8411282210446268c0e5897b140a022413082051b263d9c7af81d5068e048c1aa89ee82db08040fa897a82d305dc0b48201146905a60bb808f052e002c0b48a1909ce0f1c1608a611322059c4dc80890ae628d404780a900160e6c1f0816d11f205bc43e882103aa063ca94814314da16444b6416f80160e6c10f82212e021f1c29a8a7282db29844c889b9011228d4005839b100a201c40e887b2a525c0453687c72ef629ca0b4c1771372070c04780a9016a09840e0816502da05bc0b4899114c228d419c821d1006201c426887b053e1e34b91421d801628d40478261123202a41cd82150cda15345368ab910ea21dc4268849053a08749dd80cf052200bc0288264843b021422c821c8383023c13080a9040a072404783e1044a08840ea812303820d5450141c18442088c0e0823f86820d1c8474205811e0984005839b10a621bc14f879126910706005839b011e0f84112822104460dfc846886f032307541a290b082ef070419c81c3124624ac05a866d0e8e002c48f8177010a0644102893509ce11641ea821d8aae14aa102c00b07361f044c7887711ba21f44108939040a070c491890d011e089410f822104461c9c9e08539125224ec95692150eb20f1c31d828d050e242c48e901b203e249c70d823f043906460e1892312561f0405a800b0736089410f9353271624744ba893503ee21f443b87270a7a059c41088dd032203dc1f54177925602d40bb893926a64e2c48e848f126905de48f892b016a19b4005839b011e1efc1f7820510fa21dc407884911ba05dc49f87d50c32492c31c82931276098429c83da82ef02d4005839b003616bc28c92ad0aba14dc29c891d02ee24d20e0c747038602d4005833905360ebc0e083d509ce0d220e0c00b0382139c1e38700838314dc33683ff0f820804005839b198a21d4434866d096e0702295c83f03c6076c45741c1838214aa25bc01b0b5e05da229c4bd08410ffe29b801b0b5e289429c8a2102ef11640bb852f097a108424a43af86720a6c3a381c3016a002c1ff845309ce155c22c928507a21c9425b800b0736089410f82010f8233149a888770c72237424187590dc60eba229c4b708a614ae2568a5888a708043e0800b0736331443a886908a60f1c0e0c08f038212b49918a1088a712b44f143ff85360ffc256898687ff002c3a383d507fe114c25bc4ad1449114e04484e700160e6c3e084ad10b90ffe2dc85a70b6a16bc1a5c4ad13610a6e33d80b50912002c1cd801f00264d4c9c580a50536268c4b789ad04021f04662848f0a7a1c9c43e887726a221cc46e930d242a114a14dc7d927164d4c336829b12f628840b3853d2e56206c44e930d089a198441f429b80161d1c1ea83d70736089410f822304021f04662887d10ee208446e829b130602241a584b5032a03dc1f581630e4a0e621f5c759075f1ac419b434b8fb20eba14dc2010f82002c1cd8cc510fa21cc3ec866d044a088c393829b07321e9c1a5934f075f14dc2c4434b8402002c1cd8225044218e492586050c321c8c1ab80cd091e26344bb844715a50a6e0b181d703c6163c41f8537089a14aa132c7e5106a5a920e1c3390696089411081c305360dec1d7826506da25a495a89fe875f0cf41b1878886f7186438f429b86de0d841b5829a83e31084a9c41c386720bc42ac80b50cda0dec48f89a30402023c05481f100160e6c1f4887d101221e447480cf03861a4442b85b90b4e16d42d7865926a60f441ff89b0838312b40e041c38b72169c2da85af0c0a18644db844700ca070c374437b90ae0ebc44187a700160f2c17883390ab202d4336834b26a60fac348863906f6))) (q (ReplayFast.packedGroup 6 0x6940cd897a93cf0e2c0f749e58ece1dc41bf47458d561d12212c9e51df2109477b49e5886210f48b449e388863db24f0cfab1d0a110c7e549779f3a25dc7cb49df92961e0a4eec36916d9276e1e18b72936710f48a049b1936605344d849d98546588a280c05f0a01275e7719127088244ba4eac5b90cba0a8c4dc49d397c20eac67449c7938e274c8cb87072311274e382870923190416a68810488534704abd8f1108523c6a200d73513a6100476449d3885210ac76749d193a6274478149d393a210c48be49d1885e112477c49cf928e1c6a4e6cfc124ba3e9a4e5c83f2e6654e24e4c10b10c5271e89b91330e0644ba4e2cad7075a2b924e0cad106ca2b824c8c9910f4e104a1cac077072a09ca4dfc075014926f6663836916e526ee67583ad1a45261e2ef94e688cb11940ae4885910a261a4dcc9750cb926de0a68147202926ce748814b1dfd26c60a39004935b3b8cb5a912e93533b2c0a38fe6933708ec59b853506a616e42dd49979e02132c77e499584762cdc0f787990ae12646368898f8f9e1dfa19cc00b046a0ce24c6d53d093e2b724c5c1e303b606e24c4c7a70f3a1c6a0d5c1ab1d52112483441ab887610f475941a1835606840f74885877222124c3ca9707862b924bfc30d284125ee09f81ee92f344dc18c8ff892ef110c73a4975928e0faa4b9c76b0ae525c6b1e88c692df12b4647496d862241824b4c3ff04a92596a58871f0bb6251a4abc0e7004d255606980d103dd250e0508938927f08240ba81b6927b53741748135123124ee3e1877c92731b5ca8049378f2a493249ac363198124c66118c0d18220d9c459490b95522a941b38ab29213242c484492f87ae56bc19b492b89ae0cea494c8eb1165249e15183ea835f06bc518895706d227ba486c4ab1219248e39d852c92430c341889080801300cc40887ff00111f9e0a587e6923f50ec19b4229a89208a248ecb6319be302248dcd0706ca333248cc3fd06b617cc30d490d893e332a485d643094630fa484caab155d23fe3d5853291f3173ca60475da4be1d7246ac619117b5dec57548b98ef61412457c0351c15226e04c802691071bbcafe486f851a187c46947b78f6e22ca435c46306f11fb630f87ec90bb5a7456248578a6a0baa429c3d1115e0f52421c4a1093e356a41ec4a117d1201e40384a111a9201e64c84ab192d1e8e3d188071f6609fc870480785020a347b748058c62119a401c7550b251fee0c883ea8fdf1fbc69b84a315fd1fbe256968e8fcf0cfc48447e58e7614ca3f1c5fb03051f8691692f724791e4e01987931c151f6614587bf85123f0a3dbc5190a26327a297c88906320c04891446188c214ba3d7c301061a44023d1cf5120e20a1c8134791850241220bec17d02f2009a3c6c519185d1406280938e8f13162c2c481d927f51d9643180d48ebf0f9409881ee8eb355441c94731841213e2391d2a30c56120238cc4bd1a891c4e25e854f27e51c361c182b68e030a9413d429b85f20a6a02ec05d00b207ba374c19903dd1b8e71683031c051af608d8aec8d6719b441f84992bdd1aa636b837a8c4b07bc4a686248d4b1bbc39046678cce1a940a681491fa91a96752814b1d11199eb5e8eae8cc3172c11541df83be266a2fcc1df0bf105be0ef816e8cbf077c3af463b83be1aa2312c1df2af916e60ef86248afb077c3b2407b83be01ea0e7c1df039d15ee0ef972e8af3077cb84457783be59722bac1df0d4915ce0ef972c8ae3077c8f2455d83be5cf22acc1df2a75155e0ef954a8a9b077c93b453583be4d9a295c1df278913e60ef93a289cf077c3f740f183be03c225bc1df16b512d60ef87e087ff077c95243eb83be1f9a1f0c1df243d0f6e0ef87e2875f077c907438183be477a1bfc1df0f6d07be0ef81ee86f3251c38e436183be0664abe434b893234d21a4c1df1336107a1a3c1df04421d843b58653254a16ea1a2c6a31c1108163fd94e483d700d43fd41df840a07ac3d185790afa077c3d7815f1afe2e041a28720840b111c1028e5e868b1c4c2168d7685a71a6c16943418d2e0cfcab3878729050ce65f885ba85ff53f42d0927485a300349cc42cf94fe0d7c54142cba4162244a3c429d8502192a14dc33f1769081638982051c89099636b871c84c31744a40423f86c2330210ec5d105ea522210ac37910850816218842d1afd075618a828b045620cc41888cf2492072e35e859b24d1070e5508a9b0a722a720e0c2eb002248020c8c5670d9e4ac20bbc7ad0f4219cc33780df0e3905be346975882db3f3c13f90f682d3194432b85ba82cb15ec15186d10f9e1cdc3be87b70287194c32d894682470cac1c040df8daa1b142dd40dd8352193205ac0c1018a217a058c965026e1412056c66318e902a60e1800b0736023c0bb80a91286248c32f83cd125624a448e891f03ee0594056886f10fa4b6c9a440ad811e02d405680b10152070c491800b02ee250c1e6891d0cbe24a40b2891f04c224ac0fb801f00260294486839b044a087c10a82210446208444d80dd0246037c16580e1124e0bfc398895d1262246c27c893e824702a40bb89430386248c48f808f0cbe24a41308297044a087c111901f05820a3432c90b681bf085405481771286002c0e18923123e0f3448e8223043e08941cd890d003e004c052892b03ee023c32f892904c2) (q (ReplayFast.packedGroup 6 0x118639f871882ff05fc23041699aea05a209bc1370e9535d615f80a89ae70c741c285a30b4259a413c46558caa193c15f80a90b750ffe11d83fe87e707d41f94d719abe5a52469c28d11a52186b0d886082ab002c0aa4cad86260c548014c3b975a30ea5ddc48108ce0f062a78486876b32b41e083b507762eea6b7d42729362ed26b4c3592c361e624fcc9f904420d521e0cc8f07822f7a656cbfb1a3a0ecc6564945ac3625126b2c5750a0d357eb40851f0a32258a6a8c37106ce2d724eed52313b908fe11f8b579aa22d141af8b569aa30d941b58c7c99bb2e541b28cdc9a9b005438e4d4581de07ba6a1c2dd0725218e00588629a831f5438d4d3f85b60e42686cb6d0a2a34325f7cb130a2a2fba698c77b0a0d2aae28d8aaa936b25244da837113452c6e58d8b2d2c7230ea621c371188534be5948c5506e230da49ac93506fd349e60c8d27182134561d48e26963f2c7c5904baf975e582c61e4d019a2a30da04ec097013a009a583cb0716411cc61eb873107a1311e6808c47165134b616a92a0975b2eb41dd8c5c9a570e846d94d2787762e72623cd010a2a311a692c7a90f052c7e59783a3163d3456af68c5698570e8c6154d11821604640134d0b885e3c72583cb2f07762c1a683c209014203525d7c3b507662eba680c50d0a362c9267cd6e90efd33de77f84492311292e3d38a4a924b24941eb4cf5940a0d6a679c4710c6d299e8a08db720a1081682591571f1a00d4102494d929a299a372c6e52d724f62678c439085a44e2334c6690cd6037caef4cebac7e33aa1ffcb3707fd33ae98f87ea99d3067c4aa493f927e0f4266fc21101a923fe0f288fe99a33d5c141902c999b0a2413e8f72999744bc82582891f1933060f080830f312f0656b8bb907722f02287c00b0a1e06e265fc3ab177132e616a8390996f38346f9827d1b7d32d68948ee3086e44ca5dbc39f076e2eda499cf8712664112657c39702f2215c1c94caba19a3e6c13f905a94b35b4c52c8f7104fa3d5252cc283051240aa2acc0a10412484cb5f930f01aa156452c4c9f8142326e9878a1a940b244cb5f457b8af65cc42dd47878f0e503a379c6f31409326637b860299070f8c0f74c818d9e5c6a607cc0f1d6916f601785bc945706b451583d698f31e943da869098e710f489f4c0f981e3b42637d0b9208a0a0489a4c698f3e5242633c5a90845318e1ea83d705aa0e62630c281051a3dd261fc287219d30be6178ea1050a3a9a617c28105163b12616c19f070e0f5260bc3212a3128ae18f8a2a973f30b45cf8283051240c23eccf550fb23e62533c17d07a924565338914981f09f47824c0d981a10f422390d8981b3b1c21c8eca981359c48764c078ef61e645ad4c05a18609f489a4a47948e46f42238f1a948f10b45234bffa0de111c2168eaa969313642414b3b96762d245e783ad17c92fce143828d1b751efe8c587bf20fd2fc67398ea5051a3bca5eec2891f252f66145828d1f0d2f4e146914097870a3483e49e39eb20a1c81748d187c60e141f0833688530a3c142842913c639ba214c28f050a3dd2200c8d108020a1c2144bb3863a284a5d8ceaf051a39fa5b1d6d916c60a1cb714b639e960a047b44a27a2b2289c8254b5b8be61bf25a4c39f07722f6259dc3b707860eac6764afb8fa21dfa56bc3b1077a0efc5f24ad38d560cca55dd73104a92ae65b6851f1a352aae28c8b709537052c0a68e8a93f31bd41ac49f793f227da53fc3d52ca60f5a53ac47509c529ce03e958494e30e1417485b12a6129be752843d208d29b600e827294d728141ea4a698ba6290a533c03f02b917362e685d12c92422a532c5d50ec615e24fdc3990e7a27ea531c5d50ae61b82530cbe317720d8c5e24a5f8c56539ca8889470ee21c7252ec5d32e425bdc3b887670af1296e16a83d494b302dc4284a5797fe14fc29c8bf291271eb44494a558df623ba529c73d0e8225424d9c9b31de529462fa9730940b0f8c1bf83db140929363d881e90a11292e31b894e9493043c0134a4788623caa4b0c961088e10e47884a3f8f4e28fa4f3c9e700f5291629f8bdc948716e432e4a2d8c6628b251fc6370de928f6aed8b970a322e4251dc0eb10ad284e3a192cc8abb284c2ae4a398bb617b432e4a378cb6194c37a4a358ae64eba2d3c5b50b4e1972519c64d00ee0f1c1394a319b2248d49884a2d871a09d2515c39907a9288e22e883e94433f043828fc4943f077c2104a1b841206da50cc3ff0ae11dce3b48772942f2cec0ed95ef0b5215c250ac6f506fd284e3d3838906b128461ea82a3079d28268299035060a3f52468ca09296e110c4684a0f9e5646ac22191d6941b1bc42094a0b8f9e1572504cfa31f5210dc73b40b1837e02c211fcc8f047e2db2503c627140b1cf42dd493598e61bdc2dd4889926a346a297c8890a5e57cc8404a03957a29f41b28aba940315a41ea49ff937a348a4eeccc113ba346a4fec06516d907fe0ff8a8281e31abc07884bf027d0b96172839913f71d042dd49b7936e3a740a58f2a8c8b351c32249f9990239a40a58e7e8ee71dcc1bf49f7990239ca4facf8d0e063e424f9c38b033e0f524f8c5f9083d1bd637c86f50b7527be7998ecf05023aca4f6c27913d716c417746318c620dfa4f4c0df066d065e31a929701be065a4bdc37f073214d437e452b8a56) (ReplayFast.packedGroup 6 0x57434482bf0152121c02d881509b6299a02dc93109e24e1c98c805b0de9299e412815d021207640ee82070c2a183c12d8d81122a19843458b9f0d1e1a2415f80a90cf6312c9c38d6510ae24c430e904314cd19860ae82bf016638c420f84f08b27164c92f86609cbf53fc41849158576209434582bf04f6120405489149b03590441249db93b6397c58649db876e276a50fc1391b010e1e1c383549407108450f801703050b3e1678a028b6f16dc1fe49cd939a3aac741843f1ced3aae220844b1f51235e18e88d693bf0afc05489de9d433bd4220914299e3252c930442b99e23bb4215913c904b257c412496f92de2af24bbca97095a0ed2412c9771049399e6df82fb1c0119a633486909cc72cbcb068c3c9cb7396c53c4e61a2c2459c3a9915e99bb337468e4e5d9cba2ca272fc3b91631397661b8365183d396ea058aa89cb30afc05486692ea5303e6178c0e961704ec58549778c3225da569cad31c81395e3108de69a670c548a1442b8856451a585c0c52d212a5eb49969b152d29be04489e196162f14586836917c525de537825b104910a64bb842913c120964128e0e94df09745378825057e02a433d868b1cae0aec30a860f1cb24e1c278959f12c234cc210800d002e03145db8d350c3a339c46989a71cfd396615f8e4c9caf1a2453782bf0c2a183c72684f1270e02a469984211cca003402d8bb694df209440a4a6794ce50445374e55887a44f2660c1e71981346e1e183b713fd2e4e5548ab306e229e25a2cb451a362e4c5b64d1b86de0dac68d4bb397660f5a727c2bb04f527164e283b91c9d394ea1183c705fd2d164598c8f06e22d125c9c36d1725393e572839f15b5353e086819903be009a379c2bf015237b437992a298df0eac67f4bd787860eb45eb4c058a7a353a55ccab9180a31ba686c2bf01522da6345865112c92d5e36b94d8904b0afc72793211ca61c7ca5888250dde2d4c36b8b4096a7343428d850d16d12d065ab8b410a3614341af8b529ca72e04728d3871c992d96a95920096bf2d945b983ad16bd393e15f861917024e1c9908e4d93ba12b45664e4b8d8e1b642dd4d6594a216ec4a78d649bcf172c6f382309c8f3bd418c8e8e9c8b391418782f91d45391677082f51d6d390e87d90470606450a720c33328c20cea71fceed22b2412c8ad9155005e1d762e5875d0459016e21081cd00b638f622d883e9c7718844d34e39ade2073271ac7d3267502ee05d8cde9c675ccc6994de5876e271a443c8871bc92456713815d096e01dc10689149c6319b415f8e65248d38b617883d68cbf088c32f4ca399460a348d04e298c42234a25bc223007e01dca1b8795096d389e0ed926a9c4b17d450f4e1f863e5352138c271056d2c8e5948b231655226e04f889a9c37155c2dd4e198dea0d6a699d387083634cc2fe835a9c2b0a347d34e0b8cee382a166c0d90599383e7078f2908763c32707c449087a46a26fac3570a020d52604cdf518120a2c14090ca9beb37d483f4e0b818e0ada704c569023a13a2703c4db1c0b1ae49234e03969212025b2c3b9073e2d926ffc6f506ad1c2e7ae870b20653016142828b20412f7631f8b9a97b318bc31983e094bf088c52f4ab9980a414235fc6bf15722f748284b5583c60ada35fcab917b22d5235cc07908f9165635f85950d7120364068100932718fc3de89929bfb153c7214a49823e29224fac9f51f290e0606883808fc31f8426f4dfb80ee37e615496589bef116c6f84df5a0560a1482c4df191ce053a57ac53d15e92d06286851b168137be777874f1de537ae05d95ee910f221c82c830b210125e64bc90449bcb412c897831522b537764e982ec95733e1c822828d22692aae5558ab89bb70a247e54bc39f822f0c8eb4dd79f3e46526e5cfa920d20a348d64d7d8b6235f2517cdcb08411f665bb80fd10791efe3df8a2f0fb100260c4800897ab210415b4af197aa2bc457f84a91a6d2bc625284b115e128be1478a2e973f5b7c5cf4c2b98ae30ac61b47e993a61fa26e7c55b090d372e93785f89b8b1dac3b08a1494af078452b4c4198a6127c62042e582f20b926adc1a9033e07ba6a2c3e513a64e9251fc7ad147d2f565818d5b094e34ea4e9c0eb1a8921165ea89d31089370e22f81829b734594181910297db1f5c5f64db39b6657145964db38a26147c5924db19ffe413c18091029b5f176c2dc87610cb936b6b3d86a3190703bc0758c8305d115262a494ae8c631634403836b16ed18b6316863096ef2ddc5bc849f172136964739768957f56ccba08abf094a2b126cfc3712c7136761f589e50015366e1e183b719291b3636683ea9b2b039cb54457ba5ea15ea4e7c7cf139d364e3e78780942b0f9450a4d8b9f7e061c80847238b5216842d887229b030c741aa4a5b8676296c19b4d7fa5ee0f525fbc7ad0f521abc473483da7b620f45fb441388265bda6bec5a30cb935ee0c2942c97d72fac54f84a717ed35de2d584c89a87239c24d45d98f8e17625dbc6f512892ebe51b8ba18546279256bd077223e0c048074a5783b206d251dc58114ad0d1e32d834686830c441a045d986e217622f5c1ad0bd527664ec8ba0942f2b5c5d749d987622eda4b8c1e914750ac61588a1692030afc4ec474b8d0a25c214ec5cb05391aee33b86ba8e7f1bec48047198e7a350a0fcc1f92489)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x352427b8e2724fa139c492809912ad086e765821b1e3d309e8d684491e212e8e7b394e695bb2b74693419183224fc21d3cc27074e2e8a633c27304ea005c6334f77a6220adc70596669b830ae413d4daf8f4e1e746d743a5874a32fa0adc79510be056a6a5d15d1ffe06247c84d49841a5afc0af443793c6104421b87a298034c4412e4bad975a0ee41db8c0093d70e144f595e6999312846644c61851e3d624f1d6c113c63184b604d3d831215125fcc3d7079e159c39c971a8e9b04cc3a684ed02fe1e525d3cba717f1144e36b83d689db2bc46a585131a92543469e41ff89da07fa0fdc4ed1b8207ec56f4e3583ce03d44be4c6f85023de25ebcbd718de30026e0c4ed03fe2db25c2cc35187a4c345d14a45948a2e126cdc281218d31f600e84c11a6102c69cf80b0978338d498483d695bb366c5e0420395ba566c2588c7c83ff080c0ff48579b82215a7b5c19b02413d2e2b384e89e2f01cc0644e678df2073a5a8cb5116cd34ce1ff82549a5b3c5c45945338f5214ca4b2c68b12c925e67a5897906160c1c84249c193822a2a48dc3071a65204e409891a86c307941b041d58ea2075210ac27d04292fee530960e88cb4f0c4b643a988ca399a172c02305c9046e08d83a88d7719cc5fd46a58fae1a92138c7c12e4902fe05f82708563078c158462f818e1aea15ac62f0569255e1128956930326040544a4181520afc520496781520afc4b3423d847a02a2078c1e701e1275615f89d492f70f8c4bd41978446065a49ec6a31279315e2e094c494971eb4525450f8412143a532c76d14c926561108994933708944cd436183ae0d820eac5c703a905962aa8164842b0bec10a4c4d879234b2602c30f224d2fe662b8c4d0a7a2ea21dec3bd0da52fd697b8737273653aa578cc0517f2300429c8bf4877b4f3c57883bd0786271a68dc96d29de410a668c96d2afe410a660ccc11c31333657b8cbb9a362782655c5232259204e1b88cba8da7204cace86d3155d2fae6668cd119552f3e37a8f6a94cf100cb1143bd97d6299c25883bc95333db40c6818b1e790ef65f58a9914cd08a601a8228874b0ef44ec83a5179d3dceab981e7257d2e7660c8b9d0a7e304a676c00f29e10efe6fc837e82370ec41d283bf19d9043608d810d004d3dc6a879624980b301429f853b1aad3dbe314899e8383177c0e04f6d9ff244c40c48f8697d3039cabf8be905cd3dae66083589ed325f441f4f678c564a8499c4f6185d60ba4077929a9ebf08ec12e4f5b94b22c6a7a9c24b058132fe4ec8c85197e304215ac2b52bdd3d4615782c09e8f1c341604ccd999a32aa656c24b270d25e682d830f232525b64bc8f47195a25b47eb4cad86160c247f0497992f232b482983171fa929863cf8a609e9b4b1c2ca4f4ba3d244c2503ca07072d3d1e1868307061e401a487c6f5121d3cfe12c93869e37094c1ad4f1797720dc45844f0999220dc45a34adb9b22097254ad69f152a2b6c1d08aa09df33be467b4b5596aa4d8277cc445088e3c0a76dc83f092e19cc2104ed98d5a03cc768c97d1d93239c41f4ec7a9ea06da1aec4b306b93b1605a849a9d575ccc24c8cf89b4337340c48da09c1f25f424d4ca9895628ea562cac5158e12b46544ac5895e12ac5624dc187c60b9a511c02712fa288a570c5fd26f12b7656e8ae09b7b50fc1154d1d89be34742644bef97de10ec21e8f349a9f068c6a74add95ba2b7a6c0c6ab072d35962b491f09abb1d843b585789a3b5a342744c05980a3572681c55b09d103a627484df01d24a32680c1db27c933ee018803b1d1133e6988922f1b2132660f181db0369069e0d38e0e97df3c4c22491ae95bb12942588adc961f2fbc28d850d161d320e8f981bf09c131f62548d028cf319e41bf497d818225f262ac0590935100e3d08402869f1e7c1a74a99894a2a625fdc41519311b8e3718dc0834f111c21c84451e1d06760d3819d03dd19e61ff867897d31aac69c4b7f8f3e1e9c3d68934953b11fc2488b7e94cf2fac54e84a917d129863d387ad0f6224d2412cc8305d5119617983071b79016e02d882514c2119412e8a618c32016a444c7d119f1016e02d8825022631f23c6d3b5095a2222141c08914c1016e02d878d0cb24dea02dc28300b620945fd82bf0506016cb6280a9104a195c3288a6722e2359434684ad24ce10a62148d0097f70974a5e815c95f70ca40ae44818e0e1c247e642838f1a373c1414429885234741e18bde88530ee41db8bfa850733ec3c6805b104a0afcb748c6909024c6412e82bb04f610a48b882831aca12b462a442995f64a0c53f42838b3a45c4141842899f7016cb62478d8f1a016c412825d2866045c63e4afb86520f5a3c6c2bf0f1a016c12e86b92eb91e364128c7d08f6016c15f92ab2dd200fc4df859104ba36041cb8afb22e2383c3c68cfa9b03159c5154c7d82ba209257dd6e912222bec0aa94d8911322244598c8f06ce31f266dc33f0ea2309262acc3718aa0d9c60f477f8f861dfa444c88906be0db466d4d65910a242a4efc7d113bd299e37a931880b72094347926700b524561ea831f142523d605a931a80b7209402d941724fa23d471284f0902b0aeca7e466188b6242202dc825040e360402d83d7079e20940ae87390d160afc9bd8e070ace498202dc25b0d16245441282070c2a183c6c08661173e) (ReplayFast.packedGroup 6 0x325a4cdc1e303b606da445d23513364e1a3d9c1bd141910769888e0b083a3dda2e8cbad0f65171651d9654874314fc57a42158ba2306490482350742491c03c8073007e08542b089bf2c96156c4af825705822f54705888b0b8a257c2ad8d1d1afa11f210ac3a11f3608542e88c190652482411a80b32a1e02a401f8a9514ce288c5754a958742085460c8e04877b4b141ab42158ba230641949209064608d41d09247099e11ec2b380792c9602a410a8c7904ae016c12d83bc874317441949209064630649238073007e26fcb2583910152179426c84d31ef22a5412d83a118f32fdc73243a187423be254ad64b12be16243198bd4874310a454a84a707412aee6c88aba983304742e84b5f938a2ad25a0cc19171d2c7e09c83548dc72d7c58f45d184b64dcc0d343c598fa1e9c3d6863714c1085644985ef0e3e18dc4a386af12a1049609285d10f4a4bbca3a412583d21ec409283c5022a133c2838215000e1e9438e8b80878b1744a3a41258dc604446c186e3010a04941e28d1505e23664a4c8110878b08543718111010a366409287ab0f4a1e041e294988dc70854a0a81e903ba057c3d28649000e1ec437145d1966e08ec0f487a503ba1ec42e8861900b6001c324815f0dc7134c64445d198f22cdc11d847900b50f161f1811b0dc50856904821487532a44a3a4215800e07a43d281dd0f62135426d85070b1e085436b81171701085626e8d99022217440ee87a509b6163c0f487b109aa141c0038d57286e0f948f98d1500160ea430884630c3a0854a0b8b4116a50ea60f481dd02be50dc1f183e51a2a2ce47008e0d1be632dc1d483c49aaf3d7c59b4d15a86e07940d689249913141c5c042159be6383470082151c253216730913722621d3c89a4c199aae0da466b4a6998f251d2327c5db0c9e3572342c7b50f421eb43428a68875b046c1d68c9518320e7c64443ad8e8e34541d683b9190940a6929806f28610ad624a82b5092d409e152825ca0474dcc12e502183c207944f34f6b81ca3daa285c9dd13c214ec285501f9dea0c0c76a4ee1863e3b8280ec67f209d406e0f981f7164140464b688b2a0130cc426e8332a00f05f494d4a45948a5a120e8c6630c7e0742801c5bb108202fa7ffd311279a31525bfcb7f0a05312eb178c4a9dc3039c11281150eca0694a7747f9803a003c136870c8fef061c50647dd8316040210bc5cf005e51a207dcee1088e448a027c3f90072085c03788af0fee1fe43ff87dd009e20d407d4f7187023dc27fcc6f12a593fce0d683812aed3fc63e886908eff002c3e786110c2e1dfa3c8d0bb0f22452a7f7c7392b6d3b1e76381bc9fdb093c15b4fe5849a0b027f0c2c11fb70aac12e4fc98efa3f2439a873312a12f5610f82c104ae2f527ebc84105813f264c4877c9f3f00d4a258f9e9eaf3e3c7e4830f1ead3f5613f90c0880f101c384870721110ece1d983b114193df63d287ab0f01386e56e89c6975706f46c58a0c8c9f1f442ea87610c9e1a144b98e1a97532e0442f931a8d9b08ec59b82210d992a4612c805a941b2a447be8ba8820b1a5c06c81048e371ccc39a8951141905a638d86910dd61bb40b44a919522257c5d54a91895e1a845484f7d9efa12b415f8a909f130454977959097a7411c5e98f889f7b586c1ab86a30b750efe9d583be9f6b16d400f84669e8b09ec5b14f3b857e136c23f84870c52541a79ccf3b1e8a0a0479c4dbd817a11b404c8edb029e04dc44980271272002a6a6c7cf0286194c6a64cc9822a0afc68c4a298b9e36f2486c115057e2ddc2c68365121a045415f8b7706ca332451442c98592002a7d9d62f1db502b6005839b015a023a512ca25095626024a7cb751332174cb90894f2edd3ebe3e0875a9f4b06241144d258f423492600d41b18013e8e2e989752e4125662a384bd12b2163c3d395dc9f3f00d41164f9b84ae016a182c3052ad53e662b681bc98ab364462a82549f2f10542844f9383c638d215ec2bd18493e2e94b8484987f30fc8ca4f819866129461c4381822a0e02618c00b0ab121c699a83d68c671e7c438419d84ee09cc3198c30823318cc13b410b841206ec08581190339362e7c08c511b153e068028f990312461a4c7c00b2a5a26240a1898e9eff12ac5f047d9822a0afc3ec4f7d89562eaa264c4c9038d3de623c84770f093b2e23c96d09a17159c9584ce580ee34d265fd6f729ce281a5d6c4ab108906d610481b487872eb469183c317c506d698781b497b71dc43b3865312692f46b7b85dd0b4e539c4fd4af1882211244f149d993b2112468549d9a38610c479a413f80be04fa3f2d61118710eae9e9851f15e10e861d083ab17a20e7c5ed43ab87560edc67243a78a965bdc3f243a593b20e941d38cbe9647045415f8b22987b510461e42498bd20922431c30f293106760d8886303391496af7852500f535262e596b128f5349e2fc84208b9b0afc4cc82b929f905862e6816098530edc41e459788e6165c41f4061844201840134ba5ac0256244734a078016281a3a5c5d3057e0ae4308874b13712e761478ea6874330cc5d283a1185127b619089fa89ef002c3e18d92871f2b746098b9d255a3042106c07d13a60e3c4f64115a68e35241068115001613dc0af4add942e2b723cac1a7283613c227bc099013e1e5208ac15d022e0f3c1f1820d022a)) (q (ReplayFast.packedGroup 6 0x55a200ac0070ba61c5c38a86110b72005452144cd93da0f5215ad3cd04f60ad2203c2811c450fe6ade8ab087cf222c6c843e594e62eb21f1ce91088e40121d4c04729dd0e1e1c383a920c20a348cc43a985120a3c84543879eba3f3c1458fa085e70c1c17983091fa507b63368ba3169507a629e872702ce07dc43e8877104221cc46e882b03264c2c2948faf252a036c31f879283cb011c01f848683bb07841c34159880e1a6482541118e0a1fb2003c0071aae044402485e52402001c0ac8e1d089235aa0acc111000e1ed40f687a507ca056423c847708da29a496c883f121905661f181dd03ca05640f48a0110a507a63d587a52c621964909947482b307740f4815f07ca056457b83e324620ea459d86dd0ace3df21d4c0071c5611246b64159800e517a092cbe72a6d01c69eb8c7b1625001e038921300e2044409283a902b2490c0038d611b0e11a46bc84cd15cd001e223800682b351d40ee87a50b1e0ea4092822700e207a41f183e70cf61a2c2418ded0c3205641fc8e211ad62d8c71d8df28753200408881e90f4a07743d884dd09a6001ca0b83a89003136408843a98e3a163c644412584b604949218dd0824b0ea40f687b5024a20fc038825b07ce0f8c6f681111b1e359c6dd88b5100223342348d8f022207a40ee81e50f62373447d8dd309ba13440db8da1000e05642838b0e824b0494575868b04b63742092c12507ce0f8c6f6825b00e2363c5f98908824b0444575868b00e207a40ee87b11692120c00381590996141c30c8b8080e304443d587b503da1e9423c847704b611b41d488ff107e01c40928dd11b9a371c57485231b9213446e98ecb0e9e1fba092c071022207b43da846d107e0ea423c812503d20f8c0ee83e702b22354a11890907f237cc1408e2087f30f947264071822207b43da846d107e0ea412d8479024a0f8c1f38d072846204c6f18115057e2cdc1f2890d107a2ddc6d48df31c4238446b580f901fa0a041fc80712dc9204e1f2890d1b7d19264098b5116f513366b1830d1ad50ea63d281dd0c910a7e59c811527690446088843b053e343c088429f853e484c1d4429f810a049412d84cc80d701ac14f4e9f9d3e0a2c13e8fea9d3f3f7c1428fd09807300c86e4e6192fa125a71cca611a61384e78084691df5383679884691e4137ae2c185449bc303646f041cb8ea2171c0e54d9b80c623da68ad6cb08923452601cc030516366a601d025050a41525cece6b173a3ad2149d36518060a4a6f2c6e50dde311a505c44918e91c6e38d8a0a9bbf16ec3e185b90f05225e2e388972951371618e93729b13000c118431781b60c5c6ef8d888ffb1ff491782ea912f20cc467883500720c6434a889729e51dbe4ae876e92e71ddc4b94d4f8016401a69fc01f200501be2e5806e995f078c8104c7d802231f24efc68b13bd12de08a84b686c3078c1b044e7824a139a08cc119265119c637b8f9683ff05e469f41fb83f616040ff40bf8ce202fa012c2bf00491ba60d181250dd131460928f7081e307a407847e987ce1fa2468c38d11a124f62ea893c97eb00fc6a74915922a0f5a526c3e3195d15ee526857a8aab15545fa4bab844a3b625d1c5f51c712c1e4ed8b0694e7176c6e24a3b8cda1854348476f8de223ba1a3cacd095e2472102c205229210c47784205885e1124773407d8ac2384a012c6a1004a17742e981a6804b009448094e714e650bc08a862b04460ae49db933904f63d9c16e8c4d0e724a740a785bb2d7e01f43a5825b0aae29443b78b81121a44bc66591551f1a0634506407d8c56539c53982b91ece009499c890104f6053c94e8c4d04ee4edc17883470ace263cb5f811500fa152c034834f147608145c0850709a62e8a102c115019608145d589dd123a2784252881316ce37945bd4bab822a44bc66591552986314441e420597562bdca618204996b0edc65a4a738c5637ac5398025068e045415c8277267209ecaf380172966261c4cf94e72dee097438f8255246a3b6c5c0802112d331c42c6837116ed009615c862b1bd600944b4865b1a0e0f5a4b4d3b72d7e009431595e72672539ca178a5f04ee003c00b89f914ba25a2012c2b90c56383413b800f002e4e14730899f2dee0092730c62b04ee007400b800f267238341118f6705d6441c2d5938504ba35341214e0d8446384c32d8a050c56088c15c827726723d9c00b801d1c1a3862709c62b133e539c2ee81a69c1b441c2dd825305d52e8e486883d15332a647b68f8f030e3ff24b4c7390ee20f244b4938504b925cea1789730d460aa47b34347aa26176c3158223068e130ca1787610ed6155c2dd86a305723d9a1a3ce0d0bb6539ca178973068e088c3158dc52a260ae412e8ba304ee0c9400e82ea9c1b544c2ed94e7285e37e41548901001e2e8c90086a3068e0972702c5dd08d637c2700c91d1b3312ac4ee41d18f7a07426c1c65b0f8624d2620d5c3188135767ea904e9a771e9c3cf86532c61141628385050bfa107a69bc7d9100d210e4218d3b095634da68ace9b08763a4a65bc0cd1f8119ce33984950bea180412e4c97888e11147784c79a0a60a048624c19931611ec64c4bad8bb6197257ac33711da50ea3f6ce9f088e405a150c523054101be037947b0fda187c1468f9f0a7a352254ac2f501f528eea6f807708fd217642e84a3095a) (q (ReplayFast.packedGroup 6 0x138435182250a9a1f1436d86a3064253d43bc866b01e6486416f80eb003200742f084e10d9e0894241850515c21bf42d4884108cd1416530845b0a091f1635185e1044a3f5a335c6a30bc213843bc876d044a120c33587eb0cc21f12335c6a30bc208947eb86a306420bac1c286db06a6102c7a3454d8fd619847f844e186421db43b184850d46543c17583db1ea60b0473384e10bc234fcb2d44e189c21a8c19084852a1e0bac1ed8f53070a0b043b687631cce1de411286d91c9621b469f86db0c6e491c37d845f88be54721edc4e10eda08942a686db07b619ac725454d890a1d8c270950f18d21a8c19082eb070a08942ea854d06a628fc236805a87ff1db43b1822507fe0d4c3168e4a89c31a8c19084852a1e0bb2242c3f7079a0f2c44a922d090a138423688ba89c30fdc1e58485252e1a8c1e682ed0022538400e82e9112a1de44d08ec703b6138436d8353056e0b043bac25d0cc2016a270c6a3044a121caa285e111cd121635183f7079a0f2c17482ed026a006400e876d090a29743ba86db06b613841568f51147603223bac3f707961a8c1e682ed003a0ba409a848514ba1a7411286d9147d1a761538272890b0fdc35183cd07960bb400894e105d204d400e87790eda1d8c3678225090a17842708353147e09cc15d857904b9138635182250db60d6c3f58c3c87ef1b641fb87d10ad63fbc27093bd286913862b583f70fa23fbc44a8b590d4608949b78f1b17590fde2b583f7270606f21fbc2c107ee11b424c856515d50fde9de869d08fa0b0469285650d460fdc56c8fef054e4a8c55f809b044a138234ec47d0582026c69285650d46089417883f715b23fbc15392a315d613869cb93cd1b0a48f457384e087ef1a8c44a929705d2262c95f41bb8eea1ddc0dd91eb0ec201fc0b78d0705821d843b5807f06fe1ddc005886c83771d843b5807f06fe05bc3bb800b014221b4160407f80fe1dd43bb8c9923d6196434e87ad00161d842b2895909362baa03fc7750eee32640de898d0d3a1eb40058761041206ec32989592ed201fc1fb4c99814211cc32c869d0f5a1ddc00587610aca256424a8aea931b1ddc3ba931323f2135423981bc92830afc05487ea90835da4674408f852e023c42041b783c632643bc81b6904f2504258837106da2d1a0e4c1c9104d1e6e0e4879a8db71db43b1837e8d931b2436d88e68cf3194c3b8819b034a1d9c33c8a37131933c63458cf09ac71ce4a844d618f9e3f221fcc3f9095a12bc6294d5b8cb22baa34dc69b24c9355e8af867f22b923a6ae683d68f8b11ac348405594f21f1428e8aa91aae205c4748055089257226abcaa910f21fca557caaf022a2ca2695ca5d07a926662ea85730b75231e55a8065165d07362fa88830399189e46385d52e42189c2dd49598bb61dac32985f90b7522d64ac879f116916d6a8385b5002a266245ac79d1169349e19593728c4f189c1f048a38fae1c3a2a1c8a30a8534461868db6882717fc2094d0fadd24982674d3cd05811ebe17a87af1fe9322625996a698f7077ca50464f8eee002c3274c658b964c041164c3d855a0b025fac6bf153228325f9d1672002441477991631bc245621a0ce6d1d0e39a47418e71068239ca5f3cf7b1e7a3e446f08f9494df2bdc5378acc97b73e347a08fc11f8a3d8c1a08f8297b33ce4143828d1fa12ec680a8f41051a3f72504d4bb04b920a60ed86758cea0b02181ca0906061fb418080fa86070c0c41446758cea3fb25d7cf730581001e0038d82975b001c6ef464f800e193a5d0c0071fe52dfe0038b7e877f001c1df4b7b800e2f6a1c0c00707012d460038fa28217001c0854b3b800e349a292c0070a491d2e003874a841b001c1064b37800e2eba573c00717e919e600386789407001c50141a1800e0682517c007145d29ce0038ddc94d3001c712465f800e197a532c00717b1274e00389d294c7001c6d74a5d800e356a493c007124d18b6003862c9487001c6ce49e5800e279251ac007174124d6003893493cf001c4f34a19800e33a23b9c0070ee528060038a6493e3001c53149ed800e28d2295c0070a5527560038a5c9373001c4f8498d800e28623fdc0070ff525d6003897492ab001c4dc405d800e017247fc00713a923ee00389548c4b001c3124349800e0d220b2c00702c9077e00381de8bf3001c2fc416f800e05ba31dc0070c7516e600385b88afb001c2be407b800e01ea2bcc0070af115de00385768aeb001c2ba4573800e15ca2b8c0070ae1155e00385568a9b001c2a64535800e14d21f5c00707d51f2600387c887c3001c1f043af800e0eba1bfc00706fd07be00381ee8e5b059c39648b5a76212f4b6e44b5800e0afc0549261096a392a445c98d095a54f2429c007033234440d181de9057001c12a857101a602ca409c2f5061a3fda400c30f0fd91ed659d87b480ab07f402a47b5941a34ac61e40c1818204323d8c1f32b9d1eae5d88f2a8f4b0dc4b3f47938d921b6c2dd47218e42185c43547278dde4ec234cc01105be35a2330c00709ae4e3415f80a90c1e1a2c2eb84830d32096c15d86890d1e09ec2b98ce70cc216ea34cc4d7271a137430c869902ba1b9234cc72709ae1a2c24193730d160aec13d86988e4f135c34584830c1e175c36592a304b61a6622384108b5f10842d780268b1f1c0c632452986ee) (ReplayFast.packedGroup 6 0x1eb413241ed822a0afc5e48b1506ca2f820eac0a30136075202cc0591e2d075634c8026833b0674220843f1e6506768d6844b1e2104b63d386ef167504ae223842d1cf102ae7428e6b051639d2046cbe70681018e12d8a910156023403186150c1e1a2c30c82bf0152134c023895f170204ac236812d14964aac03b8ae7117104ae04684d300c61864055861512be2e04917860f0d160aec344868f0dca067470140ab811a018c3458619057e19ec05582bb04b62a4426c84dd1c064e3413d8ce71c7e2e4c067c4ad1a5d015602a8aa4815702ac04682bf042a1a2c33d8a9109b213748ac8eed209645548ad802f03aa1d748979517091502ae15f8063011a085412c86150c1e1a2c30c80a900b61a2434784d909ba11b4055893b2b322e4c566811d2556302451f8a6a81570afc30c868b0c2a018c04682590c1e02a44af82bb15221a3c26984d909ba11b4491893b1ca2136426982bf03f602140f6841b1212222c3f78ae904e246cc43e8809015610c479340ab8a7202ac21880ce8233126c0f38508811b046404680630c2a183c3458619057e257c5c0825b0576096454886890d1e1b943309387033a04ac72686be833b0afc3798e4d16c504ae15f80a90906132c2b48567025624bc525412d857e02a4afe8d3108ba04aa08cc25b023104aeafe850703ce5daa08cc08d00c6183c3458619057e0aec12c8a910d121a3c021846d08ee257c5c086e515564e1c726812b13be2ae403b864d023206744c58d3508be2ba43f7833b077213448958cab226104ae372847700860afc1ee94230c9a53f4519838512520c0c7f785ec811b018c3458619057e096412d8a910d12023474b8ffb025611b44af8e4d270e2e8c218900c82573d045d8838e811b1a3c3448a9104b6096403186150c1e1a2c30c82bf0cf6023423b84cb09ae04ac30e812d04e60f6c67387bf0ace15a449743db87fe0e3e0668b9284e7412c8ac8a27134d04ae05485bb0a6a14bc6ff833716723bb47c68a27019a2a8a046c68f0d12096c12c80630c2a183c34582bf015219ec09587751276138c2ba85bb0c3a04b4046827322a902360a38921011a41fc8558fc323b2014406685cf0b79023615f867b011a3d5483d9081019a1d3c547408d91a63f140468fbe825b39fc75788d31e5504ae9c686891522096c12c80630d16186415f846d02563abc7958eed1d76172ca518e4d105a0cf49c388391746015c78a412b952211b49c6868904b2018c30c82bf025645542188e4d23724e1c5d1412b952218542368043271a1a3c344825b0576183c3458619057e02a433d812b028e199c8ac914d0c3e09cc4d384d10ae60a2c245892322a226b403b942301ba148cac783bf180e0e145748e351c2d04ae548861508da4e34347868904b60964031860f0d16186415f80a90cf604ac2688575127616ec30e8273124204b47264273a2b6412c0469158825b0afc9c381ed025a56645a284a7167d04b619b8a5b10b648f2095ca9108da4e3434480630c320afc09591511c9a10c49178ba3236d04ae27186b10c1e1854548846d057e02a449180430d1e1a2412c82bb00c61864302812b229a148c5c68b6b2dfe2a1a095c60f057e02a427189990c2a248c9c680630d161864095894b0dba1e0c1ed863716720d5403b8798825702a44f893d301363934477812b04e628fa046c5cb11f21d3c72f406395220afc054812d0b22389cb208063011a5dac22e846d08d2116c0ae84dd19e2096ca5583d714b2221c1c7408d82ba0afc054812d2c82136426e8cf104b6164403182bf07ae221c42e4063857e02a40968a910d160afc054806312961f440ae84d909ba1df2031ca910816018c307868b057e023420f801708c20294701815c88c3183c031808d0836185415f80a917f6118454896410b2211b4a6f868b057e096c1eb8b9f1211023654896410c2a16443078619011a1edc0f6846908b213b40ae84dd0969023615f80a917f602341ce845b10be4c6cbb5406389c2076403144e182ba2a44269804709b2164430c815f0e9a13ca031c15d1522045c30c859109a6317c3db84dd09b2096415f80a903b6018c42f817f09da12d612d83d712f1119e15f80a91445117e058970f10ad0d260f081d903ce5dac1a443ff9f8a3d547dc89f711c63d021d0c6372bf10d4e419859b246d0d4601796aa8387070c1d08af90a762bfa16fcadd1a720eb2159c30d100101be107875e801b1de43bb876319021a8c190800d05d600643bc876d0eee1d8c6418467057e280481182b91a65003636c806f0db60d4c1908777001a119c15f8a01204500363b6806f044a1d8c50a83210db60d4c25a87790eee5a2c1c282df147e003415f8a0104ba4f2422f400d80de1b6c3bb877906425a2c1c2876d0ec60d4c25a84e10a9a097490093c9001a478c59d866a80df1b6403786a3044a1fac7eb406f896a0c843bc877700de178c93a920127924dcc00883c12a3901be3b684b50ef24b6408a8b81057e2804351832129ea1ddc11286d911ce09741a882b307fe23ec6738b1b00dd12d6190922f0d461db43b1939f0bf21bec36d82250eee04f4a7a87790db212f443684d1096a239c4dc8017058223ec54e466b88022c6c5e5454d952215e2037d04b22aa45647c6806f2299141658b8b0d06da2c22233c32108ce12141e744678bc2)))) (q (q (ReplayFast.packedGroup 6 0x51aa2c8c2811cad15e612b8d9a8aeb0c7cabf408d811a3e322a6ca630ed615cc4ac4539861e2a521e1c3c3187514be4b6833b1c3622ca284c6a10ab61a2c2b085d30cba539c2c5850383b613ce16082590b650ffe1dd8a0c87e3018c30d43e980c60b0202bc46d00ae018c25a83e91126053a1f4c05708da018c25a804301520e8644984e080af0e8402b825b0bae11e40218063278e15e430d879f0bea01cc47783e9022a17341f883ff09db2474250864887ff115c218879087e3175c23b805700c6186c03983e9177e31021f4caeb2612596a1d0c5d708f2096c02b879d09da0fc43d384770086018c9e3861b0bea0e8408a809925b223bc6b88c41121a122a1d0c5d704b6015c27684770742018c039861a874302a43d380432cb654141e3833709c623bca1d4073813201dc039867480af5dec276839b04b611e423b804300c6235408a809901422ddc620876f107a41742c6890d07d221e440b805704460ffc394845701ee111c3d8405789da0e6c2eb84f32ef6235402180990ede24340318115014241742c683e910fa208441e861104b6015c23c846d08ee02146b083d51086294c1d080f709a60654441874f1746291a1d0c33711a20e8427144f38f421eb42eb80630e3a5852276c4ed0c22018c12d833b09a617cc2fa825b08ee0cecaba811d0a0613cc5df858b255620a2279c47918822bac5c085cd181113b6031847708f21e142eb80430c365dec5758843013232143b7890c89c3125441f8ba3026e25f225ac5d72cd64c5430d44a7805a0cfc0a380d90205117ea87864d0e19015e02b85d700c6117c30d85f5088e10c48df445f80c6129c12d8337067611dc23c85d707fe117c23680432ef6358425a8c9f01320f543b788ed05ba37c44868c79188112d603184a704b60cdc2eb846d08ee010c45e84859756138a22fc47909da015a081c10308be202a079c45f0fe1015e12d8479094e3cdc23684771e6203cc2eb804304b23b0475b82f10b961fb401c8231105a482c41c8f210c3e379c33d8ef5066e121462096412ef62bdc19e8e3300ae3c72242cf2109122eac2278f2481e7129c23c8f3704b63adc140828b1da63c1c03b825b0bae11b423b804309c60cdc1118385175603cc57a869d0909129e23c846d08ee010c08784b51e6e129c12d8eb705020a2c7698f07044601dca8b8259063e37e40138bbf029e3bd458f890c894f134c23684b51e4a11e479b8f2108ee3cc4253825b1d6d129e29182f10b96129c000974328ee223a253c5cb05e251541188755105a129c78344b588da134c23c8477096a13cc01784e1088e0bc48e791d9238e172ca2a82310eaa20b48c684a79122129a25ac4b509e7096c2239080896b12d4270c44723a912d625a84e109db111c8ec44e18516111c8c644b585e20c7c07d84b5088e471a25ac4e123a2459c12c8523096a42ba270c02f2d4a20b444894e3088e473a25ac33f1add129ea71831f01f5121601384619c6623ca22fc83910aa1fd49d6443f8f2e388a211c14916310ffe10f8225001602a46ba8b75066e327c5fc43f79d1e111c7fd43cb8ed60dfa06ec3852a6201dc53885b10d3a0bb4a7a8a73002204d447d80dc877b4d1c1eb40378e2a18b44cc4031806e00c401e8e6a873f0e7c1598e46873f3a94aa38e8880c300fc1d7806086bf1b8c10189ba84a748d421185fd07790886253864884070ee41cf837119fd05ce1af8b1c813b0274b5f407f80fe1b3c2b281730cb2194c32d820301520b044e781430c220fac33b8aea840705cc32d865300fe1b3c10189cf267e1d2a101c1730cb201fc2b28221044a002c50e83cd036f08fc25585c882e715b403f86cf0f9e17ec0b980a1267e06dc7da8482836f01fc2b686cf1ac105ce0548d6080ff0ffc2b6807f0146026c05080a90f3205cc0db879f0f5a4dbc958800d06aa09643488f52836f028c04d80a102e615b44a28d6904b23d4c2428d0e82e702a432c8a371ea6251203fc3ff02e601fc51b86530cb6089405496bf13f101fe2b683ff00fe0f2c0b987ad256200340db824b06aa079c57684dd1f164afa0dbc1730ada4ac410182c10412341c9c181b68407018c32c8c6883cb4dcc7cd417387fe15b4b0d83db07fe10fc0b995990aca15b403f83cb168a0b047a98357001a07944f28677104e080a0f2d52f1ee64a5c241417383ca0ffc03f81732c3628120b9c173003a003ca9f961b079610fc2b683592ae6003417686ab1c920b0410480b70c4a286a0f2c3ff2a7e586c03f856d04a60fdc15c845f267e11841ac8c9b0ada255c33c81e488c30ffc1fb82092a7e586c0f0885088bf5afc1ad43f787fe094c2b682c11ea655cc35e894484a754fc03f856d00c6094c1ad894515da011412e425380c6586c2b6825704a60fdc0f081d910a10fde32c87d12c360d6400695c7127501fe2b6800b00fe47c40de953f06b604342b6817327ea0fdc7a9443f8ada0f34b88807f2a7e218404d969682ab1a1c0aa407fa6de01fc1a743f781521f4432c87832dd64dbc39a83f71c96094c1ab441b84a22c7a04eca19026a02721ffcb39079a15ac9de86dd2d2e0474b1a43db8cb233ac03189108533324414c8b46871f22f457742738b8e1d3c30588c31182233c92486430b36542c35b4271862a173c34a962d0a4623644708891106e362425d42658f42) (q (ReplayFast.packedGroup 6 0x821d5c15d160d05560f28f9b046a018c36e8d0f09960afc0548ff111ae2222064c06303ca055406483aa82ab0afc05487d51a1a19a2064c0c903ca018c0aa478baa7e21821d5c0c90756026c9a981e500c6010415f821501523e6c236847908ee24dc634898b11de5dac3c58b811a6213441108c850fdd1e2e05488ef04420082064c3ab01364d4c0f2806300820afc10a80a92e2a06a41e3831d079a3e6c23c82bb126e31a46a088ef01920d165c08e4d00410326ac780a90ef61e2c69581df068a03221d5c041057e26fc326806307561e5c53f8f9b08f25ba23cbc3ab2e2a19643cb8f9a8757079403183ab02ab19640aa8ff08757010415f80a5137e193403182151f36095c23c847718d25ba49cd83970f6a0afc9c694b102ba33dc5c0938707563934898411b873634e408d4797a6e6015c23b8d0e8f2314e44e1400585f200123a5c0850e95119e33684668b6b1a2c2da44078b96101a1edc00f07b50d460068c16807b00f41a8478383fa1e92106c1e304191dfe0118c7c86c300fc1b0477586520cac3f6476f815204544b34619808636f2078c1d901e1142e37f850a878b00441e245c592722fe2003c653000d149629281ee8b3f196c5bd410b821655b22c2c2f119a108360eb820c84432b3411089dc893f0b541aa445387ae0f541c4833686230be41888fd285ef1fb407d82f7060510160e184af0b89074e0548aeb08b25dcc202859f081211fc0e987a9250a14b4059845283a711648fb96fb03c6074a202c459098a10144738ed11bfa102c39d96f708f905962c285370b021cdc36e8e490c32045415187570b1a2ddc62084ab093e29042ac8165107a31c41db89070fe634a443e84bd104214c4a068163261e021423695d7031d186639b80a915d64e5c2028dfd25ce239a275d01d20a112ee988805a810f213c29c80871eb912e62ad8482891305241fb445188222d8c0a3860e87c301dcb2d40ab81562e7414682891e090f6e00e80770e190e8615f80a907b50dfe56784ab15a10de6ad48d9f168e0db45cb42bd97fa0dc458a412b83ee0804549408b962e0dac5f1408785f23d22014cab5165e316c15e8c5c80071f5c30b83e106f100068f0803109ba0dfc018848923c2000c37f84d309b200a401780351d0e39fc73e8e810d2a160c38f85d7025617d40008e7b092211acadd874f0d6a236446f88db1122229c92484b90a8a0a742758515030a39bc11187fb0c320454b2083d712ee39d2000c0030002148c25d920308a100a63b78eaf005211147594029806247841bf876f1d5e134c7358029022a5afc56483d9161e022c623402980620dfc3b78bff0bea175c0148eb701520e840548e6b0062478426c8eb11d5e160c2698ead0d2a1bfc5a48eb509221d3c35a87fb11be2bfc45380870a890e8623583a08edf00ac2238f5486ff00c48f084d92e2500c60188d971d5200ac7a741438f9e050c1bf41698faa05a232fc5e10d4625021a2c1e312fa130471a430580423bcc113828b08ae3b8c3ba877f1d1e0c143b780392d4a20d445380770b9611dcb2d8eef030a160c2a292290e9e035c06c8ef5068a3b52182cef3044e115c1458ee30eea1dfc74780392d4a20b442a815d00ee37e4111802101a2034c15c94fd13ce508c65784390b520ddc1c28ee51daa010c23b83050ef626545df8ef51702197c12e477f844e115c779828b1dc61dd4a8b81ad01a2034c15c838109ce32bc196805d2932097402b8ee48eeb0bc406e8ed506020fdca8b811517411dbea4c8ee48edb0dfc945865f0e391b364ee8649094a2472096c7cf262204b4366971c8ec71b443bf89908c471f0471786228ebf48c49b94753841626123a6c243259d1d2e07b853703121eca394c4951cc2039c5fb46fd8d2a315a379c1db2e6d1b667d98df0872b002c95580770332068c4ab8027072a0a9c1d74249867609222ecc8b3168e32442ec8ca08493271c38f9010800b215441c833f2a3e001412446c38786146421446bd87c656b418682f7206d1ade6eb86b71bb6421a35bc28b18c11aae08b9372808b01140ae469d822a0fe234cc5f507e11a461b889bc87971d841e5468f97ee3da205ac115015202d4bb542ed803a1fe417646898ba60fc2245c48b1a3212b44e0448b895e12ac5678adf06ca2a22185c4ab047d0c2618583090fd900860108eec889f546c575402180425b0c8ab825b209600bc72a846d08f211dc8a6915922aa187c2e5848b045a269c632882d0e9e482c8ad84d122a21284227448b8042395423c91592d86455c031804308da096c825848b0516088c03b8df9225e013c34485cd0ab2250c02b8bf88d13193425ad30915d5013e27084b480435b0c8ab825921325b0c8ab80630d1e1a248258f8d004210f489e804f08d645642e586c3086242f48a3827b0bea0ae41f883f908d25c4a027cf8d0d12412c21e913d019a0144347914d115e013c3ff83f7106a51c42e784dd22b51a3e344904b1f1a5b0c8ab8021144e09fc665868b217a297c4ea4689ad86096c8ab4679a03e3a92335c03d19f500ee01d80392b0d198610793f68a8f151c45a46258b5216841f84557a4de155a30dc55707e118665c3850d1729185649f81bc8c1f2f6479c8fdf04fe3faa2fdcb9700ca2c020f5c1eb28f517b63ee87531e99172604b879914b916f601c828b0626) (ReplayFast.packedGroup 6 0x4ac436e89291abe17f420f855905a21f641fb41af822a1e7c96b80fd00422e046af85fd0f5a001a0b2c5f30d1103f608a82bf0f3e03f496b8b8103ea06bc14d839b0792098c48e80af05720c0c1888d5919fa347c95693c102ca354a188c115057e0c441b88b9116c24ab49e0816517150c463d3879f130228dcb184303822a0afc59a8c6b06e231da131c1f504c60a6e2b3834e84c706bc3cf87a72c6206bc08a879f25ae03f45c082bf13aa366437c91bb2622108450f825c835f1e7c0d7423d857e045409e41f58f3e1b740d7c11525ae0afc09ec37909562d12094c115167103f608a86fb01fa040e36e8b3881fb342c37b86fb022a1eb43cf81af000d03ee08a82bf147900b62f28049240200b47a1832f01f500b67c882f101ee03f47c2802d1f8103f619280fb9f9a03f47e0402d9e8603640a582571d063d9401680fa81fb3e4438380fd1e86052c17882571d063d940818f9d0bda3f1c2658fbb062e11d47e540fd86463e147c8870705e2095c7418f65029a0cfc1ba84d310ca3eec42a829a815f04f4057823d0ab20fe2057c13d18a630e43e680af189203f459585110252283440c8c1503ea14fc29d8c5b02ca313a0facc39015e312407e8b2b0a224ab41818426827b02bc62480fd165630e4483977b18b103f62b7869c815f02bc59581f5027a134c26c92870f3e4a9c07e413d815e2cac09e866118a507d60578b2b022a2ac409e8c53261228340fa93e90a8e316c62781670a7a30e43f287c10c460fcc35880f71a0504f62c080fd862202be07e80af047a156207ecab101fa12b462940fda61202be50681f3015e316c61c87e501fa30841b2826318a604f41b042638a7e109a09ed31710fa21cc247853d269e4c3404284270c72113425c8c5281fb02bc62d8a0d18724c5c43e8873027a098c62c872701f9098e0578c5b141a30e498b887d101e098c1b88c530a8e48bc1ae8c4e86c3151c62740fda45e322462740af81fa305405786d10f9e1c3a057c0af0ac2314a057cc59141a0d8461080af116e21fc3f98c3888cf12cc91740af8a3a02bc6438c4e86c30da428e802081fb15846298a0d01fa0bc40a08c3906d60ecc21385370a76313c39b8713097a0f3c298940d07c6075c0f1836108b203543694427a9d2160428d83118d3a2caa181cc390766305442287e518720c440f083031656241c1b28c59134a3082188cc392baa30841b2964116550c0e2c0869c85ef0c0c17b830f0621108e5c18b870c7e2c921ffcb9717ba2cb21d5c3ab0e0a3ccc0a3901887571fb40a38f3683a32a2c5478a791502074453d406fa4fa389c0374341a62e227c98642738d9e49843068d0e84832c1c28f83c282d3577c0b441e5a4fa15c20aacb8906ca334a091ccd706ca2e3a015cd470c8a0082002c0c904ae3e6c0f2815500560014091824106520cac18e80630682112c5ed424181921d7c1208e750d52257c3618e7e84831124091418784f63eda091c06301923a0c7b281031f3a1d7c3da892d0246018c0648f9d0f6a08d419793c906f6045c26c8e3707863f1c4af850a82471d7c7ce8e831e86051c1d5410385e20ca418e8f43094e3e1207dc33f020503ce14787f6800b00ac0aa81e5046a08cc7cd825700c631a4b748e59084603cc224824105e2032433d800501f609cc0918f371d3a08e42688033030e3b7c791833f0d35048e064867b0b7e048a139c3e31e0e00cc11c84d11dae3bf419f8bb510b22044a0c8efe82470a3c09183250fda00cc0c3874b20523832091c33506ae2bdc941842702461ed207dc32f27923c1c79b835701f60a3c19f8af7184a30749b183fe800b17a438285c10c1622fc4608005249209cc9e48ed7249e3b7a139c5c10c16230c46782f129e609cc7918f050786132c0de42738b82182c4609249249e09cc4cb424185e20cac18e84490482111479642418bd219ec38285c10c1622fc4618005119e3b7ca798273048103ce12b81e502aa00ac21180631cb231a41788235057e119c79980cd09de4654194831d20324494a4580d9067e03ca277c4ef20324f241ab890b159a4d8c44244ef828e061c406948a88cf095c0f281550056108c0318e5918d208d4064846709de3c0c147858f256628342138a5706b62bda2c7c32f27923cd41ab8cdb1db913be194832b063a3a6c79a8edd00661f9c794446784ae0aec0f2802b00c6396415f80cd08ce5904566446780c639646348233057e4e1c1b9931906ae54fc16a846717260c741478c3f18ce2742211c0631cb231a415f84231d7a42b406684ef26320d5c5c9831d051e428a277d0ad1d7a033472c82bf12162b341478afb2145108e22284491d7500ae0aa81e51f36095c015879684330fec77a402b8466032401594e10dae482426b84ef15325904010895f00e100ae33d8063046608d417882190b1e0fec33d8063046608d417880c90432163c01586fd22ba458c3a785c70f4a0fdc6a5810522060c74b208021037a108a3d2c063023a282438f802112be1b0c89946fd846608d4224858f9de63bbc7788ef51d7217a413987030041086633d84cb09b2008410c8ef11dea3bac75c85e90e061bf210cc3f70066052410c909b213a425c84f85bf0b1d08661fb846904310fee22491648433014410c80330896454c8a783fb01b6240a3cbc06301923e4473986698896))) (q (ReplayFast.packedGroup 6 0x4f6007803709a215ac005813d008622e426e813504c60c2c171862502ed0c2e007965b04b600dc15c8015013a189430c4263801e00dc268856b001604f402188b909ae118c1318bbf1701098e131800f2cb604f2131c00f006e13442b5800b027a010c45c846304c50b8e26b8b59006e15ac28782592ced098e9848b8083f306f45fa417f8dca008209ec1350baa00dc09e86272c3a002c007846304b205fc20584d70c4a2edc4f08d8b088e3a620bfc0150baa00dc09e951924f6189c005800f00c6012c6e783c10fb618941f896150c362eec3a285f505b6383a09ec17f09ba04f20bfc015090e136c09ec063006e096c198874c801f04d40fc801f006e1894007856104c613c426b8bbf02ed003e01b8063027a1f6c0318037027a1d340fc801d003e003c2ea96151c1e09641f88625026a118c3668dff05aa155c27884d709a205fa131c1f9003e00dc13184f0827b118c09a86dd00c600dc09e42cf8e6e124a131c5d50c4a13445bf41f9806e175434c417784b6005404e8259006e118c2ea81771c3237fc0ec83512a32135c496858b1702129a0bbc06305824f3401b84630979027604e826308c600dc6978af71636088c03185d503f209ec1f482cb02ee37c4b5f95f6859702bc2528f8118862c8a0fcc463006e34bc03180af057207e2131c463006e2bdc13195d90f3e54fc26b879484c700dc2318af704b208fe2c4858b0f3e5a2204ec063006e118c2ea809d047e0ae458d8af72ba2023c95f8baf03b61cba11fc0630582096404e803708c62bdc4da823f1f121e7c67a423f84b200dc2ea92ef177e4cd43cf835b06ae135c2af81e106a20c44131409d88c600dc03180af013a0ae469781f989622e4a04ec09d08c600dc03182c116362bdc4da80d304b203446a280370baa026404f891301422edc47782e311f6127c6e1853a82ef018c01b80d10baa5d9a04ec063006e118c2ea809d0c5e096416096bf12322bda04ec0630da600dc23196bf04b2018c2ea89190d9900de03186d7013a00dc26e846309b605dc0058ba11e7505de30880150e2a1c5c390862d08f9027601b8717013a136c2c4409d847e2baa01bc1f904b6027433380150cc226dc2e5861104b21c5438b8463059e032ca56836105023104057923913ee026404f894505960c2c0bb8037029d0d8654d89a8859f1b5c054809d0c221c542ea83e90c4618bc57593eb07ae2b741b041f98c221c5438b822314ca1c8204ec6110e2a118c2ea809d059e0ae42c086b116ee12ac3b78b6f166a02bc06f8b9907de0ee499f887d10ea21dc58a880f10d2237429f81f926ae19042d2850d16c22e2c3898422859f02742c08670847f0b0430887150e2e18bc33b876c81bf245c1f5409d8dae118c38a80df059e4fc425c846317220ae4599866301962abc5b68963073609642ea8605172a0f5c31f888d047e54fc04e8918859f4facb8987790a25037e06f82cf019619f4532850327c919f600586110e2a1c5c39042cf826a184412c871508c6175436b867d1f7a0b3a33ec6d7026a0964231867d059f52b4167467d94ca175448c8a1d03c24d8449e41358042111c30540df8c22096c00a87150e2e118c06f8b2915721afc6fd876c81bf184412c87150baa037c48c8a1d1f7a078409a8a6526c21b5ca6e40df88c619f411f84b90c22002c06f8a6508c6096c00a8b2901422e7a33ec4631722181433882b916da08fc82e8b3316521b4433189db13562e52338c46309711986305848900411916223802088c7057423180150226137408a8e0688c7096408a85d502ba389c26e805b0c8a2bacbb38611002a04540548e0308b6118a322c4db2e71189e19395188c471b0404783ea8c333024a7e87be8c1b3a7c1f14201840207dc54f403b80763f6226ac4d50661182e12d80150c16018c306802104b2188c26b8eef0b0626bc313869d00c6311c1fc8c410dca028458586188c4f018c2ea84830d3a311c1fc8c410dca5afc22d86710e2e21aa311c56f04b60054305860d0042135cb898db32e2615ac3c4460d9d4a0c145f8460b9dca17f621c80208bd3135c23a84690bd23bd47398ef316920fdc01088970bdb096c75245e989963baa0d0ca5d03421e12118d25f046116e648b86da880b224c38e85ef02864ac20f5c06503d5015621484ad110a0152060c0c50182266a0e9c1d3080916d62c6883d0776210a2b6cbd107a915ae2eb869884e71cd43998951131104b62b286cf0f9e09cc575856d1ac60b04b818677279a093c1268259025909ce054856b0cb209ca2c7c67d0e921e6a2a1cbb307a9094e1298d90802b150c03180150b1e5bdc34486c50c4d163e2da800a8a8716d403180150e9a1c5c38a85b9001618442ea886a802b018c32787770016005229dca4b147e2d6a298c46d092914467408eb11e5e38a4766450b8dd61aba277d597015d0b2e4d1899d06ca252206dc0db0a460b2c2a144bd959a24742548648897312e425684af172112e654584ab1511129e3df95311811109e385828d18dd0fce2e591dc857b0af45f04361936226b2197ce4105d10c961568d90862f177cb768a7e86231ed465c8adc860750cc64d4263a2da10f477f41f5802e53ac20e41af8bea1a2207ec56701fa008408a879f25ae06bc9588d5f0bfa392c3d681f5017a38f20fac79f25ae03f401081af022a) (q (ReplayFast.packedGroup 6 0x1774a7396f71afa588c060847908d602a42c5858903ae076c3cf8083107e23bc1c783470042090427780db13ea2f546ae870307d9036e26e84d1099a0fdc54c912d22623e1c06d912a818311e423580a90bba588c23a84b5018220fa027c0a90816013c57540fd8bba11ac6be8475000203f4205848515d503f6054804701ce3b4457540ad858e4b12033ce731d8609fc7524001815a019c26c800109a611ac07e8121158a21743458b4b1d560972090c04712be4c242b7858b0b1256e4168812103b61e7c3bf8eda81fb1774033846b09a602b405484d9008e03dc804810f023a045c34780fd0ac2257c0ad40fd873611ac31c8aeb1ab61a2c0b487ef27721eec0fd888b07aa331497b887915d2205c9a793d303860dc40a840ad80ce136400085dd0c720afc08a847909a611ac350816b20120474480814f16ee20f498796bf03e616342b68a350ca61dc44fc890d004203f438f81350e1e18140568a4e81fb045415f8b81278e03f42bd416b822a0afc4039679029e3aac3d6889306ae24a4094802080cf07340b58567020e077c01b833700021774235865300ce22ccaef89cf029e555a033c067039a05ac37f8001006e0cdc32c81150ace041c475860906f20082033c1cd08d605ac2b381070cb2077c23c8037066e00042ee8067100e080410380ae8403009410040679f22019c4034207839a11ac0b58567020e009432c81df006e0cdc00085dd100e12ac609820180ce35720b5c1cd0cb200dc19b800102d5077e23c81cd006e0cdc000868b03be04540128567020e4c3cb5f8c9b04022dd449483f1004108062f789251b25077e0e680370152077c2f788930285077e34581cd006e0cdc000960302ca15f49c48ac4839b073401b833703be1a2c9a9871f094d077e0e6846b0ca20afc01b833700021774345885d0cda2d2c24c976b0ce60d24b7980c513f22aec12e412b88f206f423586392b7212640ef8ac7157a2a4c54b8ab702563a643318a0a83bf06f431c84af196232445de820127161f041dd8e99194a033407f41cd88d600dc19b80010bba169c6be8475039a37c45df8806839b00dc19b80012b72066e2358499058100de23580370d160afc05484d70bba4e34328896509a20afc054815d04ba108c5bf8b81237504be01b82bf01520cc4343868d025e2da44f6412f8d1a1a1c2b9868b079619542ff825c806f00dc000812f2b2605ae2b08ac4825f134401b84d7025e28e4804815b0bba02a42358d7d08160fbc575415ba612162c0eb856c825f00dc26b86d700025c4c5624037800200dc80495930b4e1564084c479261e15b201bc4d7177e045423c81090eee06ec36789290042362c01b410989ae2efc2ee846b0212002c6be8df1100d042626b84790979000600082f705e2042409786bd0eee544c53195528003137400084d3008e04242ee847908d6410c1788bc104ba1a0c211872915d6009498785591249000608482f102b61374821846b09ba136402386050bba2f0423189d50bde000452f9553112618e452181350dde008cb7d81210b1a0b4c4b580ad149e00820adc00f05ed050635e812f85e60fdc18982fd2069042615f80a902122da409741098d16050429c810905f242242248eb682830bdc15f846b0d1611e43288047015217740a0815b09321acc5e78ada82b7410c178865907ae050482182f70d16066c0d281df0576094c12e4141a0860bdc26982bf0d1605a432c865101521774716935302262dfc171412f8d1a1a1c178865913d904267518447207d019eb3c8499029e28c43d689012bbe0d5c094404d8e46029a000c12f09ba153438f84d307ea04540548047026a042408b8893040e076c60d844f158a074c762883f144611b4988846b009a05ac0e693a106ee096c103814112f23d5c0008e1f02b6033403387f1088e48148e98db521d1056e7588eef061e3cc2097c12f008e0572097c54d1836056c09787ad0f4250740ae412f825e05720adc1150152007400c815a825f011c08a80a915d6057c0978a2287e7173c1f9454d89b2057229fcbc706ca2c4a1a6d405069914ee63d84f08a272fc421e8bd2877f390c220867884db09b41df44f58dca379427a450f92ba1c6a281c1150a063972286c33711da29b44f545058c221c7a281c115199218fc66e44ff8e3e17840248b6489db045457b43f18bae18941f88e19167113861b583f6897b18541eb44a787ae14ba252cbed0de2003c9f742d3822601fa070c0e105a50fc62eb85f707e1073608a80a90ad607342f7889309c2116c2858950892713643c2447daea6197ca4b44638be617c44f296f688475ccc24c8a3086eb1c1c0a68374880b0ca45d043ef9f263b221e0c5890de6162a1b7c0bd0db10d86b8b84ff1aed09de1b28bcc84c71104010413d81521b242a68ce8826b1f3c20241038c562594a73409d8016011c2698d310a0e3594676408ba07e0be484040379a5a14141b7808a801f04f400785d5006e018c12c8463026a0ae499a825b0c4a0fc43278a010bea09dc0bb8103270e59b430c809c82ef05dc010413584c6118c09e80a9001e175401b82590dba102c3128bb7167204d209ec13d00c600dc2ea83f10bea2dd412c83510c4a37fcb0a8463108213b409a430b97021b3401042e39702008209ec13d04c700dc2ea83f10bea13c20bbcab90dc9) (ReplayFast.packedGroup 6 0x2ce2053c0bd016e4dcc90085a1014d030610f804101a203a412d80d100825c540838115043e03041eb82b90b92394c59c89892aa50306060837729290306050825b2e2a02140838115057e0e6c11383d501fe07840c080c101f2048c2a18a7f02121c944c489e1123a1ef431f8295109623f443d875b262e14f45b54123822a096c0689715010a041c1cd82271bf60514091871f13c1051608a810909da15243ab8b228247097c0428115057e0a44425887b262e2dbc31f82b9166233941498b6681f3045415f8b731cc62e6458c8b5d2aba0d9c43b8b9b10922624b1d8290818303fc0c081e105e203440428107022a0afc1cd8227028a398c09182b903e603e412f8ce505220304423884b109a21ec9b2815518d903e60838123022a101412d9715010a001c1cd854314fe03e44c4819302ce2d020c0c21f1409051608a840504b65c540838007028a26dc31f871f2871051608a82bf0e3e247207fc3d505e20454202825b01a60104b8a8085020e001c1cd8227043e23ec0b18181129a0c0c20d81450eea064c07f8a0d03da18fc80c84491d3903fe15f81f3031e207c40e884b10ee4c5c07f8c1d198618fc14a40ff83e6063c40f884b10362274411881d022a0afc1ef8127039203fc48e8d132bbe4c34226848d029e341207fc7bd04ee0a5407f8c3484ef1ef41ef858f0cfe0d0c7fb4193822a0afc1138e6304ae048c0f9818f103e20744258877052a05546908cc70cfe3fdc19f8fe282ab0d949788ce0828b051407c812384ee2f9207cc1150d22398c0a5814701f2064c0aa83650246338c39694ad0a05055615f8d211a46345c34094ad25ca140a0a2c14b028e0afc113814502aa03e4332830b0756064a185c115057e140c185863f295a2472185d4ad2871064e76f8f331e6e11542e0878682ab28345f08bc50c7e3b7c19f82571d7d05160a5814506ca0dc43e08155141a07b431f92ea82ab1f04662887d1042045424781930cca14dc0aa970719a90c0e08a82bf06062dbc5cc8b15091e2e2a181c11502120c0c5b98b190f964e0429b8bbf27a50c0e08a87bd0c7e0a5442588fd10f60c0c5868cef16d50c0e31f87bd022a3314aae905d16224ea429b970708362782084ca0d164e2c842478b2e820f096c09040e9863a5d7c1eb87310b461724ab74007800e03a41eb8107057e177c00396230cba18a40a7884301d20c5c3e0858c820f041c19580e9000e0422083c0e9057e177c00396ed004a11ec9878a7e81d3087c2ac4007a97a159c00383cd0605001e2b38777297a177c08a821f0616001c9b980e8800f159c08387710ece177c08a821f063a240451a9769029e14042fc84730c5225d400389f906460b8a185c567020e1dc43b38115057e163432982f912022cdc49a814306150be608a82bf16ee0be42708806862f0afc2ef96230cba18a40a7811516ee20f40f98c41004a18e41cd8227062e1634987808525d50426a5e8871063a042427443498a7e2f7a0dac1b50647045415f891d04fe1284a698648836b5afc08a82bf0692095c1aa9387093e0c8c18e8b81036a174467b434999be02e405b834584ae0dcc47b42fd86a20ff4b3d42f9857e34da179c00d06a90b6e12d81a685a3406c5064109857e0422163cc0d12c20a04acf427f822a0afc7004253822a0afc05784ab1a5d09067a284828443002cb0f89c91a0d081e1b980a10132027c502894503de0d5424f879f0fc630b2100d059088e3a9a0fdc055009d077e01f839483af41047c2828d2249074e6b9975e83a33d0c1469018839b0154925419b8a6254e20ccc0552ea505be2b384d7125d05ae1cd87b515ba2c1c6ec8cbb287105a6286833a82b7051c06c897e82a3015415f86b92a0904de19094d6826b17841a8412b80aa0012072c03f11f6034c06880750332039452a878b004e1eb437c825111e611843ab849f140503f612c86de81b723dc18e841a80ab1a2c02a80db088e10b42228f1881b7015434591ba810719242518acc80b70c74a6b405580aa4c4402d868d08ea162415f80a90ca2259402a93110d1609749b9964105c6020c7198220810701249b9868700aa196423596f30b5611d406d82bb0d1a020c15f80a924b6106476881ff098a28ba06dc5dd0975015604180db270e1a2c37382bf00b6097423c865926e65904918895f1df201541e140db8cae036a041c2bf01521a1c34682bb026a177423c846b01fa52ec12b8d27009205741bd865108ea020c4af84e302560d1207ec2bb0d1603f412e41358576016c07ed31101fa33e2095c4fd270e1a2ca5882bf00b611d4269868d0b1205747268121992e008207ed7330cda13f44f282bb01b605bc6c88a310712321c93640db8c021a1c34682bb07cd03066848ccf06ca2df2041ccc1145a2852027c0370ac2066c6ad40378bba11acb11865d006e013cbbd8624806f102c23a96f71afa177432e9623018211e423580a901062bac0e98499073a3b44b7d883f026e130401b920111ea043c52a83ef063a0b6c06d915d08923bba06dc3f901b62f5c25c836906fe12b42578cd881b7329c78083e3028e074201bc46b0bba588cb7b8aeb2df6102c6be80a91da204dc23a80c103a60fe4a73847901fa2fac26e8351006d020e2058475018211ac2b7977b01060f5c9b98a391a3604840954083aef615bc2c0840b08ea))))) (q (q (q (ReplayFast.packedGroup 6 0x6010930f0d420afc449800109a60fdc50d80250482064462080a7174d00963508115057e0094235814f18822ddc0a480668003008420596bf0d4204541ec84e3188e3b84000824081a30b744fd40a1857e4f1c08a86a10132027415c81250ab2008437280a104822d8c26c816e8143008415f89d5192d026604e82b9024a1a8408a82bf08f2010c06980d101420b8c9e380990ef6279c08a86a100420f7437240a1824a02740688d0708f2171449c80572a550276092800b05721a8415f809d08f2010c06880a1013211b401080fb157233942c6883d076e111c00440fb8d42045415f8c41188e59e43bd841708120dba04ec04d2d7e049407d86a1022a008409486bf188e37941ec809d099607e2094c0212d7e049400586a1022a0afc01281291882311cb178e048253111c03340fb824a1a8408a80fb004a11e423a930f009a4fd401086e5155624a41d9893281f71a8408a80fb0d7e05fa07dc0d100160ae43508115057e00840bb86e5155603ec67285cd0ab230a48f34125a6420082091c7a308621042085c35d0a0d02ee05d88a28213409c13d4107815216a42d884211a8503e6531897312b103d612d8ef880133be4004825b1d4d00267718ef901f200244318ef680133be411385d701ea0024782805503f63b8c08a804d2d7e096448c8129295a06da004cef9001e3c1c07a8e75051a172c31c8035044e04241f188ab063220d491180091c2503d677c822708f23c140838c2f00ee003c783805702160f8423684771ef23c0407a874f07c6262c18c834b1596128c64e410b857e3be423c8f05020e003c02b8f07044e30bc6fd847708da3de40508f01029e0e043a783e3063232c42508c9c820f3be400781071e0d042677c822701eb03d477141078b9611dc2368f011df61d3c90b88cb119a229c41b88ab07c6134c77f8efd0b06148c2a0410582ea1d4c57540fd89ba45c2004c0ab001239d207acea70b9618e477f84d91e02160c07e84dd09a63c1c77e87070e9e53cc34a88df1452229c07a80ab0a8a015c0c28c5081fb0c3c07cc00f1e0d03d677f815d1c4e045407a8055009e10e477b40f5815612dc60740e98e16109c0b640d58ace0e82065c09b042615da060c27b0c7900160318055000a097205dc00f0d49029e22c85330ead01ae0ba85ac809b5afc987804d00d6097401282bf0ba6003c48c8901014e174c12186251c824a6c32e40a78ba6002c3088955140e16c4720406b809a01ac19d808d801e0972035c04d04ba01ac04680a70d7e02acb5f930f0216045400784d90f7e1e140a689da814f02ac21e80bb014e41aa05dc28b05123eaa053c0ab051e10f47a7408d80d60134b5f930f0216283415f80af0956029ca698429017602e404640bb81ee5652053c2bf015e1284620933518660eec622408d857e02bc25596bf022a032ca698aaf0ba210a461b849f09ea1f2c60f8127024901ae02696bf261e042c08a82bf01960bc404680af141a097415c8605001e0b4419d833301ce029c2558aaf181630dc33192f318ea21d442680b91dc63e1c8228de900d607aa05cc2bf015e12ac08a825307fa397205bc115057e0b2c69740a784ba4c3c005821129a61d940238c7b084902365cf804d04ba0ae4007827b1c060cea03dc1150dc9013612c82b92d7e013403d930f02160afc518973305aa534c2e88ef880f70ae46c8404d809a01ecb5f930f02160afc0058259011a025c620883d0b1a243465a4097974a5da2046c27f0409013603d804d2d7e4c3c08582bf001657dc6d28259188220f44e883b70b1901ee98796bf042202ec12c808d012e149416a807a812f5afc987810b13a24cd4188408d84220964987805d0176337c15f825505620814046832308262e7a046d4ad09d9013602680fd0ba654e2026c5dd0bae1b7a003c0c1009a001c08a82bf043e0234b8a804101a2034c20282b904ae029c93a82ff0b46209405b8097079e24940be8b0b266a0be42c640978342025c3bd40b78572023405382ff24ea4dcc08a840501a25c54060804d0bd6034c2d18825079e249450981790991029e15c8115011a101412d80072e2a030402682bf043e0a8c1e482352846029c99a8f4b08da053c36682e3022a0234202821f000e0134b8a8041079a08d415c83c928463d2c236809908ee1dec47d92b1043e15441e28182814f09cc6b08cf3139d023612b80b70422030408a82bf011a096c9b981b72d890236195825b014e096c195871f000e096c1958329016e08641fb8235063a0bc4108804d0e8e087c0108bf3011a02e407d80330b8e355c33f8189020a440a05cc021022a08445c082a30ee634ec53040b7a61e5afc02680d5017202dc12d80e906520cac18e88f701ea1c7c0da96c501f21e7c3e9811500421dfc5c040f981aa02dc91f804d000e03e43b48737100a120a07cc4cb0ef903a606a825b017248fc060804d022a4dccb62807f02520f3c3e78739137254e2060c2570182001c068821f01a65c5410380c101a2087c02085c9079e077450288fa81835afc060804d04ae0bca060d6bf009a001c12b8d0b06b50136026832b0182041c12d80a78e3e06d2026c0c12d7e041c003811504b61cc49b983d704ae02e405b80bd014e004411b80f9167203a402680ffa516554a074c2fd01d103e6b5f938706b61be40f840e98e3e) (ReplayFast.packedGroup 6 0x273a135c0011fc909960008bd484bf002c5d442538016167a128c00b1a9909060058b50847b002c1d3423780163e4a086c00b021908c60058dfe844b000456242238016288a110c00b12f9087e0058a608433002c52442138002543a108c00112dd08260008b92840f002c4fd420580022a5a0ffc001121507e60008e5a8167000405941f3801624d20f8c0012a0907b6000964a83d7002c37a41dd801625d20e4c00b12a906de0008908836b00044df41a1800227120cac00b12a1064e005873a8323002c388418f8016251a0c1c0012e050606000959882ff0004ac7417980022baa0bbc001248d05be0008aee82db0004955416b80161f220b4c00b0f85059e000864c82c7002c3cc415580161dea052c0010149053e00082c0828b0004109412980022a2a092c001159504560008abc81f7000456040f5800229f2013c00b004d03960008ab481bf000455440d380022aca068c001154d02f600585ba8173000454240b780022a3a054c00115f9029e0008af281430004563409f80022ab204ec001152502660008a8c812f000456a408580022c1203dc00114ed01c60008b0080cf0004581406180022a0a026c00115bd012e0008ae2804b0004550402380022bfa00fc00115c9006e0008ac280270004543400b800202a2003c28104620a72000c2bf00264f1c00980010d4209fc009800b000e000435082b9003e1eb400d8023017a33940a7846d08e603ea00dd30f0046007c3d687a70f3e006c15c800b267e053c13d8c63166e58c2011c01300021a8408a82bf12d1007e502801b0572004c005800700021a8408a82bf2a7e0d6416b831f05aa226c00f820907aa284451a8773090609ec0118a23016e11445bb402380360ae4a9f8a0506b20b5c44d800b05aa007c10483d5146a28443b9848304f6121c67a8259000e1a8415f840d01a631047198436803f33d4a9f801b140a0d6416b889b04b2004c3508115247e38ccb3691ba8037000404c80138d42000401280e5004a002c003839b00021a8408a890d267e41740258223044a1a0c512800f066e03dc009870f098e09942f787b9013e0f54164814f07323314226816303c24c3c43e83d9010a015c41088730966025c0ca85271305004e0258683001e1a84011801b003e004c0128001121a16bc4499768809700943508001121a002c003804b0f5a1bbc37586ed029e3ffc22d895104b9012e15c800b004a1a84000890d00960c7c196933f017a001c1cd804d0c2e1844493809f07aa294c0338071122a27ec0b181e1261e01d4042889b00ae09640308b0b0b621abc26787210f72025c03d80b8812f1a8415f8ca90a06258203dc11500f64e045a9826a80f7045415f8349161e4ab47bf407184f633947014067803a34d4172404ba67e0094005800700960ae402686170c22249c00788e880970ae40258017267e00940058007009a185c308892707aa01842d882dd13d101864738c5500c1012e012800b000e226c98782b9009a003c025816925f9012e0058007004a226c15c804d0c220964987933f017a34d4013804b081a249c1ea80d100c3369403d8df0809b09746c88096804b25742ac802512ba281400580010d4201c44d283d51422143a012c95d140a1664005933f004a269419080d307aa185c7fc40258b32257437883d7079e1f3c2dc82e10aba3fe43378950801730c4026802500021a84030807101321bc4309800b0c2e18441f580df2c31018602680250d420afc15c82a30a1e01842e89651125a0b54af18c4d0df2094412b90090c4a07c2030c067009b009400086a1009a09fc07286d1131d0136000800b0d4209fc07286d10ec61f3c30b8611053623fa012c0010d420afc012800900c2027405080a7013e039407a8503087a12ac057804d017a003c15c805719ca300a07ac04d0012003c02b843d22e5039608a82bf036d028601280f4813b0184012809d0142039477c82b9017a002c00086a101a608d42eb804d19ca03ee163825281cb0274030800b014e185c069ca052bee37dc48740a7804a3be2050c00b057e35f404f8e0522e1027e15f8f6f0d0a053a04ec0251df2000404c86f10016096467a40998d4208f2030c02500021a84030806700e3045415f863080cf3be4005825b001e013419d8a0501c9018600086a11219009635082bf0b6a1ed456e8001022a0184012816b0f5a053c66682b905aa09ec1c94025822a2c1c3508429078614741b48371004a103c15f849d0f6a2b7482e800b0f4e1ea439e87410e86053c522844d0b0e22c44568899113a13ec5c280670b7608d40268e65013e23bc65d40678c0210544968cbc80c31ed456e800b00c21e9c3ce8a5328b9018656e87b500020094033814f017a369c03886170daa08d4026833b04ba034c030407195ba1ed40388001004a019c0a78da70016370415c81ff07260b546c8807b88b625442dd825d083223da038c5b105ba0ae4ab2406780161ea4248866f0cee5624ab282dd1be100963da8add001604540129769056a1eb43d4871902d656246d240258d420afc2da4001824a00040249373000e088401080070d42045412d952b00f62aac03883b71df1000609286a1022a027404c96bf01420084000847509b2135c2b384cb0ad224bc1ec8b63188d000601082b9004a00042238eee804b4c3c26e8a1b1271)) (q (ReplayFast.packedGroup 6 0x1dc400186530016196c10f814f00320cec12d8257066a013c033c6bb02f1013e32d865300aa57e402781c6806f000c329800b0cb6087c02a814f0032159c0f98781039e023c33b82b5058a581c18e829480331dac3b081cf05fd004602a8036801701540a7800b002201544c3841d020d004602a817900164f3424c93110c52130c12e400b80161d9c3b881c300aa000c1e4814f018e19dc24d81f51675002e0e181f700aa0044001813d0b2e159c201834f0ca6126c98881af04ba08cc033800b0b56108400b80192a7e053c38694eb27220ce4b2382e305722732005c1c303ee159c02a8003027a100c033800b1a39019e235883e802307dc32d86530ace025413b84f708065d92005c54f00160154008846313aa094406184c28023002c2e9800f0a9e015453380110c2207240c984f7020618a465982d6802301540d78107029d002e02a800b002201f403340c38c52216c6bf407d80aa261c2ef854310b61972008c055029e004402a806680170154005806784ba09fc98882b502a5002e2a7800b00aa053c008c01108b205e2008c2cf0a9615540f081e302f610742bc8002801701546be96f70006002c4c385df04ca19740f186290479002e02a814f04ba409c14994b51c82298c0c8852d28761352001c0ef00aa01f40b281af0ba6585400880f10006002c0bc8067044a0464aa680c504be022a03ec0ef0ba6002c282807d017a18a402a85ef1126050ca73801105ae053caa982df0932030c0fd94a1084901f602a800b0bde224c0a18d7c800703bc00585d300aa09640a780032c2a1894158807d1699000e2f78893000618ac68085b281e3096c077408b80421e4404540ef83f6069a058c539077e1e4200ad27d02262492005c0f10eee06ec00880550162005407783a52572002ca9c40ef81e200543bb80ee8163137405840f180aa28e4007928b0022176c02a94e72aa61d641d68ef881df004407e917101634dcc097401180aa02c42ef9385002203bc351967b029e023c181862b0ca63dcc37896a081df02c49c28011297e4dcc12b805501e203bc6be938706f903c605894bf26e63d2a077c0551afa0702058c05501e203bc1758d7d016203e407880ef05d616ac3e9824910ae083c15681e4816303c4077967b05d603e412c871f016204440ae823f037e00fc0fe41bf81e203bcb3d82eb00aa03e412c871f016204440ae81130d4e0b9c15a826b04a627946a740b181f203c407782eb0d4e168c2d582e7037e015405885071b220c940f08971054a281c3b887da852b1a2412e424981e203bcb3d81bf0ace1594168423f80aa35f207cc0f101de0bac2d885ab04ba1a2412884c281df03e411f824f01ce03c40ae801d002206fc02a82ad01de16c42d18d7d0a6a072414a87d302232ce417140ef81f208fc12780ef0cb6194c05e40ef81e20ba411f80f90556274c12c80ef01ce0154088820b07ae2b7465f85db0491044607882e9047e03e415589d3055a00749ea80e701d605740df814502224c4428387fd0f3e1e9c9d78a4d14ba07f211fc055029d03e607380f1037e03e423a808d09c503e612e800f1b2903c607c855b01e208fa168c4df0752138a158c05526ba267a07cc2b103fa003c07c42b188e611ec23c8055029e0a4c656808d0fc107f602a81fd0e3e141444985d304b209440e4810305620ff40f382d6856301540fe850504a235f40df957f14ea1392129c62b259201540a79027048655fc412815d028907f60fe862b259201540a790270ba6019a0fec05503fa094c8f7814f052632b412e82e3170227547ad425383fa01540a782530ba609644ea9615056e2fa460c4253837e07f402a825d056a094c56c8d7d2afe15a4271425380aa4e84174863b1afa1dc47cc41fd80aa07f46be85670d5a07ec26f41fd83fa01540a782532dee1a2412e852f052655fa129c65b0ace3d84047834f1ee507f602a94f513aa097413f83cf05260f5c15a83170e721dc4129897a83ef0154063814e838701540bc4153893605e2088c055020f4f340bc40f984ba03c602a8292819727d42408a20812f03c4065409580aa1b043b082b105a1019ebb38178807b1a7c3a080bc804b04441fb402394ba02ca00fc02511e2025c01e80850736007c01180b70f0621e440b812703fa1f1c28f973b0892054a011c01f004a23c404b803d010a0e6c2b780230a3220bc04a831b062214dc3028067039a4e5c9a381c2804b025c01e8085073621fc00f967f110207dc0119309004900f6042836906c602dcb208124807719ac01e803a80030004083400b801603e2082c0010209032e00080ca83f700040fd41df8002077a18bc0010ce9013e000804e806f000401b40838002020a081c00b020504f6000813c862300043f74273801609ca096c00102590c2e00084b88607002c1f242ff80161e4a17ec00109dd050e00581428007002c00142f980020f82014c00100510bce000834685cb000424542e18002117a16bc00109e50b460008ce8859700041f442c9800217ea0e1c0010385075600581d4858f0004a8b405980020162160c001118d0afe000878c8573000453742b5800230f2158c00b12b10a8e00584cc853b00041fc429b8016214a14ac00b1c7105f6005817c852700047a9421580020852148c00116bd0a26000965a84ff00047f042778016) (q (ReplayFast.packedGroup 6 0xd60318055006a458c8e58e4f21e60364234846d23b601f47e5806d02124064066923909ba0fca066c05500c603347994109861a3e9206cc05500c600d48b191ad01b2098480c40d980c600d402a91ad2396393c06c807d2475041602a80678872475a01ac0630cf6019c7278091006a036403e80d3080e188446688d3106e521c7d440d988e20542069ce4f00c648ec86d40358122393c031867b08d211b403e80d30c4243bc7ba80350eba137487a40d38576089c33d88d301a5024672785cb00c619ec06c846908da01f4048862111a650447c8830d1e85024603e806321de3fa47ba81890122033476740d99c9e018c33d80d9050243047f4826121b503662e58105080e233441b948701b104168608fe91a22436a033c5cb044e018c8a78067051a0a047db90e505760354a1182c713e653f41bb8385201e16a456b911f294620b442a82cd067a0cfc854882b035215c2033c063229e172c33d8067201e0c3401c94a328221644416859b0c3a439442a80630576579c13a8529223d019e0318105239201540d880f929da035401f81b500cd0416031810524764692082c063020a403c29b8055008e03e424180d502fe019a082c063229e172c33d830d0072528ca088591106a187487287ff00c620547db81890126040603494aa81ef111c83e40f380c619ec71192530c8e200c30e80f308e2205487240f380c6205487740d99b56402a069c06300aa19ec7e58e831eb2269c310861f030e3dd2064ceb3051a3a0a05acf33088e475a03ec06300aa04ac4f14037828e0402008c011001614240d34033895e034a003c07d0192001c01980371d4a17f477281fb1de63bc433f81151dde0b1c7398bf1006a1d7409e407d806600dc75285fd1dca07ec7798ef10cfe0fdc01c807d11a639cc2368ee9060a16fc6d1407d8bfa3b940fd8037000e00cc779861f02123ba201bc5fd1dca07ec77980331de219fc2df800701920454777804912a63714a7083f726e63b5477a82f10d2e03646f7890511b2236c42a924908aa190c1bb861f022100ce2f685fd1dca07ec08a860b1dea37bc00380c91de6089c0198e73006e013c1c292970c1600cc739807d0bfa3b940fd8b4880fb089c2fe8ee503f6045477a8def1de60e7c01b4033844e17f477281fb022a182c77a8def1de6001c06482c708da0fdc1cf8ee900720c14a2a4007822a3bbc2fe8ee503f63bcc76180331d4a115c2e5807d1ce6001c1fb846d1dd202d43058ef509a637bc1508eea816b17f4772807d1ce6032400383f708da07ec01984571d4a3bcc7618621022a3bc433f941105e22e840579739016a06da003c5fd1dca07ec01984571d4a3bcc7618621019200e4003860b0bc23bc433f8de7060202bc76a865f03320d42003c0331d4a00e407b85fd1dca07ec77985cb1d86045477a839f1bde001a03ec0331d4a17f477281fb1de63b0c310811500fa182c77a8def1a9101f60198ea50bfa3b940fd8ef31d861884778867f11a500ce2fe8ee51d8603242f2803329760fda019c0c9022a3bbc2fe8ee503f63bcc0798def1dea182cb8a8ef11ce616fc33f8189006601f2079c0c90bfa3b9407981051a4e3bd2082c5fd1dca07ec77986210b8e190c33f825b1de103ce06481151dde17f477288cb1192229c46780210b0634f47398b3d2e2a015c18e8ef51de2375476a40c9822a3bbc2fe8ee503f63bcc004875502423bd42e380f3028603241fb8ec303160a1432588cb114e047a079c1211dea17f477281fb1de6046477481151dde002475285bd05160fdc13884d31dd5032608a85fd1dca07ec090878502323bbc77980090eaa050c1fb812f01e601dc0f6898b16b203241a581051086508c3a987df054a4dc41064143823204542fe8ee503f60854241412f8bfa3b942f2812107ee0cd493a80f28243182c0904119801217f4772846d1ce604640978ef0827b137477a412f8bfa3b940fd8ef3051e0454777867f1006232c453818d0eaa047e6f58020823304547778e73031a17f477281fb1de60a3c3aa860b00423bd42c185451152229445388371192237c29081cb0f1e3a92079c0090bfa3b940fd8ef3022a03dc73981bd01e504562fe8ee5022a17a409041158bfa11dc7724111a52e3ba2035c3d700d60f42087c111022a043c2548c908223043c64881150962323c984810f192204542588c8f19164e2c6468bb90ac232544c98c10821f257c10841078d9e1f3c1399616809b27f40264103822614aa076c0ed06c103f602a974681f30154b7440f180aa31a2077c2f10005030e1dd81e8812b0a8c1eb407d850e10fa033c2c71455013e7228678806f172c92a8353260900663cf81cc8017070c02a800b08de0062005c00b00aa00dc2358f6f034d00de01b81fb08fd00de02a8473003312640a7400b80aa00dc00587390ca6196c001873f043e053c00c876715a6096c0b4824f00cd00de01b87710006194c005865b043e01540a780190e7e013c087811f022e04741c1814500fa12fc05e809504b6030c528407d809e000c08e8117028a01540a7810f023e0e0c01b87710f9e194c005865b043e006439f807d0b56025412d894f01870ccc09d87e8812b01540a7824f00ce002a03ec7a10006194c005865b043e01540a78019017a090431993c902f2015412e826b0f42088a027c03700aa) (ReplayFast.packedGroup 6 0x2bc05a806126120312030c56100fa004c044848f0121004e02c977b002602dc2b080588027026406b8061013a0284009807b01864c5a050c0d700b24e2c25080b8813b4c2402c406d842a06b4199401b821e006c050809d1166042c067806500da0304095406d819e147c0508065020201b498480d4818304042b080c1077202ba036c0cf01fa04042b080c10776507c08d887d0a8e049c439806d01a6119cb53410b8ade040207dd28b001e17ba050c01b014103d6904808c8037006c459809daef6040200dc101095e006c07d86ff0ade03d40c085170041006e25781010ac2049437f856f0a8e156c08781812612006c2c4858b013a1e7c0ec810a82b7247c271415381b24f3498880f282a327fc6a896a2804b0fdc3f680250e0e404a0a7cb63061a183a0a1c62f01b101de9e680d880bb036403b809b00e60f541eb820707120b74047805c827b191400340a9895e12ac0544005800a0af209dc00507fd04be00282fc815f0014057412b800a1762014c005005104a600282f2824300141724073800a01ca08fc0050591046e00282988233001415a4115800a0a72089c00505250446002827e821300141354105800a090a080c005044903f60028f0881f300145bb40f7800a2472079c005030503c6002966a81c300140bc40dd800a05ba06cc005029d035e002812881ab00145de40d3800a31fa068c00516f1028600280a0819f00145a340cd800a347a062c005162901c600280708183001465840b5800a2e2a056c0051ab102460028b6e80fb00145cc406d800a3292033c6dd0669018e0b4805d8c6e02f202cc0050615008e09d802280ab0a440d080d10746037a01bc669000d00d6055844b0f7d0016095800480333a1c79b828d1d6d001602a82bb0032018c33d843b0892001401a8e770356309c43788d31e16188413d859c806b0014031803501fa006433d8449088a035402a82bb006e016402e8e7f1d5e3cac4378f1e80bb015433d846904f611645d3851080b3001400c8449088a01543d54037806a018c002866d033203f400c844900aa00dc2088569000e15fc0678208806f001402a82bb0181001603180350cda066407e80190892035407c82bb1cca066c01b846d08ee010c144976b0442078c0ed80c500b207c400283d100ba53f41c285a9046e1304b79400580c603c415d878b1b22001202ec3d10aa60afc0034059801206e40b881df05bd00de00c843b088a11247864035803210bc22484451e2a5ccc00240198032018c09580f71d65006602a801900c602d200cc03500c619ec2e5861f00ce3be40369411050200dc03e81850136028c0d6819f0352001415d805d004e035c00c80912181006602e80a301362284a1185a904aa26540ea801900b102467678fe9028e489a03ec0370cf600d430f806d28220a04031807d21820be4a4c913e80fb0154031867b006a019c77c806d0c3e504401b80d5015a01f41ea83d70576001414080cd216a0b546c88090819b0f5417c838529324452056c22713de0be4a4c8f0e80fb0b0c01b80630cf600d40338ef90c3e01b4a0882bb000a0a042e5815b00fa0b1c71880ad012343ac21a90de80fb3fa417c9499201500de33d80350c3e01b4a08806300ce3be443785cb044e015403e8f91057602447a194a3105a20c442a92490c861d1c01b892f07ae0f54190837703ae0b3419e833f1eca364474184311f6100de2e580630cf600d44378f9101223d0ca518835102201b40c280371d05024633d803500c6019c77c8055089a02440d884828123018c01a861f0cf621bc0338ef900da504403e822700aa3e4415d80cd01a602440eb832d1f9a172c1ea837701b220b44188855249203843218fbb0e9e133c7e340d98cf600d4437806300ce3be4066832d1f9a187c0369411044e3e4410b80c881a728b402a87d12c61033633d80350c3e01b4a08822700c601540338ef900fa21bc7c8809103ae0aec51685cb089a03343a382d30c860f3c46288cd06ee215441b80e11b1a3eec2698dca819b3e4402a83d703624d4c08995eb1d063f1c5a1814d1785024670f8385063e0b4c1e8406d80c619ec01a80671df221bc2e5806d061a0c3c0489253119a20dca4380cd1f9a3d0c26e8fa8819b0c3c17a830d05e2018c02a80d5019a1fb47fb900b0d46178423e86e0819b0bc40d680d507ad024633d8063006a01b418782f5061a0bc40338ef910de01541408091216a01f47f490f5001a3552048c09103a23f34a8a8f8481230b1c06e8ff680db0bc40338ef910de089c7c8806d0502430406e82c71b6101b630f89a7000d019e30f828b134e504401cc307000d00d6031867b006a3be4033828b007201b48a783070b261d443aa91cd09b64722036c06d00ce018c01a8ef90cf6393c04883071f2238a486040919c9e018c01a8ef900ce0a2c33d94110b2618843aa80d308d243ba036c03900c600d477c8067051619ec06a806d1c9e11b403c80d301f205dc310811b282101b603180351df2019c14585cb229e256c418924901e500e603180351df2019c14585cb0cf602448a7900f060e256c01c9411106a20c42c8861d0ffe492487280f300c63be47db810111c9019e03180351df201548e5805500c601b47e5846d00ce46b2036c05500c6393c879827d22c60c1c0368229031a476c23481052359)))) (q (q (ReplayFast.packedGroup 6 0x142f194d90082000c23684990d96023c016c08105c1001600886ff0122028426e80051df21adc024823926e600b40ae806724620a3c0189162800b137400886ff012200d43049373006e057426b92310e12362c0024081a6120382012c13d0022015c4e3809100560a3c065828b02b20854012815d0dfe0c2400d808113b22fbc23684990105020610a815d050a1bfc00187070ea21c148758f2903da051c03f80970dc5015e008809104b6003c02b87bf0d7e1c1c1c340578022096c05682a7001e01ec02586ff020a05b40ef808111e655fc02b8e08815b02446048447181d02ae1548003070a0bb413c40958656023203bc37301b602fc118405fad8a0244200841d0006382c00886ff01c24d0c041403b851606aa018c0030f6a24b465d4011800600ec01880110176185c00787d70ac201dc06c805f012202549f583d5015610742788057024502ae136826f031d025601880110ac2025402f403181b2017c0088003006202ac1de9347079e02dc308861701c2382c33b826f03b902aeb208030814702448d58e1520cd00c60018031007701dc12e40318156028c223800f00ee00c400d80ad009d00c606c801101f6185c308800f00ee017c01880b5293a18d49518197031e5a1a018c00f012201dc0b0803b00620bc400380110146017c00195a1017a0c7c50e81208077001c00880a3001e01dc06c805f012202e41cf801b00ae058401d959f017b02441178833119e52647898f111d2616540a5863f00c102e600181f111260f6a05bc077004d02b602f801129ae04b4a6a40ab81b2000c70580e08153328cac640a381b2017c00180e10932382c079949d01520f1c05140a980ee000c00d825d00ee003c04540a380be036400180e11c1603cc1c5838d093218d4a4e80c725f64f3403b8011028a07bc813808d01da142c0ca40778022096c27f82da80030004070405f80ee017c12d801109fe028604889cd22e20a3c042c19d141d01de02f825b00222d5c38f405f8006097404280110006003c03d804b1126036401f80e705c20e0c38693eb00be01dc0704085812202ac22387be81030a9c02f816c802302a40084071800603d2025c3332086006a008c04b002202b40af404b8142012c008800303c20764098813302ba045c00d83d700e21aac26e825d020a1612038c42514d245c2025c071019a12bc025407180220ec4028d6410035004603880a900220144032804b07720212028cb7107722e6a008c071023e02a405e801101b20a5c0488003214a014477c825b001e417c8cc9135042e20b441c8245067a04a2038c0a900220024003835f00220024003808100e2024400180a307722aac79540a39736028c6914081800604ec04083b90406028e6cf8097925a0542040c0cd0c7e348a02fc1a30dd2017c2734071802200241e180d90006037470580c704164f3424c856301e6020494c817509f2028c3a9815501c6058c09f401181b2004404b401f81220324799401181b2000c008800301b2007c03880b7000e047c12d8297012202e405480bd22c6569c882909d0c0e091c9b98d2710760bc4a099166817b18fc09d8065010902e618e838502ad02de9c38df5083a0b8c2b0805a80e3007c06c800302524e1c20e8df5063a016c03f94d4803f000c12e856b01b2189400b80910252001c4d9811f0c7e01c42578561003d005e0019387083a300400b9445083502b610780708153158403840839c66020a050d30900e1025e9e680dc80e302a405684ad00e102569f583d680fb0c341f1402780060972008ce0b01b9000e05b85610022009c001825704b22bc2013c2a501b1000e12b8027001e044408c807d0006272a044c3310282006a03ec02704ae000c23c84d70112025406c8113054a057455c8c09093201f4b898082812b010c0bf80270bc2135c23c800301b2046412782a50932025c04a86c700c5025e64980e081131374013c2570006096401380d902260a94044847915721c7c06c84770932020cb9c80e08113095c01380d9054a0244044402784b2095c0848111012e06b40d98a5d013203ac27480430136009a04bc0d90006028401f81f1036a024404b8499081203842b0805c812f0284048803f036a09640f880d9054a093c12b81130212046400185e700ba018c0b480b9124a159c2b080912562045c04b40b98d5a159c26f40a184ae026406c82a5049e046412c8003016e15841eb83d508a60b74050847b08ee02e2050c257016e15841eb800301b20a941278113023209642748479014102e631b85e7017902de06c8003016b126407040a181321b7c0ad84e32bf20e2431b4099866e0bdc00d400384ae024404c846d00060964613870108da0284140859c814311b40d54003813211b412c80031a2a02642368259014209840d540a1813211b412c96c4813b06a46d640998e0210442238ce68007096438080030132117404e800b15e1027601f80a501b204240a1802703460272001c09908ba1c04001803f014a03640848143004e082c04ecfdb075d000e04c845d013a000c0848218813b1c045b1809d262202ec08993430251027603b809982121c04048809900f200fc08680a481330964b9984368123002c2b080108113302421c8c0280fb1834607814901f101ee4b6833b0035018602c801300c24e2c25180d080c3) (q (ReplayFast.packedGroup 6 0x454257844d08b2158407280df0682027a014c43d088e3e9a010c449008a0054a95822704ba000c0068447237604f45188423049611b401a81fe802700a40ae8021044e003404c82270026023400184af015d00d62238cb68043013c0a38020805310f42248029044e003404c808d04b2402a014c045088e404a011d52b0049005600d800d044e008c00a9043001e00a200ac01b004600e400a800d044e036401a800f011a01c48138113006e24c40244039801a089c17b800f00cd008e00a801b0c0a00f40118039001100f6113860504ba000c00a800d01b2044c813803712625b1201bc26901fd00d60068227016100a677c830705f6440a00ac01b001a011400a806709ba003429c8db8802b089c00d800d002a410c26e8088802b006c0068227002a001c72282f5061a13747464015844e011412e800300360034017955b106a1ffc014804701b204240888113204e00545d08f6b124a06140d2810302d613740348093010d00a6006801b08961ebc01b4023801a45c4221844b05f6444a006c029004600d426e801b001a011403b400d805200d4006804500f9003601180350052137400d804500ee00a4011803509ba1a8c006803d09a204d43fe801d008a006c021822703f6053c0ae806b188d010e010830d202500f6014803509ba089c0fd801d0046006c0a78135008a003412e84d102ba478499980430496129401e843300aa33e474a4055809e016201ec8350ffe20b490282270036053c8f08021007a0c341bb8fe71e8235ec1e94043844e00a426e91e10046006c0a79333105a4814a1a8377007a10cc22580071d2a0c346c88e691d160a5c949403d80420c347f38f411b6a405201ac029044e00d403d80470046006c022825d01b2409c125824d08ca16140be8d80806b00a4011801b03f600f402380450e3e1364113825d000603640898109052e409c2ba93a11262255c3498377000e0084034802f006a20b44199205119e099c86290bf2186430438186b4807b0114113839f05660fdc18c83fa8047008c06c800526120452011c05d0052010c05280d900e606d40b3821300aa0114113825d0496008c193871f2c8211e402b40238676008c2f0803d072d017602a8029044e017408e892b037901760148045044e0154a95964104ba000c506805d064e135c0128a9880bb00a40fd802900aa089c03d80452a56590412e805789b201940018025000e32141604055844e00a4022825d00060c8418f839b05861c7c0ae8055000e0fdc0108149165a000c057823b02262c8458e834d299501560ae80450e3e089c12e802580060092014c029034e003c02b805e805300b402b81a7001e089caba807f034e003c02b805515ee008400389d71d4210ac2208115035e45042b0802880ab069c12c80d9001e015c449805505ba01740ca4055834e003c02b810700fe089c19781c5010201542568c2a810302bc4eb81f90962397203fc1a700ae003c1139575034e3cfc16a80d900021894278822718024b7c20e405f803601fc113805f01020c1c18a8ea081031104004407f923630148ba407780ee0fdc1898ef880fb089c046800d06420f5c08881130139015e02b81a680ef0c1c03e4067844e204c6d8405d84de2d5201fc03f03e206d403c805c80cb158400584dd09250186a95801a80bf221c00d405b878211a424b849503b64fe202bc02d025e0104a4e8142809f05342444045808a0b2c01693cd025d0136016812e808b15ac37f80112ef60452000c6ff0022003c30b825b04b23cfc1fe8a1d094a079c09c804500360b640008194808b0164022851b00420dac25680de808b01141b58b53009a3abc1878f2c808b0084003851500ca029a020c02d01b21264097403587e608b2018c115005b001406c40298ea200a2011c02300f500960898af680475be4044401fac8a2c8200bc1eb0c05001600180110dfe001400b801f008208540ae8023004200942f293732ebe01dc094402585b6005a011c15d0a3e009200fc13d002e096c002801f063a4dcc02f81d300b65354022807e803f005c12d800500221bfc0488003003e0ca411a809502ba01dc01580cb006a0ae200fc25b00221bfc001801b26e60db4a9c89cd1bea2d3c14f93470505005e0118017003e02443d584491785007e00b8023088a111c00f401d801a04da00bc02300220244007801701d22d8c3838ce6802f003c00886ff0c4a04140118005012200740168031009e015c00b8707003211047d691b1051a41b200bc031003a047408b8023000a004437f81050c4a00b402780570146018400b82b91eaa08747c14061812202a202bc0910a25013e00886ff0c4a000c2eb8117046200ee094813c8063001400886ff020a189400e802d001e006c0278447011500b618f80aa803b001400886ff0c4a003c0828023013202ac1c2949d04f2007400886ff020a003c04c82ef0122120c2b3856914b5008e00280110dfe009c312800f00460b1ca9883850131008e01380110dfe000c3178023008603c40164023804e18bc0018023056e078c0ed853a8047009c3178005055e13c4a5080230839009603084af0025001602b8025000a000c77c80310076010c23684d70932038498485890f420b8201dc09100760212018c0570062069a024cc73000d00d607b807f0c7e0542018c057004a) (ReplayFast.packedGroup 4 0x36201cc373003500de06c95d1003500d617895c080670014acf402f800a5632015c2d5003500a611a801a804700148234021800a413a00cc00520990056119801a802700148224011800a3a92006c00520a1002e002905280130804002c0910022002c0028015001a089c009825d2a7228c4152801900460224004802100ea026c1c886dd0f69008e113801304ba00140038015065a05740114019844e170c00a82f1004e08ac416920504ba003451882a5055a0a5c988860100160014003804b0132179c036871f004200fc01280790ac2018c0998c4b0435004e005800d044e003c0258099058e050c026401180160034113804508da09742118227008a004a005c029001600a40228dcf0052089c0078005000e04543d580190e0e0042014c22704ba001400380152a565904012401384ba000c08a805b025d00160028039001714240054005802600a412c800f000a003400a82f1005e089c0b0822f1066219ca4c9141222e429c8d591b1067e0dd2014c0050109004e00984dd008a1c7c002802b044e09740018033015d008614d8176800b00840098037007217d400a800d044e0964007804b01b2001403680b3058e382c20f400581b20014017801505e25a9441a87ff005200d494740398042069a01bc02109e100d60578041025e))) (q (ReplayFast.packedGroup 3 0x140574011805a1c7c005800f02260232007c01f006a05ca005c0190076002c12b8049001e38cc6fa802b02a5003e00a8257007200f40148037009e096c479801b0086005c026400b8062158400c802d004600441608021001e1894261800a80430044224802080470064012812904ba0114312802f009237d4600804b00564b7a00cc01904b60182005c55b0015006603080450065003602384ad007d001e00382630045002e006800b0e9e006202ac5b701b1006e1a2801a800b0014275404f811e0362026cd3f01b1012e20e80d8809332b406c404785e20812021c0bf01b101061788b1a807f0bc41da403d8706) (q (ReplayFast.packedGroup 2 0x308a002c0510003001412d8045001600b40008041000d0006002825b008a001c016800b0002003a002c00b000a1e3c006802d00825b12006c00b000a1e3c12b871f00a64824b62802d0e5609a438f800f094a28741fe8055003a295c0069170800b0044013800b01de02bc02080048023004400580ef005a) (ReplayFast.packedGroup 1 0x1401893090ac2285c716800104b60022000c00500624c242b08a171c5a00043c791708003001400080312612158450b8e2d00de097400980032a36)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36497 : (runProg 6 (evenMask 217) (s36497,get4 s36497 0) p36497).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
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
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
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
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h68 h84 h86 h88 h92 h96 h102 h104 h106 h108
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36497 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3380,(R Z7116 u92 92),(R u1 Z4 1)⟩,⟨(R u15 Z766 15),Z4464,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5192,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6402 u92 92),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3620,(R Z7286 u108 108),(R u65 Z239 65)⟩,⟨Z1083,Z4739,Z1083,Z1083⟩,⟨(R (R u102 Z1973 102) u104 104),Z5519,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u40 Z2873 40),(R Z6727 u68 68),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R Z482 u42 42),Z3879,(R (R Z7573 u92 92) u108 108),(R Z482 u42 42)⟩,⟨Z1296,Z4901,Z1296,Z1296⟩,⟨Z2235,(R Z5727 u96 96),Z2235,Z2235⟩,⟨Z3075,(R Z6835 u68 68),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z660 79),Z4168,Z7706,(R u79 Z660 79)⟩,⟨Z1470,Z5043,Z1470,Z1470⟩,⟨Z2454,(R Z6016 u68 68),Z2454,Z2454⟩,⟨Z3226,Z6962,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3456,(R Z7190 u92 92),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4534 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1815 u100 100),(R Z5349 u86 86),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2707 49),(R Z6486 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3739,Z7349,(R u102 Z288 102)⟩,⟨(R Z1154 u24 24),Z4767,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 (R u36 Z2036 36) 40),Z5574,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨(R u113 Z2946 113),(R Z6749 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z506,Z3990,Z7622,Z506⟩,⟨Z1321,(R (R Z4941 u86 86) u96 96),Z1321,Z1321⟩,⟨Z2295,(R Z5751 u96 96),Z2295,Z2295⟩,⟨(R (R Z3122 u92 92) u108 108),(R Z6862 u68 68),(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨Z706,(R Z4267 u86 86),Z7739,Z706⟩,⟨Z1503,(R Z5076 u86 86),Z1503,Z1503⟩,⟨(R u113 Z2526 113),Z6102,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3250 127),Z6991,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3517,Z7224,(R u65 Z67 65)⟩,⟨Z936,Z4638,Z936,Z936⟩,⟨(R u36 Z1833 36),(R Z5394 u86 86),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2771,Z6566,Z2771,Z2771⟩⟩,⟨⟨(R u79 Z341 79),Z3795,(R Z7431 u92 92),(R u79 Z341 79)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z4820,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u106 Z2113 106),(R Z5604 u96 96),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2992,(R Z6778 u68 68),Z2992,Z2992⟩⟩,⟨⟨Z565,Z4044,(R Z7650 u92 92),Z565⟩,⟨Z1344,Z4973,Z1344,Z1344⟩,⟨(R (R Z2369 u38 38) u42 42),Z5855,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3165 127),(R Z6896 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4326 u96 96),Z7794,(R u15 Z726 15)⟩,⟨Z1519,Z5114,Z1519,Z1519⟩,⟨(R u49 Z2543 49),Z6190,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3268 63),(R Z7028 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,Z7247,(R u65 Z130 65)⟩,⟨Z1025,Z4706,Z1025,Z1025⟩,⟨(R u102 Z1906 102),Z5431,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2814 63),(R Z6682 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3849,Z7459,(R u1 Z426 1)⟩,⟨Z1274,(R Z4856 u96 96),Z1274,Z1274⟩,⟨(R (R u106 Z2184 106) u108 108),Z5651,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z3013,(R Z6817 u68 68),Z3013,Z3013⟩⟩,⟨⟨(R (R (R Z617 u68 68) u92 92) u108 108),Z4104,(R Z7684 u92 92),(R (R (R Z617 u68 68) u92 92) u108 108)⟩,⟨Z1397,Z4999,Z1397,Z1397⟩,⟨(R u102 Z2388 102),(R Z5954 u68 68),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3208,Z6921,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z747 79),Z4404,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5145 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2575 113),Z6262,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3322,Z7052,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3397,Z7128,(R u1 Z12 1)⟩,⟨(R u79 Z786 79),Z4482,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z5316 u86 86) u96 96),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u36 Z2664 36),Z6442,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z261,Z3641,Z7291,Z261⟩,⟨Z1093,Z4747,Z1093,Z1093⟩,⟨Z1977,Z5531,Z1977,Z1977⟩,⟨(R u88 Z2892 88),(R Z6731 u68 68),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u106 Z489 106),Z3885,Z7584,(R u106 Z489 106)⟩,⟨Z1300,Z4907,Z1300,Z1300⟩,⟨(R Z2240 u108 108),(R Z5731 u96 96),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3091,(R Z6839 u68 68),Z3091,Z3091⟩⟩,⟨⟨Z689,Z4176,(R Z7724 u108 108),Z689⟩,⟨Z1480,Z5047,Z1480,Z1480⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6026 u68 68),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3232 63),(R Z6972 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨Z35,Z3465,Z7196,Z35⟩,⟨(R Z885 u20 20),(R Z4541 u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 Z1821 36),(R Z5355 u86 86),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2732 113),(R Z6514 u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3749,Z7374,(R u15 Z308 15)⟩,⟨(R u88 Z1159 88),(R (R Z4788 u86 86) u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 Z2040 40),Z5581,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2955 113),(R Z6754 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z519 15),Z4002,(R Z7634 u92 92),(R u15 Z519 15)⟩,⟨Z1331,(R Z4948 u86 86),Z1331,Z1331⟩,⟨Z2318,Z5825,Z2318,Z2318⟩,⟨(R u63 Z3128 63),(R (R Z6875 u68 68) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z711,(R Z4282 u86 86),(R Z7760 u108 108),Z711⟩,⟨Z1507,(R Z5084 u86 86),Z1507,Z1507⟩,⟨(R u113 Z2530 113),(R Z6122 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3254 127),Z6998,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3528,(R Z7229 u92 92),(R u65 Z71 65)⟩,⟨(R Z941 u20 20),Z4676,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 (R u36 Z1837 36) 40),(R Z5405 u86 86),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R Z2777 u38 38),Z6591,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z349,Z3814,Z7436,Z349⟩,⟨Z1242,Z4824,Z1242,Z1242⟩,⟨Z2135,Z5628,Z2135,Z2135⟩,⟨Z2998,(R Z6784 u68 68),Z2998,Z2998⟩⟩,⟨⟨Z580,(R Z4058 u86 86),(R Z7657 u92 92),Z580⟩,⟨Z1356,Z4977,Z1356,Z1356⟩,⟨(R u102 Z2376 102),Z5859,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3182,Z6904,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z730 15),Z4350,Z7812,(R u15 Z730 15)⟩,⟨Z1533,Z5124,Z1533,Z1533⟩,⟨(R u49 Z2547 49),Z6210,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3272 63),Z7033,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z194,Z3589,Z7254,Z194⟩,⟨Z1046,Z4714,Z1046,Z1046⟩,⟨(R u102 Z1955 102),Z5442,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2834 127),(R Z6713 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3860,(R Z7479 u108 108),(R u65 Z441 65)⟩,⟨Z1283,Z4878,Z1283,Z1283⟩,⟨(R (R u106 Z2188 106) u108 108),(R Z5660 u96 96),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u63 Z3037 63),(R (R Z6821 u68 68) u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4114,Z7688,(R u15 Z630 15)⟩,⟨Z1404,(R Z5006 u96 96),Z1404,Z1404⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z5966 u68 68),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3213,(R Z6934 u92 92),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z752 79),Z4418,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1627 u24 24),Z5168,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2598 49),Z6282,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3327,Z7079,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3418,(R Z7163 u108 108),(R u65 Z21 65)⟩,⟨(R u79 Z793 79),Z4498,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u36 Z1770 36),(R (R Z5329 u86 86) u96 96),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u84 Z2682 84),(R Z6462 u92 92),(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R Z271 u38 38),Z3697,Z7296,(R Z271 u38 38)⟩,⟨(R Z1097 u24 24),(R Z4752 u86 86),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2015,(R Z5539 u96 96),Z2015,Z2015⟩,⟨(R Z2906 u104 104),(R Z6737 u68 68),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z497,Z3915,Z7591,Z497⟩,⟨Z1304,Z4916,Z1304,Z1304⟩,⟨Z2249,(R Z5743 u96 96),Z2249,Z2249⟩,⟨Z3096,(R Z6846 u68 68),Z3096,Z3096⟩⟩,⟨⟨Z694,Z4186,Z7728,Z694⟩,⟨Z1494,Z5051,Z1494,Z1494⟩,⟨(R (R Z2505 u104 104) u108 108),Z6038,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3238 63),(R Z6979 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3491,Z7200,(R u1 Z39 1)⟩,⟨Z889,(R Z4546 u96 96),Z889,Z889⟩,⟨(R u40 (R u36 Z1825 36) 40),(R Z5362 u86 86),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R u113 Z2743 113),Z6538,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3760,(R Z7411 u92 92),(R u15 Z317 15)⟩,⟨Z1167,(R Z4796 u86 86),Z1167,Z1167⟩,⟨(R u40 Z2050 40),Z5585,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2965,(R Z6760 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z544 79),Z4026,(R Z7639 u92 92),(R u79 Z544 79)⟩,⟨(R Z1335 u92 92),(R Z4955 u96 96),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z2344,Z5831,Z2344,Z2344⟩,⟨(R u63 Z3140 63),(R Z6880 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z716,(R Z4300 u86 86),Z7768,Z716⟩,⟨Z1511,Z5089,Z1511,Z1511⟩,⟨(R u113 Z2534 113),(R Z6150 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3259 127),Z7006,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3540,(R Z7236 u92 92),(R u1 Z91 1)⟩,⟨(R u84 Z951 84),Z4684,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z1893 u38 38),(R Z5411 u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2782 102),(R Z6655 u108 108),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u88 Z382 88),Z3828,Z7442,(R u88 Z382 88)⟩,⟨Z1259,Z4835,Z1259,Z1259⟩,⟨(R u106 Z2170 106),Z5638,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3004,(R Z6791 u68 68),Z3004,Z3004⟩⟩,⟨⟨Z589,Z4070,(R (R Z7673 u92 92) u108 108),Z589⟩,⟨Z1381,Z4983,Z1381,Z1381⟩,⟨(R u106 Z2380 106),Z5865,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3195,Z6908,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z738 15),Z4362,Z7842,(R u15 Z738 15)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5130,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 Z2551 49),Z6226,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3292 127),Z7038,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3602,Z7263,(R u1 Z213 1)⟩,⟨Z1065,Z4726,Z1065,Z1065⟩,⟨(R u102 Z1959 102),Z5486,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2847 127),(R Z6718 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3864,Z7484,(R u65 Z450 65)⟩,⟨Z1288,Z4882,Z1288,Z1288⟩,⟨Z2193,Z5693,Z2193,Z2193⟩,⟨(R u127 Z3051 127),(R (R Z6826 u68 68) u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4130,Z7694,(R u79 Z645 79)⟩,⟨Z1413,(R Z5010 u96 96),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5991 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3218,(R Z6941 u108 108),Z3218,Z3218⟩⟩,⟨⟨Z758,(R Z4428 u96 96),Z758,Z758⟩,⟨(R Z1631 u24 24),Z5183,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2621 113),Z6299,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3351,Z7098,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3437,Z7170,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4510,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1810,(R Z5339 u86 86),Z1810,Z1810⟩,⟨(R u84 Z2691 84),(R (R Z6475 u92 92) u108 108),(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R u102 Z277 102),Z3719,(R (R Z7338 u92 92) u108 108),(R u102 Z277 102)⟩,⟨Z1141,Z4760,Z1141,Z1141⟩,⟨(R Z2027 u104 104),Z5563,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2927 49),(R Z6744 u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z502,Z3971,Z7596,Z502⟩,⟨Z1308,Z4920,Z1308,Z1308⟩,⟨(R u36 Z2259 36),(R Z5747 u96 96),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R Z3118 u108 108),(R Z6853 u68 68),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z702,(R Z4259 u86 86),Z7732,Z702⟩,⟨Z1499,Z5055,Z1499,Z1499⟩,⟨(R u49 Z2515 49),Z6058,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3244 63),(R Z6987 u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3498,Z7217,(R u1 Z43 1)⟩,⟨(R Z915 u86 86),Z4628,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u40 (R u36 Z1829 36) 40),(R (R Z5370 u86 86) u96 96),(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨Z2753,Z6554,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z331 79),Z3765,(R Z7423 u92 92),(R u79 Z331 79)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4811,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2107 u42 42),Z5597,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2988 u42 42),(R (R Z6767 u68 68) u92 92),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u79 Z555 79),Z4034,(R Z7643 u92 92),(R u79 Z555 79)⟩,⟨Z1339,Z4966,Z1339,Z1339⟩,⟨Z2351,Z5835,Z2351,Z2351⟩,⟨(R u127 Z3154 127),Z6884,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z720,(R Z4310 u86 86),(R Z7787 u108 108),Z720⟩,⟨Z1515,(R Z5104 u96 96),Z1515,Z1515⟩,⟨(R u113 Z2538 113),Z6170,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3264,(R Z7022 u108 108),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3560,(R Z7243 u108 108),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4694,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u102 Z1899 102),(R Z5415 u86 86),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2793 102),(R Z6676 u108 108),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u1 Z414 1),Z3842,(R Z7448 u108 108),(R u1 Z414 1)⟩,⟨Z1265,Z4847,Z1265,Z1265⟩,⟨(R u106 Z2180 106),Z5647,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u106 Z3008 106),(R Z6812 u68 68),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R Z4080 u96 96),(R (R Z7680 u92 92) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R Z1390 u92 92),Z4988,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2384,Z5869,Z2384,Z2384⟩,⟨Z3200,Z6914,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z743 79),(R Z4378 u96 96),(R Z7848 u108 108),(R u79 Z743 79)⟩,⟨Z1553,Z5137,Z1553,Z1553⟩,⟨(R u113 Z2571 113),Z6242,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3298 127),Z7043,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3616,Z7282,(R u65 Z227 65)⟩,⟨(R Z1074 u86 86),(R Z4735 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u102 Z1969 102),Z5509,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2855,(R Z6722 u68 68),Z2855,Z2855⟩⟩,⟨⟨Z460,Z3874,(R Z7567 u92 92),Z460⟩,⟨Z1292,Z4897,Z1292,Z1292⟩,⟨Z2212,Z5703,Z2212,Z2212⟩,⟨(R u127 Z3062 127),(R Z6830 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4142,Z7699,(R u79 Z656 79)⟩,⟨Z1452,Z5033,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5998 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3222,Z6945,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z762 15),Z4454,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5188,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),Z6310,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3373,(R Z7107 u92 92),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3392,(R Z7117 u92 92),(R u1 Z5 1)⟩,⟨(R u15 Z767 15),Z4466,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5313 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2645,Z6406,Z2645,Z2645⟩⟩,⟨⟨Z244,Z3632,Z7288,Z244⟩,⟨Z1084,(R Z4740 u96 96),Z1084,Z1084⟩,⟨(R (R u102 Z1974 102) u104 104),Z5520,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R Z2881 u24 24),(R Z6728 u68 68),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z483 u42 42),Z3880,(R Z7575 u92 92),(R Z483 u42 42)⟩,⟨Z1297,Z4902,Z1297,Z1297⟩,⟨(R Z2236 u108 108),(R Z5728 u96 96),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3085,(R Z6836 u68 68),Z3085,Z3085⟩⟩,⟨⟨Z669,Z4170,Z7708,Z669⟩,⟨Z1471,Z5044,Z1471,Z1471⟩,⟨(R u40 Z2465 40),(R Z6018 u68 68),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3227,(R Z6966 u108 108),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3458,Z7191,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4536 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1817,(R Z5350 u86 86),Z1817,Z1817⟩,⟨(R u49 Z2719 49),(R Z6490 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3742,Z7350,(R u102 Z291 102)⟩,⟨Z1155,(R Z4785 u86 86),Z1155,Z1155⟩,⟨(R u40 (R u36 Z2037 36) 40),Z5577,(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨(R u113 Z2947 113),(R Z6751 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z512,Z3994,(R Z7626 u108 108),Z512⟩,⟨Z1322,(R Z4944 u86 86),Z1322,Z1322⟩,⟨Z2300,(R Z5752 u96 96),Z2300,Z2300⟩,⟨(R (R Z3123 u92 92) u108 108),(R Z6872 u68 68),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨Z708,(R (R Z4270 u86 86) u96 96),Z7740,Z708⟩,⟨Z1504,(R (R Z5077 u86 86) u96 96),Z1504,Z1504⟩,⟨(R u113 Z2527 113),Z6106,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3251 127),Z6992,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3521,Z7226,(R u65 Z68 65)⟩,⟨Z937,Z4642,Z937,Z937⟩,⟨(R u36 Z1834 36),(R Z5395 u86 86),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2774 u38 38),(R Z6583 u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u79 Z343 79),Z3797,(R Z7432 u92 92),(R u79 Z343 79)⟩,⟨Z1235,Z4821,Z1235,Z1235⟩,⟨(R u106 Z2115 106),(R Z5605 u96 96),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z2994 106),(R (R Z6781 u68 68) u92 92),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z567,Z4046,(R Z7651 u92 92),Z567⟩,⟨Z1345,Z4974,Z1345,Z1345⟩,⟨(R (R Z2370 u38 38) u42 42),Z5856,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3166 127),Z6898,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4328 u96 96),Z7795,(R u15 Z727 15)⟩,⟨Z1520,Z5115,Z1520,Z1520⟩,⟨(R u49 Z2544 49),Z6191,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3269 63),(R Z7029 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3578,Z7248,(R Z139 u68 68)⟩,⟨Z1027,Z4708,Z1027,Z1027⟩,⟨Z1911,(R Z5432 u96 96),Z1911,Z1911⟩,⟨(R u63 Z2815 63),(R Z6686 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3854,Z7460,(R u65 Z434 65)⟩,⟨Z1277,(R Z4857 u96 96),Z1277,Z1277⟩,⟨(R (R u106 Z2185 106) u108 108),Z5652,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3018,(R (R Z6818 u68 68) u92 92),Z3018,Z3018⟩⟩,⟨⟨Z618,Z4106,(R Z7685 u92 92),Z618⟩,⟨Z1398,Z5000,Z1398,Z1398⟩,⟨(R u102 Z2389 102),(R Z5958 u68 68),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3210,(R Z6927 u108 108),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z748 79),Z4406,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5146 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2576 113),Z6270,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3324,Z7065,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3412,Z7134,(R u1 Z18 1)⟩,⟨(R u79 Z788 79),Z4490,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5323 u86 86),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R Z2669 u20 20),Z6446,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨Z264,Z3661,Z7292,Z264⟩,⟨Z1094,Z4748,Z1094,Z1094⟩,⟨(R u40 Z1978 40),(R Z5534 u96 96),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u88 Z2898 88),(R Z6733 u68 68),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z491,Z3886,Z7586,Z491⟩,⟨Z1301,Z4908,Z1301,Z1301⟩,⟨Z2241,(R Z5738 u96 96),Z2241,Z2241⟩,⟨Z3093,(R Z6840 u68 68),Z3093,Z3093⟩⟩,⟨⟨Z690,Z4178,(R Z7725 u108 108),Z690⟩,⟨Z1481,Z5048,Z1481,Z1481⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6027 u68 68),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3233 63),(R Z6973 u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3467,(R Z7197 u108 108),(R u1 Z36 1)⟩,⟨(R Z886 u20 20),(R Z4542 u96 96),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u36 Z1822 36),(R Z5359 u86 86),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2733 113),Z6522,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3756,(R Z7390 u108 108),(R u15 Z309 15)⟩,⟨(R u88 Z1161 88),(R Z4791 u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 (R u36 Z2047 36) 40),Z5582,(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨(R u113 Z2956 113),(R Z6755 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4006 u96 96),(R Z7635 u92 92),(R u15 Z531 15)⟩,⟨Z1332,(R Z4949 u86 86),Z1332,Z1332⟩,⟨Z2319,Z5828,Z2319,Z2319⟩,⟨(R u63 Z3136 63),(R (R Z6876 u68 68) u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z712,(R Z4290 u86 86),(R Z7761 u108 108),Z712⟩,⟨Z1508,(R Z5085 u86 86),Z1508,Z1508⟩,⟨(R u113 Z2531 113),Z6126,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3256 127),Z6999,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3531,(R (R Z7233 u92 92) u108 108),(R Z87 u68 68)⟩,⟨(R u84 Z948 84),Z4678,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u36 Z1838 36),(R Z5406 u86 86),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R Z2778 u38 38),(R Z6610 u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z353,Z3816,(R Z7439 u108 108),Z353⟩,⟨Z1247,Z4825,Z1247,Z1247⟩,⟨(R u106 Z2167 106),Z5629,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u106 Z3001 106),(R (R Z6788 u68 68) u108 108),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z581,Z4062,(R Z7658 u92 92),Z581⟩,⟨Z1361,Z4978,Z1361,Z1361⟩,⟨Z2377,Z5862,Z2377,Z2377⟩,⟨Z3188,(R Z6905 u92 92),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z732 15),Z4354,Z7815,(R u15 Z732 15)⟩,⟨Z1536,Z5125,Z1536,Z1536⟩,⟨(R u49 Z2548 49),(R Z6214 u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3273 63),Z7034,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3591,Z7255,(R u1 Z195 1)⟩,⟨Z1048,Z4716,Z1048,Z1048⟩,⟨(R u102 Z1956 102),(R Z5461 u96 96),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2837 127),(R Z6714 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3861,(R Z7480 u108 108),(R u65 Z446 65)⟩,⟨Z1285,Z4879,Z1285,Z1285⟩,⟨Z2189,(R Z5661 u96 96),Z2189,Z2189⟩,⟨(R u127 Z3045 127),(R (R Z6823 u68 68) u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4116,Z7691,(R u15 Z631 15)⟩,⟨Z1406,(R Z5007 u96 96),Z1406,Z1406⟩,⟨(R u106 Z2393 106),(R (R Z5982 u68 68) u92 92),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3214,Z6935,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z753 79),Z4419,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1628 u24 24),Z5169,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2607 49),Z6286,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3328,Z7080,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3420,(R Z7164 u108 108),(R u65 Z22 65)⟩,⟨(R Z810 u96 96),Z4500,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1783,(R Z5336 u86 86),Z1783,Z1783⟩,⟨Z2684,(R Z6470 u92 92),Z2684,Z2684⟩⟩,⟨⟨(R Z272 u38 38),Z3701,Z7305,(R Z272 u38 38)⟩,⟨(R Z1100 u24 24),Z4754,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2016,(R Z5540 u96 96),Z2016,Z2016⟩,⟨Z2912,(R Z6738 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R u106 Z498 106),Z3955,(R Z7592 u108 108),(R u106 Z498 106)⟩,⟨Z1305,Z4917,Z1305,Z1305⟩,⟨(R u36 Z2250 36),(R Z5744 u96 96),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3097,(R Z6847 u68 68),Z3097,Z3097⟩⟩,⟨⟨Z695,Z4188,Z7729,Z695⟩,⟨Z1495,Z5052,Z1495,Z1495⟩,⟨(R u49 Z2510 49),Z6043,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3239 63),(R Z6980 u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3493,Z7201,(R u1 Z40 1)⟩,⟨(R u84 Z904 84),(R Z4548 u96 96),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u36 Z1826 36),(R (R Z5365 u86 86) u96 96),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2744 113),Z6546,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3762,Z7412,(R u15 Z318 15)⟩,⟨Z1168,(R Z4797 u86 86),Z1168,Z1168⟩,⟨Z2083,Z5586,Z2083,Z2083⟩,⟨Z2978,(R Z6761 u68 68),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z545 79),Z4028,(R Z7640 u92 92),(R u79 Z545 79)⟩,⟨(R Z1336 u92 92),Z4962,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2345,Z5832,Z2345,Z2345⟩,⟨(R u127 Z3151 127),(R Z6881 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z717,(R Z4302 u86 86),(R Z7771 u108 108),Z717⟩,⟨Z1512,Z5101,Z1512,Z1512⟩,⟨(R u113 Z2535 113),Z6158,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3260 127),Z7007,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3542,(R Z7237 u92 92),(R u1 Z100 1)⟩,⟨(R u84 Z952 84),Z4686,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1894 u38 38),(R Z5412 u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2787 102),Z6662,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u88 Z393 88),Z3829,Z7443,(R u88 Z393 88)⟩,⟨Z1260,Z4836,Z1260,Z1260⟩,⟨(R u106 Z2171 106),Z5643,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 Z3005 106),(R Z6792 u68 68),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z590,Z4072,(R Z7675 u92 92),Z590⟩,⟨Z1382,Z4985,Z1382,Z1382⟩,⟨(R u106 Z2381 106),Z5866,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3196,Z6911,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z739 15),Z4364,(R Z7844 u108 108),(R u15 Z739 15)⟩,⟨(R Z1549 u96 96),Z5134,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2568 113),Z6230,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3293 127),Z7040,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3613,Z7264,(R u65 Z221 65)⟩,⟨(R Z1070 u86 86),Z4730,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u102 Z1960 102),Z5501,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2849 127),(R (R Z6719 u68 68) u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3866,Z7486,(R u65 Z452 65)⟩,⟨Z1289,Z4890,Z1289,Z1289⟩,⟨Z2198,Z5696,Z2198,Z2198⟩,⟨(R u127 Z3056 127),(R (R Z6827 u68 68) u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4134,Z7695,(R u79 Z646 79)⟩,⟨(R Z1416 u20 20),(R Z5011 u96 96),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5994 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3219,Z6942,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z759 15),Z4438,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1659,Z5184,Z1659,Z1659⟩,⟨(R u113 Z2622 113),(R Z6302 u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3352,Z7101,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3451,Z7173,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4522 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1812 u100 100),(R Z5340 u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2694 u100 100),(R (R Z6476 u92 92) u108 108),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u102 Z282 102),Z3722,(R Z7340 u92 92),(R u102 Z282 102)⟩,⟨Z1142,Z4763,Z1142,Z1142⟩,⟨(R Z2028 u104 104),Z5564,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2932 49),(R Z6745 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u106 Z503 106),Z3974,Z7599,(R u106 Z503 106)⟩,⟨Z1311,(R Z4938 u86 86),Z1311,Z1311⟩,⟨(R u36 Z2260 36),(R Z5748 u96 96),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R Z3119 u92 92),(R Z6854 u68 68),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z703,(R Z4260 u86 86),Z7733,Z703⟩,⟨Z1500,Z5056,Z1500,Z1500⟩,⟨(R u49 Z2518 49),Z6062,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3247 63),Z6988,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3503,Z7218,(R u1 Z44 1)⟩,⟨Z917,Z4630,Z917,Z917⟩,⟨(R u40 (R u36 Z1830 36) 40),(R (R Z5371 u86 86) u96 96),(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨Z2762,Z6558,Z2762,Z2762⟩⟩,⟨⟨(R u79 Z334 79),Z3771,(R Z7425 u92 92),(R u79 Z334 79)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4813,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2108 u42 42),(R Z5600 u96 96),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2989 u42 42),(R (R Z6774 u68 68) u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z556 79),Z4036,(R Z7646 u92 92),(R u79 Z556 79)⟩,⟨(R Z1340 u92 92),Z4967,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2352,Z5836,Z2352,Z2352⟩,⟨(R u127 Z3162 127),Z6886,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z721,Z4314,(R Z7788 u108 108),Z721⟩,⟨Z1516,Z5111,Z1516,Z1516⟩,⟨(R u113 Z2540 113),Z6174,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3265 63),Z7024,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3561,Z7244,(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1009 84) 88),Z4696,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u102 Z1900 102),(R Z5416 u86 86),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2796 102),(R Z6678 u108 108),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u1 Z415 1),Z3845,Z7450,(R u1 Z415 1)⟩,⟨Z1267,Z4848,Z1267,Z1267⟩,⟨(R u106 Z2181 106),Z5648,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3009,(R Z6814 u68 68),Z3009,Z3009⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4092,(R (R Z7681 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R Z1392 u92 92),Z4989,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u106 (R u102 Z2385 102) 106),Z5870,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3201,Z6915,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z744 79),Z4390,Z7849,(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5140 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2572 113),(R Z6246 u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R Z3316 u96 96),Z7044,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3617,(R Z7283 u108 108),(R u65 Z232 65)⟩,⟨Z1075,Z4736,Z1075,Z1075⟩,⟨(R u102 Z1970 102),(R Z5510 u96 96),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2859,(R Z6723 u68 68),Z2859,Z2859⟩⟩,⟨⟨Z462,Z3875,(R Z7568 u92 92),Z462⟩,⟨Z1293,Z4898,Z1293,Z1293⟩,⟨Z2214,Z5704,Z2214,Z2214⟩,⟨(R u127 Z3063 127),(R Z6831 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4146 u96 96),Z7701,(R u79 Z657 79)⟩,⟨Z1464,Z5034,Z1464,Z1464⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6010 u68 68) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3223,(R Z6959 u92 92),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z763 15),Z4456,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5189,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),Z6326,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3375,(R (R Z7113 u92 92) u108 108),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3393,(R Z7123 u108 108),(R u1 Z9 1)⟩,⟨(R u15 Z768 15),(R Z4470 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1712,(R Z5314 u86 86),Z1712,Z1712⟩,⟨Z2647,Z6410,Z2647,Z2647⟩⟩,⟨⟨Z247,Z3637,Z7289,Z247⟩,⟨Z1085,Z4743,Z1085,Z1085⟩,⟨(R u102 Z1975 102),(R Z5521 u96 96),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2886,(R Z6729 u68 68),Z2886,Z2886⟩⟩,⟨⟨(R Z484 u42 42),Z3881,(R Z7576 u92 92),(R Z484 u42 42)⟩,⟨Z1298,Z4903,Z1298,Z1298⟩,⟨(R Z2237 u108 108),(R Z5729 u96 96),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3086,(R Z6837 u68 68),Z3086,Z3086⟩⟩,⟨⟨Z671,Z4172,Z7710,Z671⟩,⟨Z1478,Z5045,Z1478,Z1478⟩,⟨(R u40 Z2469 40),(R Z6019 u68 68),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3228,Z6968,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3460,Z7192,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4538 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 (R u36 Z1819 36) 40),(R Z5351 u86 86),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R u113 Z2727 113),Z6494,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3746,Z7351,(R Z294 u86 86)⟩,⟨(R u88 Z1156 88),(R Z4786 u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u40 Z2038 40),Z5578,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u113 Z2952 113),(R (R Z6752 u68 68) u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z517 15),Z3996,Z7630,(R u15 Z517 15)⟩,⟨Z1323,(R Z4946 u86 86),Z1323,Z1323⟩,⟨Z2312,Z5823,Z2312,Z2312⟩,⟨Z3124,(R Z6873 u68 68),Z3124,Z3124⟩⟩,⟨⟨Z709,(R (R Z4271 u86 86) u96 96),Z7745,Z709⟩,⟨Z1505,(R Z5080 u86 86),Z1505,Z1505⟩,⟨(R u113 Z2528 113),Z6110,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3252 127),Z6995,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3524,(R Z7227 u92 92),(R u65 Z69 65)⟩,⟨(R Z938 u20 20),Z4644,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u40 (R u36 Z1835 36) 40),(R Z5396 u86 86),(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨Z2775,(R Z6584 u108 108),Z2775,Z2775⟩⟩,⟨⟨(R u79 Z344 79),Z3810,(R Z7433 u92 92),(R u79 Z344 79)⟩,⟨Z1236,Z4822,Z1236,Z1236⟩,⟨(R u106 Z2116 106),(R Z5606 u96 96),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2995,(R Z6782 u68 68),Z2995,Z2995⟩⟩,⟨⟨Z577,Z4050,(R Z7652 u92 92),Z577⟩,⟨Z1349,Z4975,Z1349,Z1349⟩,⟨(R (R Z2374 u38 38) u42 42),Z5857,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3175,Z6899,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z728 15),Z4338,Z7807,(R u15 Z728 15)⟩,⟨Z1525,(R Z5116 u96 96),Z1525,Z1525⟩,⟨(R u49 Z2545 49),Z6194,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3270 63),(R Z7030 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3581,Z7251,(R u36 Z159 36)⟩,⟨Z1038,Z4710,Z1038,Z1038⟩,⟨Z1913,Z5438,Z1913,Z1913⟩,⟨(R u63 Z2821 63),(R Z6687 u108 108),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3858,Z7465,(R u65 Z437 65)⟩,⟨Z1280,(R Z4858 u96 96),Z1280,Z1280⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z5655 u96 96),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u63 Z3024 63),(R (R Z6819 u68 68) u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4108,(R Z7686 u92 92),(R u15 Z621 15)⟩,⟨Z1400,Z5001,Z1400,Z1400⟩,⟨Z2390,(R Z5959 u68 68),Z2390,Z2390⟩,⟨Z3211,Z6929,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z749 79),Z4408,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5147 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2577 113),(R Z6274 u108 108),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3325,Z7071,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3413,(R Z7140 u108 108),(R u65 Z19 65)⟩,⟨(R u79 Z789 79),Z4492,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u102 Z1757 102),(R Z5327 u86 86),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2678,(R Z6450 u92 92),Z2678,Z2678⟩⟩,⟨⟨Z268,Z3665,Z7294,Z268⟩,⟨Z1095,Z4749,Z1095,Z1095⟩,⟨(R u40 Z1981 40),(R Z5537 u96 96),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u88 Z2900 88),(R Z6735 u68 68),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u106 Z492 106),Z3895,Z7587,(R u106 Z492 106)⟩,⟨Z1302,(R Z4910 u96 96),Z1302,Z1302⟩,⟨(R u36 Z2247 36),(R Z5739 u96 96),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3094,(R (R Z6843 u68 68) u108 108),Z3094,Z3094⟩⟩,⟨⟨Z691,Z4182,(R Z7726 u108 108),Z691⟩,⟨Z1482,Z5049,Z1482,Z1482⟩,⟨(R Z2503 u108 108),Z6030,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3234 63),(R (R Z6977 u92 92) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3488,Z7198,(R u1 Z37 1)⟩,⟨(R Z887 u20 20),(R Z4543 u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u40 (R u36 Z1823 36) 40),(R Z5360 u86 86),(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R u113 Z2738 113),Z6530,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3758,Z7395,(R u15 Z314 15)⟩,⟨(R u88 Z1162 88),(R Z4794 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 (R u36 Z2048 36) 40),Z5583,(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨(R u113 Z2958 113),(R Z6758 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4008 u96 96),(R Z7637 u92 92),(R u79 Z539 79)⟩,⟨Z1333,(R Z4950 u86 86),Z1333,Z1333⟩,⟨Z2342,Z5829,Z2342,Z2342⟩,⟨(R u63 Z3137 63),(R (R Z6877 u68 68) u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z714,(R Z4294 u86 86),Z7766,Z714⟩,⟨Z1509,(R Z5086 u86 86),Z1509,Z1509⟩,⟨(R u113 Z2532 113),Z6130,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3257 127),Z7000,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z88,Z3536,(R Z7234 u92 92),Z88⟩,⟨(R u84 Z949 84),Z4680,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1871,(R Z5408 u86 86),Z1871,Z1871⟩,⟨(R Z2779 u38 38),(R Z6611 u108 108),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u40 Z366 40),Z3817,Z7440,(R u40 Z366 40)⟩,⟨Z1256,(R Z4827 u96 96),Z1256,Z1256⟩,⟨(R u106 Z2168 106),Z5630,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3002,(R Z6789 u68 68),Z3002,Z3002⟩⟩,⟨⟨Z585,Z4064,(R (R Z7662 u92 92) u108 108),Z585⟩,⟨Z1363,Z4979,Z1363,Z1363⟩,⟨Z2378,Z5863,Z2378,Z2378⟩,⟨Z3191,Z6906,Z3191,Z3191⟩⟩,⟨⟨(R u15 Z734 15),Z4356,Z7816,(R u15 Z734 15)⟩,⟨Z1545,Z5126,Z1545,Z1545⟩,⟨(R u49 Z2549 49),Z6218,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3274 63),Z7035,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3594,Z7256,(R u1 Z200 1)⟩,⟨Z1063,Z4718,Z1063,Z1063⟩,⟨(R u102 Z1957 102),(R Z5463 u96 96),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2840 127),(R Z6715 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3862,(R Z7481 u108 108),(R u65 Z447 65)⟩,⟨Z1286,Z4880,Z1286,Z1286⟩,⟨Z2191,(R Z5662 u96 96),Z2191,Z2191⟩,⟨(R u127 Z3049 127),(R (R (R Z6824 u68 68) u92 92) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4118,(R Z7692 u108 108),(R u15 Z632 15)⟩,⟨Z1407,(R Z5008 u96 96),Z1407,Z1407⟩,⟨(R u102 Z2394 102),(R Z5986 u68 68),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3216,Z6936,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z754 79),Z4422,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1629,Z5178,Z1629,Z1629⟩,⟨(R u49 Z2609 49),Z6290,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3331,(R Z7095 u92 92),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3433,(R Z7165 u108 108),(R u65 Z23 65)⟩,⟨Z811,Z4502,Z811,Z811⟩,⟨Z1808,(R Z5337 u86 86),Z1808,Z1808⟩,⟨(R u84 Z2686 84),(R (R Z6473 u92 92) u108 108),(R u84 Z2686 84),(R u84 Z2686 84)⟩⟩,⟨⟨(R Z273 u38 38),Z3703,(R Z7332 u92 92),(R Z273 u38 38)⟩,⟨(R Z1102 u24 24),Z4756,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R Z2024 u104 104),(R Z5541 u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2920 49),(R Z6739 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u106 Z500 106),Z3958,Z7594,(R u106 Z500 106)⟩,⟨Z1306,Z4918,Z1306,Z1306⟩,⟨(R u36 Z2251 36),(R Z5745 u96 96),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3099,(R (R Z6851 u68 68) u108 108),Z3099,Z3099⟩⟩,⟨⟨Z696,(R Z4254 u86 86),Z7730,Z696⟩,⟨Z1496,Z5053,Z1496,Z1496⟩,⟨(R u49 Z2511 49),Z6050,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3240 63),(R Z6981 u92 92),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,(R Z7215 u92 92),(R u1 Z41 1)⟩,⟨(R u84 Z905 84),(R Z4550 u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u36 Z1827 36),(R (R Z5368 u86 86) u96 96),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2745 113),(R Z6550 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3763,Z7420,(R u15 Z320 15)⟩,⟨Z1171,(R Z4798 u86 86),Z1171,Z1171⟩,⟨Z2096,(R Z5587 u96 96),Z2096,Z2096⟩,⟨(R Z2986 u42 42),(R Z6762 u68 68),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z550 79),Z4030,(R Z7641 u92 92),(R u79 Z550 79)⟩,⟨(R Z1337 u92 92),Z4963,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2347,Z5833,Z2347,Z2347⟩,⟨(R u127 Z3152 127),(R Z6882 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z718,(R Z4306 u86 86),Z7775,Z718⟩,⟨Z1513,Z5102,Z1513,Z1513⟩,⟨(R u113 Z2536 113),Z6162,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3261 127),Z7008,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3553,Z7238,(R u1 Z102 1)⟩,⟨Z969,Z4688,Z969,Z969⟩,⟨(R Z1896 u38 38),(R Z5413 u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2790,Z6670,Z2790,Z2790⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3830,Z7444,(R (R Z401 u68 68) u104 104)⟩,⟨Z1262,Z4837,Z1262,Z1262⟩,⟨(R u106 Z2172 106),Z5645,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3006,(R (R Z6806 u68 68) u92 92),Z3006,Z3006⟩⟩,⟨⟨Z591,Z4074,(R (R Z7678 u92 92) u108 108),Z591⟩,⟨(R Z1388 u92 92),Z4986,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u102 Z2382 102),Z5867,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3197,(R Z6912 u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z741 15),Z4366,(R Z7845 u108 108),(R u15 Z741 15)⟩,⟨(R (R Z1550 u86 86) u96 96),Z5135,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2569 113),Z6234,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3295 127),(R Z7041 u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3614,Z7266,(R u65 Z225 65)⟩,⟨(R Z1071 u86 86),Z4732,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u102 Z1967 102),Z5504,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2850 127),(R Z6720 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z455,Z3868,Z7487,Z455⟩,⟨Z1290,Z4894,Z1290,Z1290⟩,⟨Z2205,Z5698,Z2205,Z2205⟩,⟨(R u127 Z3057 127),(R (R Z6828 u68 68) u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4136,Z7696,(R u79 Z647 79)⟩,⟨(R Z1418 u20 20),Z5031,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5995 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3220,Z6943,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z760 15),Z4448,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5185,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2623 113),(R Z6303 u92 92),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3357,(R Z7102 u108 108),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3452,Z7177,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4524 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1813 u100 100),(R (R Z5341 u86 86) u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2700,(R Z6482 u92 92),Z2700,Z2700⟩⟩,⟨⟨Z284,Z3733,(R Z7341 u92 92),Z284⟩,⟨(R Z1150 u24 24),Z4764,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2029,Z5565,Z2029,Z2029⟩,⟨(R u113 Z2940 113),(R Z6746 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u106 Z504 106),Z3978,Z7604,(R u106 Z504 106)⟩,⟨Z1319,(R Z4939 u86 86),Z1319,Z1319⟩,⟨Z2261,(R Z5749 u96 96),Z2261,Z2261⟩,⟨(R (R Z3120 u92 92) u108 108),(R Z6855 u68 68),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨Z704,(R Z4262 u86 86),(R Z7736 u108 108),Z704⟩,⟨Z1501,(R Z5074 u86 86),Z1501,Z1501⟩,⟨(R u49 Z2524 49),Z6078,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3248 127),Z6989,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3505,Z7221,(R u1 Z45 1)⟩,⟨Z934,Z4634,Z934,Z934⟩,⟨(R u40 (R u36 Z1831 36) 40),(R (R Z5372 u86 86) u96 96),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨Z2766,Z6559,Z2766,Z2766⟩⟩,⟨⟨(R u79 Z335 79),Z3774,(R (R Z7429 u92 92) u108 108),(R u79 Z335 79)⟩,⟨(R u88 Z1218 88),(R Z4815 u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2110 106),(R Z5602 u96 96),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z2990 u42 42),(R Z6776 u68 68),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z557 79),Z4038,(R (R Z7647 u92 92) u108 108),(R u79 Z557 79)⟩,⟨Z1341,(R Z4968 u96 96),Z1341,Z1341⟩,⟨Z2358,Z5853,Z2358,Z2358⟩,⟨(R u127 Z3163 127),(R Z6889 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z722,Z4318,(R Z7789 u108 108),Z722⟩,⟨Z1517,Z5112,Z1517,Z1517⟩,⟨Z2541,Z6182,Z2541,Z2541⟩,⟨(R u63 Z3266 63),Z7026,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3566,Z7245,(R u65 Z128 65)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u92 92),Z4698,(R (R u84 (R Z1020 u68 68) 84) u92 92),(R (R u84 (R Z1020 u68 68) 84) u92 92)⟩,⟨(R u102 Z1901 102),(R Z5417 u86 86),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2801 u86 86),(R Z6679 u108 108),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u1 Z420 1),Z3847,Z7451,(R u1 Z420 1)⟩,⟨Z1268,(R Z4851 u96 96),Z1268,Z1268⟩,⟨(R u106 Z2182 106),Z5649,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u106 Z3010 106),(R Z6815 u68 68),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R (R (R Z615 u68 68) u92 92) u108 108),Z4098,(R Z7682 u92 92),(R (R (R Z615 u68 68) u92 92) u108 108)⟩,⟨Z1393,Z4990,Z1393,Z1393⟩,⟨(R u106 Z2386 106),Z5871,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3202,Z6916,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z745 79),Z4400,Z7852,(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5143 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2573 113),Z6250,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3317,(R Z7048 u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3618,(R Z7284 u108 108),(R u65 Z237 65)⟩,⟨Z1081,Z4737,Z1081,Z1081⟩,⟨(R (R u102 Z1971 102) u104 104),Z5517,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u40 Z2862 40),(R Z6725 u68 68),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨Z471,Z3877,(R Z7569 u92 92),Z471⟩,⟨Z1294,Z4899,Z1294,Z1294⟩,⟨Z2229,Z5705,Z2229,Z2229⟩,⟨Z3068,(R Z6833 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z658 79),(R Z4148 u96 96),Z7702,(R u79 Z658 79)⟩,⟨Z1465,Z5035,Z1465,Z1465⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6011 u68 68) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3224,Z6960,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z764 15),Z4458,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5190,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6330 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3376,(R Z7114 u92 92),Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3395,Z7127,(R u1 Z11 1)⟩,⟨(R u79 Z785 79),(R Z4472 u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5315 u86 86),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u36 Z2659 36),(R Z6430 u108 108),(R u36 Z2659 36),(R u36 Z2659 36)⟩⟩,⟨⟨Z258,Z3639,Z7290,Z258⟩,⟨Z1086,Z4746,Z1086,Z1086⟩,⟨(R (R u102 Z1976 102) u104 104),Z5530,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u88 Z2889 88),(R Z6730 u68 68),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R Z485 u42 42),Z3882,(R Z7577 u92 92),(R Z485 u42 42)⟩,⟨Z1299,(R Z4905 u86 86),Z1299,Z1299⟩,⟨(R Z2238 u108 108),(R Z5730 u96 96),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3087,(R Z6838 u68 68),Z3087,Z3087⟩⟩,⟨⟨Z688,Z4174,(R Z7723 u108 108),Z688⟩,⟨Z1479,Z5046,Z1479,Z1479⟩,⟨Z2477,(R Z6022 u68 68),Z2477,Z2477⟩,⟨Z3229,(R Z6971 u92 92),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3462,Z7193,(R u65 Z34 65)⟩,⟨Z864,(R Z4540 u96 96),Z864,Z864⟩,⟨(R u36 Z1820 36),(R (R Z5352 u86 86) u96 96),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2731 113),Z6510,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z300,Z3747,Z7360,Z300⟩,⟨(R u88 Z1158 88),(R Z4787 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u40 Z2039 40),Z5579,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u113 Z2953 113),(R Z6753 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3998,(R Z7633 u92 92),(R u15 Z518 15)⟩,⟨Z1324,(R Z4947 u86 86),Z1324,Z1324⟩,⟨Z2317,Z5824,Z2317,Z2317⟩,⟨(R u63 Z3127 63),(R (R Z6874 u68 68) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z710,(R (R Z4272 u86 86) u96 96),Z7758,Z710⟩,⟨Z1506,(R Z5083 u86 86),Z1506,Z1506⟩,⟨(R u113 Z2529 113),Z6118,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3253 127),(R Z6996 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3527,(R Z7228 u92 92),(R u65 Z70 65)⟩,⟨(R Z940 u20 20),Z4646,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 (R u36 Z1836 36) 40),(R Z5404 u86 86),(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R Z2776 u38 38),Z6590,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u79 Z346 79),Z3813,Z7434,(R u79 Z346 79)⟩,⟨Z1241,Z4823,Z1241,Z1241⟩,⟨Z2121,(R Z5607 u96 96),Z2121,Z2121⟩,⟨(R u106 Z2997 106),(R Z6783 u68 68),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z579,Z4052,(R (R Z7655 u92 92) u108 108),Z579⟩,⟨Z1355,Z4976,Z1355,Z1355⟩,⟨(R u106 Z2375 106),Z5858,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3177,Z6902,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z729 15),Z4346,(R Z7811 u108 108),(R u15 Z729 15)⟩,⟨Z1532,Z5123,Z1532,Z1532⟩,⟨(R u49 Z2546 49),Z6202,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3271 63),Z7031,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3585,(R Z7252 u108 108),(R Z162 u20 20)⟩,⟨Z1044,Z4712,Z1044,Z1044⟩,⟨Z1923,Z5439,Z1923,Z1923⟩,⟨(R u63 Z2826 63),Z6706,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3859,Z7478,(R u65 Z440 65)⟩,⟨Z1282,Z4877,Z1282,Z1282⟩,⟨(R u106 Z2187 106),(R Z5659 u96 96),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3025 63),(R (R Z6820 u68 68) u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4110,(R Z7687 u92 92),(R u15 Z622 15)⟩,⟨Z1401,(R Z5004 u96 96),Z1401,Z1401⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z5962 u68 68),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3212,Z6933,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z751 79),Z4410,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5167,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2593,Z6278,Z2593,Z2593⟩,⟨Z3326,(R Z7077 u108 108),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,Z7149,(R u65 Z20 65)⟩,⟨(R u79 Z791 79),Z4494,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1765,(R Z5328 u86 86),Z1765,Z1765⟩,⟨(R u84 Z2680 84),(R Z6454 u92 92),(R u84 Z2680 84),(R u84 Z2680 84)⟩⟩,⟨⟨(R Z270 u38 38),Z3670,(R Z7295 u92 92),(R Z270 u38 38)⟩,⟨Z1096,Z4750,Z1096,Z1096⟩,⟨Z1990,(R Z5538 u96 96),Z1990,Z1990⟩,⟨(R u88 Z2903 88),(R (R Z6736 u68 68) u92 92),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u106 Z495 106),Z3903,Z7588,(R u106 Z495 106)⟩,⟨Z1303,Z4915,Z1303,Z1303⟩,⟨Z2248,(R Z5741 u96 96),Z2248,Z2248⟩,⟨Z3095,(R Z6845 u68 68),Z3095,Z3095⟩⟩,⟨⟨Z692,Z4184,Z7727,Z692⟩,⟨Z1490,Z5050,Z1490,Z1490⟩,⟨(R Z2504 u104 104),Z6034,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3235 63),(R Z6978 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3489,Z7199,(R u1 Z38 1)⟩,⟨(R Z888 u20 20),(R Z4544 u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u40 (R u36 Z1824 36) 40),(R Z5361 u86 86),(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R u113 Z2739 113),Z6535,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3759,Z7397,(R u15 Z315 15)⟩,⟨(R u88 Z1165 88),(R Z4795 u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u40 (R u36 Z2049 36) 40),Z5584,(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨Z2961,(R (R Z6759 u68 68) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z543 79),Z4018,(R (R Z7638 u92 92) u108 108),(R u79 Z543 79)⟩,⟨Z1334,(R Z4951 u86 86),Z1334,Z1334⟩,⟨Z2343,Z5830,Z2343,Z2343⟩,⟨(R u63 Z3139 63),(R Z6879 u68 68),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z715,(R Z4298 u86 86),Z7767,Z715⟩,⟨Z1510,(R Z5087 u86 86),Z1510,Z1510⟩,⟨(R u113 Z2533 113),Z6146,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3258 127),(R Z7004 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3538,(R Z7235 u92 92),(R u1 Z89 1)⟩,⟨(R u84 Z950 84),Z4682,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1892 u38 38),(R Z5409 u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2781,(R Z6654 u108 108),Z2781,Z2781⟩⟩,⟨⟨(R Z374 u24 24),Z3823,Z7441,(R Z374 u24 24)⟩,⟨Z1257,Z4834,Z1257,Z1257⟩,⟨(R u106 Z2169 106),Z5631,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u106 Z3003 106),(R Z6790 u68 68),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z588,Z4068,(R Z7664 u92 92),Z588⟩,⟨Z1364,(R Z4980 u96 96),Z1364,Z1364⟩,⟨(R u106 (R u102 Z2379 102) 106),Z5864,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3194,Z6907,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z737 15),Z4358,(R Z7836 u108 108),(R u15 Z737 15)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5127 u96 96),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 Z2550 49),Z6222,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3291 127),Z7036,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3595,(R Z7260 u108 108),(R u1 Z201 1)⟩,⟨Z1064,Z4720,Z1064,Z1064⟩,⟨(R u102 Z1958 102),Z5484,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2846 127),(R Z6716 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3863,Z7483,(R u65 Z449 65)⟩,⟨Z1287,Z4881,Z1287,Z1287⟩,⟨Z2192,Z5685,Z2192,Z2192⟩,⟨(R u127 Z3050 127),(R (R Z6825 u68 68) u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4126 u86 86),Z7693,(R u15 Z634 15)⟩,⟨Z1410,(R Z5009 u96 96),Z1410,Z1410⟩,⟨Z2401,(R Z5990 u68 68),Z2401,Z2401⟩,⟨Z3217,Z6937,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z757 79),(R Z4426 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1630 u24 24),Z5179,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2610 49),Z6298,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3341,Z7097,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3434,(R Z7166 u108 108),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4506,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1809,(R Z5338 u86 86),Z1809,Z1809⟩,⟨(R u84 Z2688 84),(R (R Z6474 u92 92) u108 108),(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨Z275,Z3704,(R Z7337 u92 92),Z275⟩,⟨Z1129,(R Z4757 u96 96),Z1129,Z1129⟩,⟨(R Z2025 u104 104),Z5562,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2921 49),(R (R Z6743 u68 68) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u106 Z501 106),Z3959,Z7595,(R u106 Z501 106)⟩,⟨Z1307,Z4919,Z1307,Z1307⟩,⟨Z2252,(R Z5746 u96 96),Z2252,Z2252⟩,⟨Z3108,(R Z6852 u68 68),Z3108,Z3108⟩⟩,⟨⟨Z697,(R Z4258 u86 86),Z7731,Z697⟩,⟨Z1497,Z5054,Z1497,Z1497⟩,⟨(R u49 Z2512 49),(R Z6054 u92 92),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3242 63),Z6982,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3496,Z7216,(R u1 Z42 1)⟩,⟨(R u84 Z906 84),(R Z4552 u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u36 Z1828 36),(R (R Z5369 u86 86) u96 96),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2750,(R Z6551 u108 108),Z2750,Z2750⟩⟩,⟨⟨(R u79 Z328 79),Z3764,Z7421,(R u79 Z328 79)⟩,⟨Z1181,Z4799,Z1181,Z1181⟩,⟨(R Z2104 u42 42),Z5596,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2987,(R Z6763 u68 68),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z551 79),Z4032,(R Z7642 u92 92),(R u79 Z551 79)⟩,⟨(R Z1338 u92 92),Z4964,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2348,Z5834,Z2348,Z2348⟩,⟨(R u127 Z3153 127),(R Z6883 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z719,(R Z4308 u86 86),(R Z7782 u108 108),Z719⟩,⟨Z1514,Z5103,Z1514,Z1514⟩,⟨(R u113 Z2537 113),Z6166,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3263 127),Z7013,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3557,Z7239,(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z997 84) 88),Z4692,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1897,(R Z5414 u86 86),Z1897,Z1897⟩,⟨(R u102 Z2791 102),(R Z6674 u108 108),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z406,Z3832,Z7447,Z406⟩,⟨Z1264,(R Z4838 u96 96),Z1264,Z1264⟩,⟨(R u106 Z2179 106),Z5646,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u106 Z3007 106),(R Z6807 u68 68),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R Z4078 u96 96),(R (R Z7679 u92 92) u108 108),(R (R Z612 u68 68) u92 92)⟩,⟨(R Z1389 u92 92),Z4987,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u102 Z2383 102),Z5868,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3199,Z6913,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z742 79),Z4374,(R Z7846 u108 108),(R u79 Z742 79)⟩,⟨(R (R Z1552 u86 86) u96 96),Z5136,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2570 113),Z6235,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3296 127),Z7042,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3615,Z7269,(R u65 Z226 65)⟩,⟨(R Z1072 u86 86),Z4733,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u102 Z1968 102),Z5506,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2852 127),(R Z6721 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z459,Z3873,Z7488,Z459⟩,⟨Z1291,Z4896,Z1291,Z1291⟩,⟨Z2211,Z5700,Z2211,Z2211⟩,⟨(R u127 Z3061 127),(R Z6829 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4138,Z7697,(R u79 Z648 79)⟩,⟨Z1447,Z5032,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5996 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3221,Z6944,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z761 15),Z4450,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5187,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2624 113),Z6307,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3372,Z7104,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3455,Z7189,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4532 u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1814 u100 100),(R Z5348 u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2706 49),(R Z6483 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3735,(R Z7342 u92 92),(R u102 Z286 102)⟩,⟨(R Z1153 u24 24),Z4765,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 (R u36 Z2035 36) 40),Z5573,(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨(R u113 Z2943 113),(R Z6747 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u106 Z505 106),(R Z3986 u86 86),Z7609,(R u106 Z505 106)⟩,⟨Z1320,(R Z4940 u86 86),Z1320,Z1320⟩,⟨(R u36 Z2262 36),(R Z5750 u96 96),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R (R Z3121 u92 92) u108 108),(R (R Z6858 u68 68) u108 108),(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨Z705,(R Z4266 u86 86),Z7738,Z705⟩,⟨Z1502,(R Z5075 u86 86),Z1502,Z1502⟩,⟨(R u113 Z2525 113),(R Z6082 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3249 127),Z6990,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3506,(R Z7222 u108 108),(R u65 Z66 65)⟩,⟨Z935,Z4636,Z935,Z935⟩,⟨(R u36 Z1832 36),(R Z5393 u86 86),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2768,Z6562,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z340 79),Z3793,(R Z7430 u92 92),(R u79 Z340 79)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4818,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u106 Z2112 106),(R Z5603 u96 96),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z2991 u42 42),(R Z6777 u68 68),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z562,Z4042,(R Z7649 u92 92),Z562⟩,⟨Z1343,Z4971,Z1343,Z1343⟩,⟨Z2364,Z5854,Z2364,Z2364⟩,⟨(R u127 Z3164 127),Z6892,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z723,Z4322,(R Z7790 u108 108),Z723⟩,⟨Z1518,Z5113,Z1518,Z1518⟩,⟨(R u49 Z2542 49),(R Z6186 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3267 63),(R Z7027 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3572,Z7246,(R u65 Z129 65)⟩,⟨Z1023,Z4704,Z1023,Z1023⟩,⟨(R u102 Z1905 102),Z5430,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2806,(R Z6680 u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z423 1),Z3848,Z7458,(R u1 Z423 1)⟩,⟨Z1273,(R Z4855 u96 96),Z1273,Z1273⟩,⟨(R (R u106 Z2183 106) u108 108),Z5650,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u106 Z3011 106),(R Z6816 u68 68),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u92 92) u108 108),Z4100,(R Z7683 u92 92),(R (R (R Z616 u68 68) u92 92) u108 108)⟩,⟨Z1395,(R Z4991 u96 96),Z1395,Z1395⟩,⟨(R u106 Z2387 106),(R Z5935 u108 108),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3203,Z6917,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z746 79),Z4402,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5144 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2574 113),Z6254,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3318,Z7051,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3619,(R Z7285 u108 108),(R u65 Z238 65)⟩,⟨Z1082,Z4738,Z1082,Z1082⟩,⟨(R (R u102 Z1972 102) u104 104),Z5518,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u40 Z2871 40),(R (R Z6726 u68 68) u108 108),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z480,Z3878,(R Z7572 u92 92),Z480⟩,⟨Z1295,Z4900,Z1295,Z1295⟩,⟨Z2230,Z5707,Z2230,Z2230⟩,⟨Z3071,(R (R Z6834 u68 68) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z659 79),Z4158,Z7703,(R u79 Z659 79)⟩,⟨Z1468,Z5042,Z1468,Z1468⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6012 u68 68) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3225,Z6961,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z765 15),Z4462,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5191,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),Z6338,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3378,(R Z7115 u92 92),Z3378,Z3378⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36497 ok36497)
