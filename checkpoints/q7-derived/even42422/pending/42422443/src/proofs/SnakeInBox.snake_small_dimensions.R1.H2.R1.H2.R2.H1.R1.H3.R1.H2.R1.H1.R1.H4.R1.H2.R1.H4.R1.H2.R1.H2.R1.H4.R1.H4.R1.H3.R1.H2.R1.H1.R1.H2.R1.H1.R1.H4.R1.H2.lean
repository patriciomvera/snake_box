import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s40501 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139104664527037) (lf 15839256684) (lf 90117)) (node (lf 1237135) (lf 864780749122306076) (lf 9002956955159259398182) (lf 1237135)) (node (lf 103916399648939) (lf 9150341751067296202780) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398229021) (lf 9150593962542034059310) (lf 51133398229021) (lf 51133398229021))) (node (node (lf 10268778631) (lf 3178773) (lf 90169349013516) (lf 10268778631)) (node (lf 8486322021408760414342) (lf 837765199141748782) (lf 107757508788272) (lf 8486322021408760414342)) (node (lf 1630403) (lf 819747494782402600) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 9298276011418640646208) (lf 1925283) (lf 1925283))) (node (node (lf 5570224147) (lf 3178813) (lf 6936741465019331723284) (lf 5570224147)) (node (lf 1433647) (lf 1116998271643877440) (lf 129754989428796) (lf 1433647)) (node (lf 44535388921869) (lf 9298113868637915480104) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 1062954524816015372) (lf 1941613) (lf 1941613))) (node (node (lf 828750302635278484) (lf 3178861) (lf 97867541135396) (lf 828750302635278484)) (node (lf 1098981675118133396) (lf 8264898033328603856920) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 51132995625029) (lf 1135020364117164076) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147507) (lf 120959097602096) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 1204363) (lf 2105567) (lf 6936714436824497684488) (lf 1204363)) (node (lf 15100813469) (lf 783718705078321192) (lf 828755795293700138) (lf 15100813469)) (node (lf 35738221912093) (lf 6862972507520915324956) (lf 35738221912093) (lf 35738221912093)) (node (lf 139103053766813) (lf 1116992771199696950) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 2885787659) (lf 3408159) (lf 76971183046668) (lf 2885787659)) (node (lf 11342766245) (lf 1008901984982138926) (lf 134148203872304) (lf 11342766245)) (node (lf 56630151028807) (lf 783718699239850024) (lf 56630151028807) (lf 56630151028807)) (node (lf 16443613413) (lf 1117005965339246668) (lf 16443613413) (lf 16443613413))) (node (node (lf 46731190542357) (lf 3162439) (lf 103364025614356) (lf 46731190542357)) (node (lf 1071961176664227982) (lf 123158389325900) (lf 115461874925636) (lf 1071961176664227982)) (node (lf 59929625468941) (lf 1135002771930857516) (lf 59929625468941) (lf 59929625468941)) (node (lf 1958063) (lf 14966489108) (lf 1958063) (lf 1958063))) (node (node (lf 14698111123) (lf 3539321) (lf 8117450188125295378468) (lf 14698111123)) (node (lf 135801968418983) (lf 6715398552731947221016) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510330671253) (lf 7084369475098456277038) (lf 121510330671253) (lf 121510330671253)) (node (lf 2039929) (lf 909832140437930040) (lf 2039929) (lf 2039929)))) (node (node (node (lf 10000343173) (lf 8658034785) (lf 74772159791112) (lf 10000343173)) (node (lf 1351717) (lf 107214061027372) (lf 111062083518506) (lf 1351717)) (node (lf 1135012671898730652) (lf 8264979100320919928860) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1843423) (lf 9150512904345811009594) (lf 1843423) (lf 1843423))) (node (node (lf 42333143932933) (lf 3195179) (lf 107761535320076) (lf 42333143932933)) (node (lf 90067113590792198824411146) (lf 1116999922186387510) (lf 7453331383668640809016) (lf 90067113590792198824411146)) (node (lf 1646665) (lf 7600896320263237877800) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 8265123246295321624660) (lf 16577781959) (lf 16577781959))) (node (node (lf 7822122132367603810436) (lf 3457359) (lf 1062930883168305172) (lf 7822122132367603810436)) (node (lf 12282388627) (lf 981902379597906006) (lf 13556645962) (lf 12282388627)) (node (lf 1071978770998050958) (lf 963872580610506796) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577896691) (lf 1098983323445657636) (lf 16577896691) (lf 16577896691))) (node (node (lf 85837127663781805736280076) (lf 95668450910254) (lf 6936741474914936373286) (lf 85837127663781805736280076)) (node (lf 66524816023577) (lf 9297978751853001097240) (lf 66524816023577) (lf 66524816023577)) (node (lf 103367511432038389123694614) (lf 7822284274044454305838) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389615723) (lf 1062954528037240892) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 10134560903) (lf 3252619) (lf 8707773004689676255240) (lf 10134560903)) (node (lf 30239724199943) (lf 116559171977260) (lf 882806686598234160) (lf 30239724199943)) (node (lf 96718788228421268288241696) (lf 954848888547278876) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942181) (lf 7822347334334842257472) (lf 942181) (lf 942181))) (node (node (lf 11745222795) (lf 3277107) (lf 120955675049996) (lf 11745222795)) (node (lf 24741897609229) (lf 1116999922454822970) (lf 129754720993336) (lf 24741897609229)) (node (lf 58829979623499) (lf 7822320299542938452008) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742763) (lf 860268902083624972) (lf 7315742763) (lf 7315742763))) (node (node (lf 1253401) (lf 3440987) (lf 6936741473815424745508) (lf 1253401)) (node (lf 16443138213) (lf 6420169582758764707864) (lf 16375513168) (lf 16443138213)) (node (lf 102158438020456222141603906) (lf 963880277192015916) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724918087124272316500) (lf 945860936517435434) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 270359) (lf 963859940656201752) (lf 9002839861568947552294) (lf 270359)) (node (lf 12953526425) (lf 1134990677303197720) (lf 12953526425) (lf 12953526425)) (node (lf 121510733439179) (lf 1116988373153185838) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 1062972121162809418) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 155655) (lf 9445872513900345131196) (lf 16376389748) (lf 155655)) (node (lf 1826959) (lf 927848736091652124) (lf 846770192460939306) (lf 1826959)) (node (lf 7010609527555859234970) (lf 837755296490553372) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555767837) (lf 7822257256844736544822) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 10268778629) (lf 3277079) (lf 765688905688498188) (lf 10268778629)) (node (lf 31338833174565) (lf 900815593925050414) (lf 1098986069003108400) (lf 31338833174565)) (node (lf 46734412161093) (lf 92364077367336) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 1008916274136842312) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10134659219) (lf 3408193) (lf 81369229557780) (lf 10134659219)) (node (lf 61026184060967) (lf 109962102145096) (lf 8117459212916736180292) (lf 61026184060967)) (node (lf 59929625469003) (lf 9298275998224501112872) (lf 59929625469003) (lf 59929625469003)) (node (lf 13429720636300764741676) (lf 1004392886789505044) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1269787) (lf 3285391) (lf 8707691955289546227748) (lf 1269787)) (node (lf 31339772698647) (lf 819738698689380376) (lf 31339772698647) (lf 31339772698647)) (node (lf 46734814781461) (lf 1135023662652096556) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896951) (lf 1004406082942500914) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 1597587) (lf 2056415) (lf 765686706665242632) (lf 1597587)) (node (lf 1581217) (lf 878304193193394216) (lf 7453331375972059414570) (lf 1581217)) (node (lf 11658900736126696767532) (lf 7822203199355556839452) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 139103053717661) (lf 864793388137316410) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 5033385995) (lf 3178789) (lf 101164465455116) (lf 5033385995)) (node (lf 101716168319113) (lf 1116999921649516590) (lf 16375513136) (lf 101716168319113)) (node (lf 56629748359175) (lf 8264925063722461151272) (lf 56629748359175) (lf 56629748359175)) (node (lf 15369543845) (lf 1135023662652096588) (lf 15369543845) (lf 15369543845))) (node (node (lf 86321931657363) (lf 3424585) (lf 107762072190996) (lf 86321931657363)) (node (lf 35737416605737) (lf 138551552344140) (lf 129755526299716) (lf 35737416605737)) (node (lf 1695823) (lf 100060658843692) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 1004393987374891044) (lf 16040714415) (lf 16040714415))) (node (node (lf 1286173) (lf 3391869) (lf 111061680865316) (lf 1286173)) (node (lf 9076653869361651925142) (lf 783709903146827800) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 990909030104334484) (lf 9150404811357684154414) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13872528070710259515448) (lf 1004418177973239864) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 11074117765) (lf 2105597) (lf 6936804508817045258248) (lf 11074117765)) (node (lf 10773348923201055662114) (lf 107214866432044) (lf 990885382684540970) (lf 10773348923201055662114)) (node (lf 516151) (lf 864776895462899740) (lf 516151) (lf 516151)) (node (lf 1843297) (lf 900825483691229248) (lf 1843297) (lf 1843297))) (node (node (lf 81000834017453136196747268) (lf 3391789) (lf 108861046964236) (lf 81000834017453136196747268)) (node (lf 102816082649227) (lf 878307492936286266) (lf 8707709980683172020280) (lf 102816082649227)) (node (lf 44535120437257) (lf 9150422822457658785832) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892553) (lf 8265123247394833252438) (lf 1892553) (lf 1892553))) (node (node (lf 5838921751) (lf 3162451) (lf 120956211920916) (lf 5838921751)) (node (lf 102816619585683) (lf 1008926176385433690) (lf 8117513259410799607882) (lf 102816619585683)) (node (lf 53331750412365) (lf 900825483422728236) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577880275) (lf 1004413778718703654) (lf 16577880275) (lf 16577880275))) (node (node (lf 103914386186381) (lf 89620398571544) (lf 846767993437683750) (lf 103914386186381)) (node (lf 11511308765289750265880) (lf 7600923333064909127704) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 999917328870719638) (lf 9150449847353957941294) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8255266907) (lf 1062957277017636932) (lf 8255266907) (lf 8255266907)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 9002956938666584981512) (lf 13355835527)) (node (lf 88858040197222780681601030) (lf 119857706909740) (lf 12348489776) (lf 88858040197222780681601030)) (node (lf 141300197728441) (lf 1116978477548535836) (lf 141300197728441) (lf 141300197728441)) (node (lf 106994141370981130044981282) (lf 8043735284817523802176) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10805682313) (lf 3424567) (lf 9003074034455920082956) (lf 10805682313)) (node (lf 59926403964941) (lf 900827140743299136) (lf 107764756545596) (lf 59926403964941)) (node (lf 99740291179273090748661770) (lf 954855485617045544) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8255266859) (lf 860285394758287372) (lf 8255266859) (lf 8255266859))) (node (node (lf 84626873552489231146975240) (lf 3318163) (lf 765702101975515172) (lf 84626873552489231146975240)) (node (lf 16443220153) (lf 8043483061248158040088) (lf 120960372670546) (lf 16443220153)) (node (lf 120410953392339) (lf 1135017065582231596) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664576213) (lf 1062972119015325738) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 188431) (lf 1116999920173121560) (lf 103365233573926) (lf 188431)) (node (lf 16711622809) (lf 9298140881439586730008) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029675162) (lf 8265069182209072152622) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366077) (lf 1564752) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 1138821) (lf 1056879) (lf 630578719991365640) (lf 1138821)) (node (lf 4362346525) (lf 1008913529384468508) (lf 93463857463338) (lf 4362346525)) (node (lf 9224227823600260169882) (lf 927827290380140572) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718556749) (lf 7822284278442500816950) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 110511187370117) (lf 3490073) (lf 765688907835981836) (lf 110511187370117)) (node (lf 31338833174537) (lf 927837191689322542) (lf 111056043720752) (lf 31338833174537)) (node (lf 97926681079912863791333380) (lf 981877083783659560) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 9150512912042392404040) (lf 7315693605) (lf 7315693605))) (node (node (lf 12013723795) (lf 3522881) (lf 1098959680723877908) (lf 12013723795)) (node (lf 91277957943850287122169870) (lf 963880284506996808) (lf 8117477227315245695044) (lf 91277957943850287122169870)) (node (lf 59928820162629) (lf 900815587817930796) (lf 59928820162629) (lf 59928820162629)) (node (lf 16980484331) (lf 860285395295158292) (lf 16980484331) (lf 16980484331))) (node (node (lf 6107127827) (lf 3309941) (lf 7453331372673524531236) (lf 6107127827)) (node (lf 93696104730989123407855638) (lf 83567984345112) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327672045589) (lf 1135024762163740716) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130775) (lf 122607492530226) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 4630585349) (lf 2023615) (lf 765686708812726280) (lf 4630585349)) (node (lf 303139) (lf 927848736896958504) (lf 882798990822244394) (lf 303139)) (node (lf 139101174472891) (lf 9297942725255005323292) (lf 139101174472891) (lf 139101174472891)) (node (lf 1135030266232520860) (lf 9298023806540972556346) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 11476770955) (lf 3309861) (lf 7453331359479384997900) (lf 11476770955)) (node (lf 828755251310133384) (lf 878307492667850806) (lf 101167015591986) (lf 828755251310133384)) (node (lf 98531217821732469624815622) (lf 7379517376979811090472) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798631) (lf 1008926169741606988) (lf 7986798631) (lf 7986798631))) (node (node (lf 117108525670547) (lf 3244363) (lf 7748524305053594992660) (lf 117108525670547)) (node (lf 1466419) (lf 1008919579315667022) (lf 9003074065242245660740) (lf 1466419)) (node (lf 61028197556295) (lf 981884780365135916) (lf 61028197556295) (lf 61028197556295)) (node (lf 1990771) (lf 860288694903832612) (lf 1990771) (lf 1990771))) (node (node (lf 33537319477261) (lf 3539325) (lf 1062939679261327396) (lf 33537319477261)) (node (lf 35737953558569) (lf 8264925054926368129048) (lf 35737953558569) (lf 35737953558569)) (node (lf 1098999269653250196) (lf 7600896323561772761134) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16712130805) (lf 990896933730746424) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 13221798021) (lf 17249018081) (lf 8707709954294892953608) (lf 13221798021)) (node (lf 11342749829) (lf 107215269134380) (lf 129753781469226) (lf 11342749829)) (node (lf 1564855) (lf 8043645193033766928412) (lf 1564855) (lf 1564855)) (node (lf 106390194929471084095471648) (lf 9150485886046581620800) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 1171471) (lf 3408175) (lf 8117477196528920117260) (lf 1171471)) (node (lf 1053937981793255562) (lf 927843788759089210) (lf 9002893914660080746552) (lf 1053937981793255562)) (node (lf 13490512069) (lf 7822284270745919422504) (lf 13490512069) (lf 13490512069)) (node (lf 1876137) (lf 860277697908342792) (lf 1876137) (lf 1876137))) (node (node (lf 12282175639) (lf 3342675) (lf 6272640672762163413028) (lf 12282175639)) (node (lf 12685090995) (lf 1117015863829921888) (lf 134153975529546) (lf 12685090995)) (node (lf 1728595) (lf 963875879145439276) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 105014769352746) (lf 16309182643) (lf 16309182643))) (node (node (lf 121506572181645) (lf 878301993096364056) (lf 91264834207782) (lf 121506572181645)) (node (lf 12416639129) (lf 900803493458673688) (lf 12416639129) (lf 12416639129)) (node (lf 1794139) (lf 7822320302841473335342) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 14966898758) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1122313) (lf 3211529) (lf 6272631652368769122316) (lf 1122313)) (node (lf 100617059377319) (lf 123151745310764) (lf 882808885621522480) (lf 100617059377319)) (node (lf 1153027620231151776) (lf 9150539909450900865052) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876163) (lf 8043744292016778559552) (lf 1876163) (lf 1876163))) (node (node (lf 10738581644) (lf 3277113) (lf 90169885884436) (lf 10738581644)) (node (lf 33538393350157) (lf 927848738507571264) (lf 909830484191166524) (lf 33538393350157)) (node (lf 1053962173398212802) (lf 1116985074618302504) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846266603) (lf 882810539720867852) (lf 16846266603) (lf 16846266603))) (node (node (lf 10330428900450345598984) (lf 3473761) (lf 846766893926055972) (lf 10330428900450345598984)) (node (lf 12684927125) (lf 756688303235072024) (lf 9003002015344788996178) (lf 12684927125)) (node (lf 133605361377491) (lf 119852807847980) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028053) (lf 105015977410608) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1319063) (lf 878294296783290396) (lf 107763280150566) (lf 1319063)) (node (lf 33539064487979) (lf 6715371533333206204444) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555817045) (lf 8265096203806836424750) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658419772) (lf 14094426194) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 1138823) (lf 115457138689183988937637950) (lf 7748299118475156291592) (lf 1138823)) (node (lf 6510092321) (lf 92361929850915) (lf 6936777505910978658346) (lf 6510092321)) (node (lf 68723839311931) (lf 1008892084880769052) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218715) (lf 900819986133090358) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 110512261243017) (lf 3440925) (lf 828739301008605196) (lf 110512261243017)) (node (lf 31339370061833) (lf 963865988708352046) (lf 115454224498736) (lf 31339370061833)) (node (lf 8412670170696942895236) (lf 6715398561528040243240) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1941733) (lf 9150539933640156676168) (lf 1941733) (lf 1941733))) (node (node (lf 14161436819) (lf 3227973) (lf 7231952420594004721684) (lf 14161436819)) (node (lf 131403384971431) (lf 113262784528460) (lf 13153992772) (lf 131403384971431)) (node (lf 59928820162573) (lf 963865983540641836) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449731119) (lf 909832138022010900) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537361547) (lf 3408249) (lf 7453367401470543560740) (lf 10537361547)) (node (lf 135802102669491) (lf 981868287690637336) (lf 135802102669491) (lf 135802102669491)) (node (lf 134705007206611) (lf 1117015860944044076) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577781975) (lf 1062954527366152242) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2483200005) (lf 2105473) (lf 846751500763267080) (lf 2483200005)) (node (lf 1351843) (lf 1116999921246863400) (lf 9002893906963499352106) (lf 1351843)) (node (lf 12953559197) (lf 9150404801462079504412) (lf 12953559197) (lf 12953559197)) (node (lf 794719) (lf 927843783054819386) (lf 794719) (lf 794719))) (node (node (lf 11476885643) (lf 3309863) (lf 8117414146134136815628) (lf 11476885643)) (node (lf 58827026571307) (lf 954870335600754742) (lf 8707746006181656166450) (lf 58827026571307)) (node (lf 7896134315035445444742) (lf 9297978760649094119464) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892551) (lf 1135030259721961548) (lf 1892551) (lf 1892551))) (node (node (lf 10268876933) (lf 3391821) (lf 8117477200926966628372) (lf 10268876933)) (node (lf 11289920815357227327522) (lf 981901280086278228) (lf 8117513257211776352326) (lf 11289920815357227327522)) (node (lf 100949364644900102929432590) (lf 864793387331960876) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852679219) (lf 1004418176631062564) (lf 7852679219) (lf 7852679219))) (node (node (lf 51131384569869) (lf 3441023) (lf 129753378816036) (lf 51131384569869)) (node (lf 66524279136297) (lf 7084369463003828371480) (lf 66524279136297) (lf 66524279136297)) (node (lf 12618104422856248672326) (lf 9297996778346138517550) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249018041) (lf 945860937725395004) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 2617368583) (lf 17248821441) (lf 107761266884616) (lf 2617368583)) (node (lf 30239724216359) (lf 5100822572) (lf 846774590507466800) (lf 30239724216359)) (node (lf 35737953509409) (lf 900805692481929244) (lf 35737953509409) (lf 35737953509409)) (node (lf 1153045214564941984) (lf 981890277923455040) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1171595) (lf 3244337) (lf 9395896332) (lf 1171595)) (node (lf 33538393350187) (lf 981886984287633466) (lf 12348686392) (lf 33538393350187)) (node (lf 110514207752328) (lf 9150449844055423057960) (lf 110514207752328) (lf 110514207752328)) (node (lf 16711753897) (lf 860290892048072712) (lf 16711753897) (lf 16711753897))) (node (node (lf 12282159239) (lf 3424599) (lf 747687703466000420) (lf 12282159239)) (node (lf 12685041829) (lf 1135043456478969976) (lf 990907372917112912) (lf 12685041829)) (node (lf 63228026200147) (lf 1135012667535654956) (lf 63228026200147) (lf 63228026200147)) (node (lf 68727597867093) (lf 860290894329774122) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 8117288054694580748428) (lf 89620398833688) (lf 6936777503711955402790) (lf 8117288054694580748428)) (node (lf 101717107875993) (lf 927825091357147160) (lf 101717107875993) (lf 101717107875993)) (node (lf 104575551798932480008470554) (lf 927837185985052718) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846250203) (lf 1004418179181199434) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 9740061028098481635332) (lf 3244301) (lf 7231862344203410636812) (lf 9740061028098481635332)) (node (lf 127005875364007) (lf 138549404860460) (lf 12616958000) (lf 127005875364007)) (node (lf 581699) (lf 8265123215508996046876) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 9150566950839874437184) (lf 1892547) (lf 1892547))) (node (node (lf 1543675923) (lf 3440955) (lf 7231871355800711905300) (lf 1543675923)) (node (lf 59927477723173) (lf 981890282822516800) (lf 12617121852) (lf 59927477723173)) (node (lf 8634058124478159274122) (lf 9150512894450206359592) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943787) (lf 1004418175020449804) (lf 16040943787) (lf 16040943787))) (node (node (lf 88520954912905) (lf 3162467) (lf 90165322580004) (lf 88520954912905)) (node (lf 846777896962130068) (lf 7084306412609045069848) (lf 9003074078436385194076) (lf 846777896962130068)) (node (lf 8043744303020015894674) (lf 954876376337989676) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549861) (lf 12818448432) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269911) (lf 878297595318222876) (lf 11140726822) (lf 1269911)) (node (lf 32439015923739) (lf 756690504405811228) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398294605) (lf 8265105211006091182126) (lf 51133398294605) (lf 51133398294605)) (node (lf 139105067180253) (lf 1062972121699680338) (lf 139105067180253) (lf 139105067180253)))))) (node (node (node (node (node (lf 155653) (lf 139104664395965) (lf 15839518828) (lf 155653)) (node (lf 1564823) (lf 878307490923020316) (lf 120957419880486) (lf 1564823)) (node (lf 103916399583387) (lf 9297915703657241051164) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605853) (lf 9298167915131978907694) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 11342520455) (lf 3277077) (lf 8117306059743079727116) (lf 11342520455)) (node (lf 8486322024707295297670) (lf 878304193596047406) (lf 13153894448) (lf 8486322024707295297670)) (node (lf 1663171) (lf 837761893560320040) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 927851479636213832) (lf 1990851) (lf 1990851))) (node (node (lf 3422773267) (lf 3277117) (lf 93468420816916) (lf 3422773267)) (node (lf 26941189349415) (lf 1116999922857476160) (lf 134153036005436) (lf 26941189349415)) (node (lf 51132458688581) (lf 9298140890235679752232) (lf 51132458688581) (lf 51132458688581)) (node (lf 68726792429645) (lf 1062972117002059788) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 828746454143238280) (lf 3244397) (lf 6936804524210208047140) (lf 828746454143238280)) (node (lf 1098981675520786580) (lf 9150341748868272947224) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 64327672045651) (lf 963886874261880876) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147495) (lf 129755190755376) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1335435) (lf 2105535) (lf 90169080578056) (lf 1335435)) (node (lf 1319065) (lf 878297596123529256) (lf 101166478721066) (lf 1319065)) (node (lf 68723839311917) (lf 7084333436405832597532) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103322218709) (lf 9150512902146787754038) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 5033271307) (lf 3440927) (lf 9395634188) (lf 5033271307)) (node (lf 101716168335497) (lf 1008901980485607470) (lf 14093533232) (lf 101716168335497)) (node (lf 43435608825863) (lf 7600842277067709333544) (lf 43435608825863) (lf 43435608825863)) (node (lf 15906676933) (lf 1135020364117164108) (lf 15906676933) (lf 15906676933))) (node (node (lf 10182728842672787832836) (lf 3211591) (lf 8117414150532183326740) (lf 10182728842672787832836)) (node (lf 26941189365801) (lf 136350381572172) (lf 8117513256112264724548) (lf 26941189365801)) (node (lf 100344237589254090412032012) (lf 837769590141796396) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943823) (lf 990896931314827284) (lf 16040943823) (lf 16040943823))) (node (node (lf 12550627467) (lf 3187075) (lf 8707745998485074772004) (lf 12550627467)) (node (lf 135801968418967) (lf 6862972505321892069400) (lf 135801968418967) (lf 135801968418967)) (node (lf 134705007206549) (lf 819750794793762862) (lf 134705007206549) (lf 134705007206549)) (node (lf 66528440393785) (lf 1004413779926663224) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 11074084997) (lf 8658034753) (lf 9127198728) (lf 11074084997)) (node (lf 24741763391493) (lf 100066497314860) (lf 8117477213021594533930) (lf 24741763391493)) (node (lf 1564735) (lf 9150422815860589019164) (lf 1564735) (lf 1564735)) (node (lf 1827035) (lf 9150539925943575281722) (lf 1827035) (lf 1827035))) (node (node (lf 42334217805837) (lf 3244331) (lf 8117450174931155845132) (lf 42334217805837)) (node (lf 90068884532267570048622626) (lf 1135007172595253302) (lf 846777890384609336) (lf 90068884532267570048622626)) (node (lf 44535120453701) (lf 7822257249148155150376) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 9298140914424935563348) (lf 16577781927) (lf 16577781927))) (node (node (lf 1237015) (lf 3211601) (lf 115458653700116) (lf 1237015)) (node (lf 16308953267) (lf 1008923977362178134) (lf 990902974870585418) (lf 16308953267)) (node (lf 1071978770998018190) (lf 1008908577555300396) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846332147) (lf 1099000915631702052) (lf 16846332147) (lf 16846332147))) (node (node (lf 85837127663780156267462668) (lf 107215269134371) (lf 93469628776486) (lf 85837127663780156267462668)) (node (lf 66524279021593) (lf 7084387477402337886232) (lf 66524279021593) (lf 66524279021593)) (node (lf 118211661586583) (lf 7896071250339426730030) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615707) (lf 1098983325056270396) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 11208302727) (lf 3260675) (lf 9127460872) (lf 11208302727)) (node (lf 56628540203047) (lf 116561319460908) (lf 891813885987192880) (lf 56628540203047)) (node (lf 96718788228421268288176160) (lf 963856087936237596) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 876647) (lf 8265069192104676802624) (lf 876647) (lf 876647))) (node (node (lf 11745222791) (lf 3309875) (lf 129751768203276) (lf 11745222791)) (node (lf 59926403964965) (lf 1135009371618508858) (lf 134152767569976) (lf 59926403964965)) (node (lf 58829979607051) (lf 8265042157312772997160) (lf 58829979607051) (lf 58829979607051)) (node (lf 7449960523) (lf 860280996711710732) (lf 7449960523) (lf 7449960523))) (node (node (lf 31337759301653) (lf 3473755) (lf 7231889378995314442276) (lf 31337759301653)) (node (lf 16443138197) (lf 6715317487938654404632) (lf 1062970465587003472) (lf 16443138197)) (node (lf 102158438002440724053245970) (lf 981894675969933356) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936101522781798484) (lf 1004418177033715754) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 270351) (lf 963877532842246168) (lf 7305757421183091310630) (lf 270351)) (node (lf 16711688377) (lf 8265069170114444247064) (lf 16711688377) (lf 16711688377)) (node (lf 138003407855819) (lf 1135002771931103278) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732084845) (lf 1099000918181838922) (lf 68727732084845) (lf 68727732084845))))) (node (node (node (node (lf 155659) (lf 9445872513900345000124) (lf 1098999268176199772) (lf 155659)) (node (lf 8191210140627507527822) (lf 954870333855924252) (lf 882798990016774186) (lf 8191210140627507527822)) (node (lf 9224227824150620029098) (lf 864776894657429532) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057741) (lf 9297996782744185028662) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 11342520453) (lf 3375385) (lf 6936741460621285212172) (lf 11342520453)) (node (lf 22542605918217) (lf 900827139535339566) (lf 108857020432432) (lf 22542605918217)) (node (lf 42336097181701) (lf 927833887449907240) (lf 42336097181701) (lf 42336097181701)) (node (lf 1876069) (lf 1117002666804346952) (lf 1876069) (lf 1876069))) (node (node (lf 10403094675) (lf 3440961) (lf 9932505108) (lf 10403094675)) (node (lf 25841409253391) (lf 109964249628744) (lf 9002902928456405270596) (lf 25841409253391)) (node (lf 51132458688525) (lf 819750793317302316) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429788191944845393964) (lf 860280997248581652) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1946378259) (lf 3482023) (lf 9002839860469435924516) (lf 1946378259)) (node (lf 30239992635415) (lf 837753097467297816) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135158293) (lf 981902372551442476) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986667575) (lf 1004411580500721714) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 7158066364012550996100) (lf 2056383) (lf 6789167505832317108232) (lf 7158066364012550996100)) (node (lf 1843361) (lf 864783498371137576) (lf 846770193803214890) (lf 1843361)) (node (lf 11658900734477227884572) (lf 8043564128240474112028) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1135030266232520916) (lf 7822284280641524072506) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 5033517067) (lf 3195173) (lf 8707691942095406694412) (lf 5033517067)) (node (lf 12416524453) (lf 1135002774548742190) (lf 1098999263142838320) (lf 12416524453)) (node (lf 56630687948871) (lf 9150368779262130241576) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449927751) (lf 981902372551442508) (lf 7449927751) (lf 7449927751))) (node (node (lf 10268876947) (lf 3457353) (lf 8117450179329202356244) (lf 10268876947)) (node (lf 11215908654132681343016) (lf 954876383787122766) (lf 134153572876356) (lf 11215908654132681343016)) (node (lf 44535523139655) (lf 927841584031383596) (lf 44535523139655) (lf 44535523139655)) (node (lf 1958125) (lf 1004396186398179364) (lf 1958125) (lf 1958125))) (node (node (lf 15944730714125) (lf 3416479) (lf 8117477209723059650596) (lf 15944730714125)) (node (lf 9076653869361651826838) (lf 7600842268271616311320) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269653364884) (lf 9297978763947629002798) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1693419988264583224) (lf 12348547128) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 13221601413) (lf 17249050849) (lf 101164197019656) (lf 13221601413)) (node (lf 88255274378863047984037892) (lf 105557411594275) (lf 1062942977796210730) (lf 88255274378863047984037892)) (node (lf 516143) (lf 7600923335263932383260) (lf 516143) (lf 516143)) (node (lf 12987084341976450695248) (lf 7600959383852160712768) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 10537246859) (lf 3440941) (lf 9002902897670079692812) (lf 10537246859)) (node (lf 129205167055019) (lf 900827140340645946) (lf 107764488110136) (lf 129205167055019)) (node (lf 1477220814650114056) (lf 7379562412976084877352) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1892521) (lf 9150593986731289870426) (lf 1892521) (lf 1892521))) (node (node (lf 84023517546404981246148614) (lf 3227987) (lf 129752305074196) (lf 84023517546404981246148614)) (node (lf 133603213631667) (lf 1117012567442522202) (lf 9002956974950468698186) (lf 133603213631667)) (node (lf 53331750412361) (lf 105558217064492) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577880243) (lf 1004418176765280294) (lf 16577880243) (lf 16577880243))) (node (node (lf 121506572230797) (lf 107212584615960) (lf 882796790993518630) (lf 121506572230797)) (node (lf 11511308769138242289688) (lf 8265006119719660945432) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1108007568553951382) (lf 9298023799943902789678) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255135803) (lf 1098986074036666436) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 11208417415) (lf 3326211) (lf 129751499767816) (lf 11208417415)) (node (lf 88859811120685952419553314) (lf 119859854393388) (lf 990893079265738800) (lf 88859811120685952419553314)) (node (lf 869299194305118368) (lf 1134992876326453276) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892581) (lf 8265096213702441074752) (lf 1892581) (lf 1892581))) (node (node (lf 87970460827784) (lf 3506487) (lf 6789140490831622602772) (lf 87970460827784)) (node (lf 33538393350181) (lf 105564055633984) (lf 8707746011679214305340) (lf 33538393350181)) (node (lf 99740291233316286277107722) (lf 963862685006004264) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7181262891) (lf 1004400582834143244) (lf 7181262891) (lf 7181262891))) (node (node (lf 10330320810210796666888) (lf 3375457) (lf 93469494558756) (lf 10330320810210796666888)) (node (lf 12416491669) (lf 8264843990133075312664) (lf 129756465823826) (lf 12416491669)) (node (lf 133605092925651) (lf 113254932774956) (lf 133605092925651) (lf 133605092925651)) (node (lf 16980549875) (lf 1098983323848310826) (lf 16980549875) (lf 16980549875))) (node (node (lf 516111) (lf 1134996726496591896) (lf 7453367402570055188518) (lf 516111)) (node (lf 136902151184537) (lf 9298167903037351002136) (lf 136902151184537) (lf 136902151184537)) (node (lf 9224371956933029609626) (lf 9150512897748741242926) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329235005) (lf 1826896) (lf 68727329235005) (lf 68727329235005))))) (node (node (node (node (lf 1204357) (lf 1007735) (lf 8707493781512778776584) (lf 1204357)) (node (lf 6509830173) (lf 1116999920441557020) (lf 11408900138) (lf 6509830173)) (node (lf 1548349) (lf 954848888547016732) (lf 1548349) (lf 1548349)) (node (lf 51132995575837) (lf 8043645207327418089526) (lf 51132995575837) (lf 51132995575837))) (node (node (lf 11342651529) (lf 3277083) (lf 93467883945996) (lf 11342651529)) (node (lf 31339370061861) (lf 927848737299611694) (lf 13556596784) (lf 31339370061861)) (node (lf 97926681115941660810297348) (lf 1008898681950535720) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 9298086864632337252424) (lf 7852564549) (lf 7852564549))) (node (node (lf 14161207443) (lf 3547567) (lf 97866467393556) (lf 14161207443)) (node (lf 91277957943850287122137102) (lf 981894683016511560) (lf 8707773037675025088580) (lf 91277957943850287122137102)) (node (lf 44535388872717) (lf 95662612267052) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484325) (lf 860288693830090772) (lf 16980484325) (lf 16980484325))) (node (node (lf 6107389979) (lf 3342709) (lf 846766895268331556) (lf 6107389979)) (node (lf 93696104730989123407757334) (lf 927825091356885016) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135043605) (lf 1008926169741606956) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130743) (lf 12819251250) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1409392645) (lf 1958111) (lf 8707628889501600137224) (lf 1409392645)) (node (lf 319523) (lf 954870334661230632) (lf 107763548586026) (lf 319523)) (node (lf 12685107357) (lf 6863008536317934354460) (lf 12685107357) (lf 12685107357)) (node (lf 1135028616763703452) (lf 900822185156345914) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 13624254603) (lf 3326245) (lf 846753701128798220) (lf 13624254603)) (node (lf 1400875) (lf 900827140072210486) (lf 103366038880306) (lf 1400875)) (node (lf 98531217821735768159698950) (lf 819747496258879528) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6912794663) (lf 1117012562409111628) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321931657349) (lf 3260747) (lf 108861583835156) (lf 86321931657349)) (node (lf 32439284424723) (lf 1117005970372755534) (lf 111063962566726) (lf 32439284424723)) (node (lf 43435743043599) (lf 1008906378532012076) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986913395) (lf 882810541331480612) (lf 7986913395) (lf 7986913395))) (node (node (lf 33537050976269) (lf 3359103) (lf 115459727441956) (lf 33537050976269)) (node (lf 35737953558553) (lf 9150368770466037219352) (lf 35737953558553) (lf 35737953558553)) (node (lf 1761367) (lf 7822257252446690033710) (lf 1761367) (lf 1761367)) (node (lf 16712130745) (lf 1062954527768805432) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1105927) (lf 17249018049) (lf 7453367386077380771848) (lf 1105927)) (node (lf 15369314469) (lf 109962102112300) (lf 134151828045866) (lf 15369314469)) (node (lf 1564847) (lf 8265006121918684200988) (lf 1564847) (lf 1564847)) (node (lf 12987084341976450596896) (lf 9298059838636526469184) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 5301723147) (lf 3440943) (lf 8707773006888699510796) (lf 5301723147)) (node (lf 1053944578863022218) (lf 927848738104918074) (lf 891813886658396216) (lf 1053944578863022218)) (node (lf 110514274869385) (lf 7896071247040891846696) (lf 110514274869385) (lf 110514274869385)) (node (lf 2040009) (lf 860280996443275272) (lf 2040009) (lf 2040009))) (node (node (lf 14429659287) (lf 3424597) (lf 747687701318516772) (lf 14429659287)) (node (lf 12416606373) (lf 1117015865977405536) (lf 8707854105766852788298) (lf 12416606373)) (node (lf 50033618231379) (lf 981890277923356716) (lf 50033618231379) (lf 50033618231379)) (node (lf 9224480056519836713138) (lf 860285396771553322) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 121508719730837) (lf 878304192119652376) (lf 11140464678) (lf 121508719730837)) (node (lf 16711622839) (lf 7600959361861928157208) (lf 16711622839) (lf 16711622839)) (node (lf 51133398278219) (lf 8265042160611307880494) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 111063492853834) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 40133852209159) (lf 3293449) (lf 738667307924226060) (lf 40133852209159)) (node (lf 127005338443943) (lf 123158389325868) (lf 891816085010481200) (lf 127005338443943)) (node (lf 1153027620231119008) (lf 9298113862040845713436) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876131) (lf 9150548936441364922432) (lf 1876131) (lf 1876131))) (node (node (lf 10738581640) (lf 3326265) (lf 8117306064141126238228) (lf 10738581640)) (node (lf 59927477755949) (lf 954868685058244672) (lf 7748542341442337062972) (lf 59927477755949)) (node (lf 981897982089117834) (lf 1134999473396219944) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906726091) (lf 909832137485139980) (lf 15906726091) (lf 15906726091))) (node (node (lf 10330428900450345582600) (lf 3490145) (lf 882795691481890852) (lf 10330428900450345582600)) (node (lf 16443220133) (lf 6420223625954293252120) (lf 129757136912476) (lf 16443220133)) (node (lf 120410953375891) (lf 123151745384492) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980582645) (lf 103360468844592) (lf 16980582645) (lf 16980582645))) (node (node (lf 1319055) (lf 89620667007004) (lf 9002893904764476096550) (lf 1319055)) (node (lf 33539064487963) (lf 6862945485923151052828) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332555817037) (lf 9150539919346505515054) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852675792889672658288700) (lf 14966997074) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 1204359) (lf 2105595) (lf 9002677715489687502856) (lf 1204359)) (node (lf 10805813401) (lf 92369915838504) (lf 6936804527508742930474) (lf 10805813401)) (node (lf 33539064438813) (lf 1116978477548273692) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709890977949) (lf 9150485880549023481910) (lf 123709890977949) (lf 123709890977949))) (node (node (lf 7379454317793297612932) (lf 3490077) (lf 846753699786522636) (lf 7379454317793297612932)) (node (lf 10920724715757726105608) (lf 963877534318641198) (lf 655408) (lf 10920724715757726105608)) (node (lf 1026937276495052932) (lf 6862972514117985091624) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2007269) (lf 9298167929425630068808) (lf 2007269) (lf 2007269))) (node (node (lf 7748434236364146507923) (lf 3260741) (lf 101165002326036) (lf 7748434236364146507923)) (node (lf 855780147877691534) (lf 116561319460940) (lf 990899676335702084) (lf 855780147877691534)) (node (lf 59929625468997) (lf 981880382318559276) (lf 59929625468997) (lf 59929625468997)) (node (lf 1958123) (lf 105013293219860) (lf 1958123) (lf 1958123))) (node (node (lf 12550643867) (lf 3424633) (lf 882795692287361060) (lf 12550643867)) (node (lf 101717107859607) (lf 1008889885857513496) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330785941) (lf 1135030259721961516) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781943) (lf 1062972119552196658) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630683653) (lf 8658067577) (lf 882780298319101960) (lf 4630683653)) (node (lf 1368227) (lf 1134999476013858856) (lf 891806190077001770) (lf 1368227)) (node (lf 16980123837) (lf 9297978754052024352796) (lf 16980123837) (lf 16980123837)) (node (lf 778331) (lf 1008908577555447866) (lf 778331) (lf 778331))) (node (node (lf 13624500363) (lf 3326247) (lf 8707709956493916209164) (lf 13624500363)) (node (lf 32438613270539) (lf 963877534855512118) (lf 120958225186866) (lf 32438613270539)) (node (lf 8486430125394151096454) (lf 7084387486198430908456) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892519) (lf 1135043453861691468) (lf 1892519) (lf 1892519))) (node (node (lf 117108257235077) (lf 3359055) (lf 9002920916466635718676) (lf 117108257235077)) (node (lf 11289920813158002606098) (lf 1008922877850550356) (lf 120959567364166) (lf 11289920813158002606098)) (node (lf 100949364644899552838074382) (lf 900822184887795756) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986896947) (lf 12819136548) (lf 7986896947) (lf 7986896947))) (node (node (lf 85835946946058649289785356) (lf 3506559) (lf 134151425392676) (lf 85835946946058649289785356)) (node (lf 66524279136281) (lf 7379517368183718068248) (lf 66524279136281) (lf 66524279136281)) (node (lf 12617996332616565440534) (lf 7379562416274619760686) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1153058410315284664) (lf 1004418178241675324) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 2617434119) (lf 3162371) (lf 9002893888271801679880) (lf 2617434119)) (node (lf 25841275035655) (lf 13086851116) (lf 97861903990832) (lf 25841275035655)) (node (lf 70922862534705) (lf 7822320292945868685340) (lf 70922862534705) (lf 70922862534705)) (node (lf 140752589668512) (lf 1008911876090331200) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 1171591) (lf 3162419) (lf 1062926485121794060) (lf 1171591)) (node (lf 26941055131661) (lf 981891933633462330) (lf 1062950674377605176) (lf 26941055131661)) (node (lf 1663051) (lf 9298023796645367906344) (lf 1663051) (lf 1663051)) (node (lf 1117019166727536808) (lf 945860934235734024) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 14429642887) (lf 3490135) (lf 91270471270436) (lf 14429642887)) (node (lf 12685041813) (lf 1135043458626453624) (lf 1098993765584617552) (lf 12685041813)) (node (lf 50033483997203) (lf 109956263641132) (lf 50033483997203) (lf 50033483997203)) (node (lf 66528306045013) (lf 882810541734133802) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 8117414157133615939732) (lf 107212584878104) (lf 6936804525309719674918) (lf 8117414157133615939732)) (node (lf 136901614297257) (lf 981868287690899480) (lf 136901614297257) (lf 136901614297257)) (node (lf 104576584825608357357961242) (lf 954858784151928878) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 13557555274) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 9740205143286557491204) (lf 3260685) (lf 7305649320498383061004) (lf 9740205143286557491204)) (node (lf 6715398561535624495238) (lf 138551552344108) (lf 1062952873400696880) (lf 6715398561535624495238)) (node (lf 614467) (lf 9298140883638609985564) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 9298140903429819285568) (lf 1892515) (lf 1892515))) (node (node (lf 1812111379) (lf 3473723) (lf 7748380189865518874644) (lf 1812111379)) (node (lf 59926403915789) (lf 981891934036115520) (lf 1062952873400860732) (lf 59926403915789)) (node (lf 44535388921925) (lf 9298086847040151207976) (lf 44535388921925) (lf 44535388921925)) (node (lf 16846250155) (lf 12818939916) (lf 16846250155) (lf 16846250155))) (node (node (lf 101715094446217) (lf 3309923) (lf 11006246948) (lf 101715094446217)) (node (lf 1098981675520901284) (lf 7379454317788934766616) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 8929206032956583854226) (lf 963883575726948396) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980549845) (lf 115461539381296) (lf 16980549845) (lf 16980549845))) (node (node (lf 1269903) (lf 878301993364799516) (lf 990883183661285414) (lf 1269903)) (node (lf 67623924949035) (lf 7822176177757792567324) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718605909) (lf 8265123225404600696878) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067180221) (lf 1098993770618060882) (lf 139105067180221) (lf 139105067180221)))))) (node (node (node (node (node (lf 286725) (lf 139104127525053) (lf 16375513151) (lf 286725)) (node (lf 1826967) (lf 89620667269148) (lf 134151559610406) (lf 1826967)) (node (lf 138001394393259) (lf 783712100156801052) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555767885) (lf 9298276001523035996206) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 13490004103) (lf 3293461) (lf 8707601870102859120652) (lf 13490004103)) (node (lf 1384489) (lf 864786796906020910) (lf 990899676335603760) (lf 1384489)) (node (lf 1728707) (lf 864783491727196200) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 954873077803089992) (lf 1990819) (lf 1990819))) (node (node (lf 5570256915) (lf 3350935) (lf 8117333085738890510356) (lf 5570256915)) (node (lf 61026184060971) (lf 1135012670153392192) (lf 8707854098070271393852) (lf 61026184060971)) (node (lf 59928551710789) (lf 9150593959243499175976) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792233005) (lf 1098983321835044876) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 828750302635278472) (lf 3309933) (lf 828752496758816804) (lf 828750302635278472)) (node (lf 1499191) (lf 9297915701458217795608) (lf 1499191) (lf 1499191)) (node (lf 51132995624981) (lf 1008922871206674476) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147479) (lf 134153237332016) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1597579) (lf 2056439) (lf 747672308155727880) (lf 1597579)) (node (lf 12953329817) (lf 878301994170105896) (lf 8707691958588081111082) (lf 12953329817)) (node (lf 68723839311901) (lf 783712102170083356) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890928797) (lf 9298276005921082507318) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 2885804043) (lf 3490079) (lf 1062926485121531916) (lf 2885804043)) (node (lf 12416524455) (lf 1008913530592428078) (lf 14764703792) (lf 12416524455)) (node (lf 56630687899719) (lf 7822203205952626606120) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676901) (lf 981901273039798348) (lf 15906676901) (lf 15906676901))) (node (node (lf 10182981044251920580612) (lf 3227975) (lf 9002857866071852417044) (lf 10182981044251920580612)) (node (lf 35737416622125) (lf 136352529055820) (lf 9002956971651933814852) (lf 35737416622125)) (node (lf 100344827939109294114947084) (lf 864791188308672556) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943791) (lf 1062954525352886292) (lf 16040943791) (lf 16040943791))) (node (node (lf 14698111115) (lf 3219847) (lf 108862657576996) (lf 14698111115)) (node (lf 7010591510958326464662) (lf 7084333434206809341976) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 7822239238048180518958) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926621122617) (lf 105015709139000) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 13221568645) (lf 8657838145) (lf 1062924286098276360) (lf 13221568645)) (node (lf 55528357437477) (lf 107214597963820) (lf 8707773023381373927466) (lf 55528357437477)) (node (lf 532543) (lf 9297996768450533867548) (lf 532543) (lf 532543)) (node (lf 1827031) (lf 9150593969139103825978) (lf 1827031) (lf 1827031))) (node (node (lf 9887652997285959254020) (lf 3260715) (lf 8707745985290935238668) (lf 9887652997285959254020)) (node (lf 90068884478223274941366282) (lf 1135014320695902262) (lf 7748479288848530505784) (lf 90068884478223274941366282)) (node (lf 40136939708425) (lf 8043618178033072422952) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 9298167936022699835476) (lf 15503777959) (lf 15503777959))) (node (node (lf 3691192343) (lf 3244369) (lf 8117513229723985657876) (lf 3691192343)) (node (lf 12550824083) (lf 1117010368419266646) (lf 1062960569982255178) (lf 12550824083)) (node (lf 8781650092016033906830) (lf 1116994970222805036) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 1004396186532397094) (lf 16443662547) (lf 16443662547))) (node (node (lf 85837127663781805736230924) (lf 878287699444989976) (lf 801731996492890150) (lf 85837127663781805736230924)) (node (lf 11511056563710617518104) (lf 7379562404179991855128) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 135804116164759) (lf 8043645202929371578414) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389615675) (lf 13154902084) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13355786375) (lf 3285391) (lf 1062924286098538504) (lf 13355786375)) (node (lf 56628003266567) (lf 117658683621420) (lf 909828284765110320) (lf 56628003266567)) (node (lf 96718788228421268019740704) (lf 981870486714155036) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 942183) (lf 9150512907644345892928) (lf 942183) (lf 942183))) (node (node (lf 13892968591) (lf 3326259) (lf 134149814779916) (lf 13892968591)) (node (lf 33538124898317) (lf 1135014320964337722) (lf 9003002001051137835064) (lf 33538124898317)) (node (lf 99740291233317385855918146) (lf 9298059825442386935848) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7449960491) (lf 1004396184787566604) (lf 7449960491) (lf 7449960491))) (node (node (lf 31338296188949) (lf 3490139) (lf 7305676355290286866468) (lf 31338296188949)) (node (lf 12685090981) (lf 7084252369413516525592) (lf 1098999263142838352) (lf 12685090981)) (node (lf 102158438020455122562727954) (lf 1008916274136809516) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724936103172250566740) (lf 12819185706) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 221207) (lf 981891931351760920) (lf 7453331373773036159014) (lf 221207)) (node (lf 12416524441) (lf 9298113859841822457880) (lf 12416524441) (lf 12416524441)) (node (lf 9224371956933029675210) (lf 7822347324439237607470) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926889558125) (lf 115461539381328) (lf 70926889558125) (lf 70926889558125))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445872513899808129212) (lf 1099008064269221996) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 963877533110681628) (lf 891806189405732906) (lf 1318945)) (node (lf 9224227824150620029082) (lf 900805692213264412) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555702301) (lf 7379562420672666271798) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 13490004101) (lf 3408153) (lf 7231889365801174908940) (lf 13490004101)) (node (lf 31339370061863) (lf 95668450983982) (lf 13288128560) (lf 31339370061863)) (node (lf 97926681115943860034904130) (lf 954855485616783400) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852630117) (lf 1135017065582264392) (lf 7852630117) (lf 7852630117))) (node (node (lf 12013707411) (lf 3473729) (lf 990873288056373268) (lf 12013707411)) (node (lf 61026049810471) (lf 927851487487967304) (lf 909834882237677636) (lf 61026049810471)) (node (lf 59928551710733) (lf 837765192095219756) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016824868412175078228012) (lf 105013292957716) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 3959660571) (lf 3178869) (lf 7231970443788607258660) (lf 3959660571)) (node (lf 65424633258023) (lf 864774695634173976) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327672045637) (lf 1008923970718318636) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130803) (lf 909832140035276850) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 1089541) (lf 2023663) (lf 6936741458422261956616) (lf 1089541)) (node (lf 15101075617) (lf 878307491728326696) (lf 103365502009386) (lf 15101075617)) (node (lf 12953559227) (lf 8264925057125391384604) (lf 12953559227) (lf 12953559227)) (node (lf 1008927827197329564) (lf 8265006138411358617658) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 9597722763) (lf 3227941) (lf 7231970430594467725324) (lf 9597722763)) (node (lf 11342749833) (lf 1135014320159031342) (lf 1099008059235991600) (lf 11342749833)) (node (lf 47834057990151) (lf 9297942731852075089960) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449927719) (lf 1008923970718318668) (lf 7449927719) (lf 7449927719))) (node (node (lf 117108257235091) (lf 3162443) (lf 8707745989688981749780) (lf 117108257235091)) (node (lf 1369121227842879528) (lf 963883583041880142) (lf 8707854102468317904964) (lf 1369121227842879528)) (node (lf 61028331806791) (lf 954863182198259756) (lf 61028331806791) (lf 61028331806791)) (node (lf 2105581) (lf 105014366699556) (lf 2105581) (lf 2105581))) (node (node (lf 33537051025429) (lf 3441021) (lf 8707773020082839044132) (lf 33537051025429)) (node (lf 9076653868811560468630) (lf 7822203197156533583896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098995421161226388) (lf 7084387489496965791790) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1693423836756623416) (lf 12819300408) (lf 1693423836756623416) (lf 1693423836756623416)))) (node (node (node (lf 11074183301) (lf 17249050817) (lf 8707691939896383438856) (lf 11074183301)) (node (lf 10773348921001831055364) (lf 105564055535660) (lf 115460130095146) (lf 10773348921001831055364)) (node (lf 1581247) (lf 7822284264148849655836) (lf 1581247) (lf 1581247)) (node (lf 12986944728738600452128) (lf 7822320312737077985344) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 10537246853) (lf 3457325) (lf 909804095912099852) (lf 10537246853)) (node (lf 837765199679471754) (lf 102265520750650) (lf 8117450199120411656248) (lf 837765199679471754)) (node (lf 1477224663142154248) (lf 864783492532666408) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 2040037) (lf 12818571312) (lf 2040037) (lf 2040037))) (node (node (lf 10268893331) (lf 3277139) (lf 134150351650836) (lf 10268893331)) (node (lf 133602945163411) (lf 1135026963804553306) (lf 120959835799626) (lf 133602945163411)) (node (lf 53331750395977) (lf 927847081589604396) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846315731) (lf 12819152934) (lf 16846315731) (lf 16846315731))) (node (node (lf 121506840682637) (lf 783715955561054232) (lf 891803990382477350) (lf 121506840682637)) (node (lf 12953526455) (lf 9150449835259330035736) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568553853078) (lf 900815588086579246) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599027) (lf 1004418178912763974) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 81373255860236) (lf 13355901063)) (node (lf 88859811084653856798556166) (lf 123151745122339) (lf 1062950674377408560) (lf 88859811084653856798556166)) (node (lf 1153027620231151800) (lf 8043735265026314502172) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925349) (lf 9150539929242110165056) (lf 1925349) (lf 1925349))) (node (node (lf 87970460827784) (lf 3522871) (lf 7231862348601457147924) (lf 87970460827784)) (node (lf 26941055082509) (lf 107215269232704) (lf 108864268189756) (lf 26941055082509)) (node (lf 99740291233317385788735498) (lf 981877083783921704) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 109412288176133265261412394) (lf 860288693293219852) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10330428900450345598996) (lf 3408225) (lf 8707628904894762926116) (lf 10330428900450345598996)) (node (lf 16443187365) (lf 9150287705672744402968) (lf 134154512400466) (lf 16443187365)) (node (lf 118211795902611) (lf 116553870311468) (lf 118211795902611) (lf 118211795902611)) (node (lf 16443662549) (lf 105015708942384) (lf 16443662549) (lf 16443662549))) (node (node (lf 86441664369572614215221262) (lf 1135014318682636312) (lf 882796791798988838) (lf 86441664369572614215221262)) (node (lf 9150449853405433495704) (lf 756690502258327580) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 9224371956382669815962) (lf 9298086850338686091310) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68726792364093) (lf 129757338239056) (lf 68726792364093) (lf 68726792364093))))) (node (node (node (node (lf 1335429) (lf 1007727) (lf 666607514862911496) (lf 1335429)) (node (lf 4362346521) (lf 1134996726765027356) (lf 990885382684278826) (lf 4362346521)) (node (lf 35738222026797) (lf 963856087935975452) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725718556701) (lf 9150449851752004452406) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 13490135177) (lf 3375389) (lf 8117333081340843999244) (lf 13490135177)) (node (lf 26940786647049) (lf 954858789453594670) (lf 990902974870536240) (lf 26940786647049)) (node (lf 97926681115943859833552900) (lf 1116985074618040360) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 8043735289215570313288) (lf 7852564517) (lf 7852564517))) (node (node (lf 12013756563) (lf 3178821) (lf 8117369114535909539860) (lf 12013756563)) (node (lf 91277957943849737030778894) (lf 1008916280780783688) (lf 9002920942854914785348) (lf 91277957943849737030778894)) (node (lf 59929625501773) (lf 927837185984806956) (lf 59929625501773) (lf 59929625501773)) (node (lf 138554371817700) (lf 860290892853379092) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 85232590957988797898440714) (lf 3252619) (lf 103365099356196) (lf 85232590957988797898440714)) (node (lf 93696104730988573316399126) (lf 954846689523761176) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12544200348022960848916) (lf 1117012562409111596) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577880279) (lf 14966734898) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 2483134469) (lf 1958079) (lf 801715503818473480) (lf 2483134469)) (node (lf 352291) (lf 963877533915988008) (lf 8117450191423830261802) (lf 352291)) (node (lf 16980091067) (lf 7084369465202851627036) (lf 16980091067) (lf 16980091067)) (node (lf 1135030266232471708) (lf 9150485882748046737466) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 11476787339) (lf 3162407) (lf 7748479264659274694668) (lf 11476787339)) (node (lf 32438747504683) (lf 107214598144054) (lf 882803388868755506) (lf 32438747504683)) (node (lf 118211393167559) (lf 8264961092519480180776) (lf 118211393167559) (lf 118211393167559)) (node (lf 1958119) (lf 1135026961187029068) (lf 1958119) (lf 1958119))) (node (node (lf 10537345173) (lf 3293515) (lf 7748542319452104507412) (lf 10537345173)) (node (lf 63225878470707) (lf 1135020368882270286) (lf 13288210502) (lf 63225878470707)) (node (lf 100949364644900102929465414) (lf 1116992771199516716) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8255348851) (lf 1004411579561197604) (lf 8255348851) (lf 8255348851))) (node (node (lf 51129237020685) (lf 3383707) (lf 8117513238520078680100) (lf 51129237020685)) (node (lf 66524816023607) (lf 9297942723055982067736) (lf 66524816023607) (lf 66524816023607)) (node (lf 65426781003847) (lf 8264979110216524578862) (lf 65426781003847) (lf 65426781003847)) (node (lf 17249018101) (lf 1098983324787834936) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 2617319431) (lf 2105569) (lf 882780299124572168) (lf 2617319431)) (node (lf 1026913085091496068) (lf 109964249595948) (lf 8707854088174666743850) (lf 1026913085091496068)) (node (lf 1581121) (lf 9150449837458353291292) (lf 1581121) (lf 1581121)) (node (lf 140752589668572) (lf 927847081589702720) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 5301723143) (lf 3457327) (lf 9002920912068589207564) (lf 5301723143)) (node (lf 8633913991695749628042) (lf 954865386523361338) (lf 108863999754296) (lf 8633913991695749628042)) (node (lf 13490512009) (lf 8043645199630836695080) (lf 13490512009) (lf 13490512009)) (node (lf 2039977) (lf 105012487651336) (lf 2039977) (lf 2039977))) (node (node (lf 12282159251) (lf 3359063) (lf 6936723459416915230756) (lf 12282159251)) (node (lf 12416606357) (lf 1135030262339436640) (lf 9003002010946742485066) (lf 12416606357)) (node (lf 63227757764691) (lf 1008911876090232876) (lf 63227757764691) (lf 63227757764691)) (node (lf 2007157) (lf 1004400584847409194) (lf 2007157) (lf 2007157))) (node (node (lf 121508719730829) (lf 878307490654584856) (lf 1062940778772693030) (lf 121508719730829)) (node (lf 106115288719529) (lf 7822320290746845429784) (lf 106115288719529) (lf 106115288719529)) (node (lf 51133398212635) (lf 9150485876150976970798) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315739) (lf 122609103142986) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 40133852209157) (lf 3326217) (lf 6789140486433576091660) (lf 40133852209157)) (node (lf 100616656707719) (lf 136350381572140) (lf 909830483788398640) (lf 100616656707719)) (node (lf 1597507) (lf 8043744272225569259548) (lf 1597507) (lf 1597507)) (node (lf 1925351) (lf 9298122889031309770816) (lf 1925351) (lf 1925351))) (node (node (lf 10738565256) (lf 3359035) (lf 747678905225494548) (lf 10738565256)) (node (lf 59926672416781) (lf 954870336271843392) (lf 111063291478076) (lf 59926672416781)) (node (lf 1053955576127045770) (lf 7822347321140702724136) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906726059) (lf 1004413776973873164) (lf 15906726059) (lf 15906726059))) (node (node (lf 84122774184073) (lf 3514795) (lf 891802890870849572) (lf 84122774184073)) (node (lf 16443220117) (lf 6715371531134182948888) (lf 134155183489116) (lf 16443220117)) (node (lf 133605361344659) (lf 136347495530540) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712114389) (lf 107764957872176) (lf 16712114389) (lf 16712114389))) (node (node (lf 1564833) (lf 107212853051420) (lf 909818389563260966) (lf 1564833)) (node (lf 67624059232307) (lf 7084306414808068325404) (lf 67624059232307) (lf 67624059232307)) (node (lf 68725987057755) (lf 9298113871936450363438) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672121417788) (lf 990907379560972370) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 1335431) (lf 2105591) (lf 6272631650169745866760) (lf 1335431)) (node (lf 1319069) (lf 92363473387560) (lf 7231952432688632627242) (lf 1319069)) (node (lf 68723570860077) (lf 1134992876326191132) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103053766869) (lf 981884780365316150) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 1138699) (lf 3522845) (lf 882782497342357516) (lf 1138699)) (node (lf 10920724719606218145800) (lf 981880387217866798) (lf 120952453726256) (lf 10920724719606218145800)) (node (lf 1630279) (lf 7084333443002902364200) (lf 1630279) (lf 1630279)) (node (lf 1876165) (lf 981897974504865868) (lf 1876165) (lf 1876165))) (node (node (lf 1220629) (lf 3293509) (lf 8117396136133673811988) (lf 1220629)) (node (lf 1071961176664260774) (lf 117660831105100) (lf 1062957271447371844) (lf 1071961176664260774)) (node (lf 51132458639373) (lf 1008901980485435436) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958119) (lf 945860935041040404) (lf 1958119) (lf 1958119))) (node (node (lf 14698127515) (lf 3449251) (lf 7748515306650433257508) (lf 14698127515)) (node (lf 135802102669479) (lf 1116976278525018136) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470319253) (lf 1135043453861691436) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577650871) (lf 860290895269298232) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4630814725) (lf 8658067553) (lf 891787497708060680) (lf 4630814725)) (node (lf 1400995) (lf 1135014319756378152) (lf 8707755008982864412714) (lf 1400995)) (node (lf 139101174472861) (lf 7084387479601361141788) (lf 139101174472861) (lf 139101174472861)) (node (lf 778327) (lf 1116994970222952506) (lf 778327) (lf 778327))) (node (node (lf 7453250302387237781643) (lf 3424553) (lf 7453367388276404027404) (lf 7453250302387237781643)) (node (lf 58827831877675) (lf 981891933365026870) (lf 129754318340146) (lf 58827831877675)) (node (lf 8486466154191170060422) (lf 7379535391378320605224) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 9150593980134220103758) (lf 16040911047) (lf 16040911047))) (node (node (lf 14295441557) (lf 3408207) (lf 945837291111841812) (lf 14295441557)) (node (lf 11289920815357025861650) (lf 1117009268907638868) (lf 129755660517446) (lf 11289920815357025861650)) (node (lf 1071978770998051014) (lf 102259682132012) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8255332403) (lf 14966620196) (lf 8255332403) (lf 8255332403))) (node (node (lf 85837127537679366701088780) (lf 3539327) (lf 8707854084876131860516) (lf 85837127537679366701088780)) (node (lf 35737953443865) (lf 819738700165857304) (lf 35737953443865) (lf 35737953443865)) (node (lf 12618104422856248672278) (lf 864786791067549742) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056315) (lf 12819333180) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4765048839) (lf 3187075) (lf 108860778528776) (lf 4765048839)) (node (lf 30239321546759) (lf 113260637044780) (lf 1062947375842476080) (lf 30239321546759)) (node (lf 96716463925156082222497824) (lf 9298059818845317169180) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 843877) (lf 1116998268757835840) (lf 843877) (lf 843877))) (node (node (lf 1433743) (lf 3195187) (lf 1098955282677628940) (lf 1433743)) (node (lf 59926672416811) (lf 1008908582051905594) (lf 115461069619256) (lf 59926672416811)) (node (lf 50033081294923) (lf 900812289551695912) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925227) (lf 12818907144) (lf 1925227) (lf 1925227))) (node (node (lf 14429905047) (lf 3359067) (lf 765702099828031524) (lf 14429905047)) (node (lf 16443220147) (lf 6198808653873847435288) (lf 14764703824) (lf 16443220147)) (node (lf 63227623530515) (lf 927851479636181036) (lf 63227623530515) (lf 63227623530515)) (node (lf 68727329300565) (lf 909832139498405930) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 8117414157133615939724) (lf 927848735823216664) (lf 828753596270444582) (lf 8117414157133615939724)) (node (lf 136901614297241) (lf 1008889885857775640) (lf 136901614297241) (lf 136901614297241)) (node (lf 104576584825608357357895706) (lf 981880382318805038) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 14966931530) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 9740205152082650513412) (lf 3293453) (lf 7453223273088327909388) (lf 9740205152082650513412)) (node (lf 8486322024707362447522) (lf 819750800632234030) (lf 1098981670956531760) (lf 8486322024707362447522)) (node (lf 680003) (lf 9298167905236374257692) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 9150593972437638709312) (lf 1990891) (lf 1990891))) (node (node (lf 3422724115) (lf 3506491) (lf 91269397528596) (lf 3422724115)) (node (lf 59927477723149) (lf 1008911880586788928) (lf 115461338054716) (lf 59927477723149)) (node (lf 51132727140427) (lf 8043735271623384268840) (lf 51132727140427) (lf 51132727140427)) (node (lf 15772246187) (lf 14966423564) (lf 15772246187) (lf 15772246187))) (node (node (lf 6789122479188201341064) (lf 3342691) (lf 1062939679261065252) (lf 6789122479188201341064)) (node (lf 1098981675520901268) (lf 756688305382555672) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 8929206034056095482002) (lf 1008919572671741996) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9298276040563618513108) (lf 1564720) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1564827) (lf 837759151358033948) (lf 1062940778772955174) (lf 1564827)) (node (lf 94905178124558541550665754) (lf 7895963154052764991516) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398294557) (lf 9150566940944269787182) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224653533) (lf 14765514844) (lf 141304224653533) (lf 141304224653533)))))) (node (node (node (node (node (lf 90119) (lf 9445872513900345131228) (lf 16376127604) (lf 90119)) (node (lf 1564815) (lf 107212853313564) (lf 828755793683021866) (lf 1564815)) (node (lf 102816351084699) (lf 819740897712635932) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057749) (lf 7084387493895012302902) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 92919001325703) (lf 3326229) (lf 747674509326467084) (lf 92919001325703)) (node (lf 26940786663461) (lf 878307492130979886) (lf 1062957271447273520) (lf 26940786663461)) (node (lf 1613893) (lf 900812289283031080) (lf 1613893) (lf 1613893)) (node (lf 1597603) (lf 981894675969966152) (lf 1597603) (lf 1597603))) (node (node (lf 5570453523) (lf 3375425) (lf 882786895388868628) (lf 5570453523)) (node (lf 26941189316623) (lf 1135014321366990912) (lf 108864805060676) (lf 26941189316623)) (node (lf 42336231399437) (lf 9298167911833444024360) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429788191944845590572) (lf 1099000914021089292) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 828750302635262088) (lf 3342701) (lf 101166076067876) (lf 828750302635262088)) (node (lf 31339772796967) (lf 783709901133545496) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135158341) (lf 1117009263874179116) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147447) (lf 860288695843356722) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1335443) (lf 2056431) (lf 91268592222216) (lf 1335443)) (node (lf 15100813465) (lf 837761900606865448) (lf 7231970447087142141994) (lf 15100813465)) (node (lf 68723570745373) (lf 7600842270470639566876) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103322218653) (lf 7379562422871689527354) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 5033287691) (lf 3522847) (lf 6936804511016068513804) (lf 5033287691)) (node (lf 11342766217) (lf 1116988376039227438) (lf 15838576688) (lf 11342766217)) (node (lf 47833655336967) (lf 7895990182247599030312) (lf 47833655336967) (lf 47833655336967)) (node (lf 16443547845) (lf 1008922871206674508) (lf 16443547845) (lf 16443547845))) (node (node (lf 10182981046450943836164) (lf 3293511) (lf 7748515297854340235284) (lf 10182981046450943836164)) (node (lf 35737416622121) (lf 138549404860492) (lf 120959433146436) (lf 35737416622121)) (node (lf 100344827939109294114897932) (lf 900819985864507436) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911023) (lf 1062972117538930708) (lf 16040911023) (lf 16040911023))) (node (node (lf 14698373275) (lf 3375485) (lf 909817290051633188) (lf 14698373275)) (node (lf 9076653869361651925158) (lf 7379481339386699038744) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653364932) (lf 8264961095818015064110) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1693423836756623476) (lf 945860937456959544) (lf 1693423836756623476) (lf 1693423836756623476)))) (node (node (node (lf 10000375941) (lf 17249050873) (lf 1098953083654111240) (lf 10000375941)) (node (lf 10773096719422698307588) (lf 102265520603180) (lf 11409162282) (lf 10773096719422698307588)) (node (lf 516155) (lf 7379562406379015110684) (lf 516155) (lf 516155)) (node (lf 1827023) (lf 9298167921729048674362) (lf 1827023) (lf 1827023))) (node (node (lf 9887797121270128132100) (lf 3375405) (lf 9002893890470824935436) (lf 9887797121270128132100)) (node (lf 90068884532266470469812234) (lf 864793393975787578) (lf 103366441533496) (lf 90068884532266470469812234)) (node (lf 44535120453641) (lf 8264979106917989695528) (lf 44535120453641) (lf 44535120453641)) (node (lf 2040039) (lf 9298276022413756923988) (lf 2040039) (lf 2040039))) (node (node (lf 5838675991) (lf 3342673) (lf 9002956945263654748180) (lf 5838675991)) (node (lf 16308986035) (lf 1135024766928781398) (lf 115462277578826) (lf 16308986035)) (node (lf 44535523156041) (lf 1135009369000722476) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443662515) (lf 1004411579695415334) (lf 16443662515) (lf 16443662515))) (node (node (lf 86322065875085) (lf 878294296514854936) (lf 828753594659766310) (lf 86322065875085)) (node (lf 11511308769138242404392) (lf 864774696439644184) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1108007568553951430) (lf 8265006131814288850990) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8255332443) (lf 14966882372) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 11208351879) (lf 3293443) (lf 8117513223126915891208) (lf 11208351879)) (node (lf 56628540137479) (lf 117660831105068) (lf 101160438923312) (lf 56628540137479)) (node (lf 106115557171361) (lf 1008892084881031196) (lf 106115557171361) (lf 106115557171361)) (node (lf 942187) (lf 9298086860234290741312) (lf 942187) (lf 942187))) (node (node (lf 9597722761) (lf 3359031) (lf 8707854071681992327180) (lf 9597722761)) (node (lf 59927477723179) (lf 900825489529700416) (lf 7453367414664683094076) (lf 59927477723179)) (node (lf 99739700883462732043010058) (lf 927833887450169384) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8255266891) (lf 105012756086796) (lf 8255266891) (lf 8255266891))) (node (node (lf 31337759285257) (lf 3539291) (lf 7453250307880231714852) (lf 31337759285257)) (node (lf 12685090965) (lf 702645109854011416) (lf 1099008059235991632) (lf 12685090965)) (node (lf 102158438020456222074355730) (lf 1117002666804314156) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136905641320661) (lf 1062954526829281322) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 221199) (lf 1008913529116033048) (lf 846767994779959334) (lf 221199)) (node (lf 16711622825) (lf 8265123213309972791320) (lf 16711622825) (lf 16711622825)) (node (lf 8191345281055680184474) (lf 8043708253324154880046) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366109) (lf 655423) (lf 68727329366109) (lf 68727329366109))))) (node (node (node (node (lf 1106053) (lf 1056887) (lf 1099008066416705644) (lf 1106053)) (node (lf 2214830105) (lf 981891931620196380) (lf 909820588183650346) (lf 2214830105)) (node (lf 9224227824150619963546) (lf 85767007600668) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725987057693) (lf 864791189114060854) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 92919001325701) (lf 3424537) (lf 7305676342096147333132) (lf 92919001325701)) (node (lf 26940786663433) (lf 107214061273134) (lf 1062958370958917680) (lf 26940786663433)) (node (lf 97926090784102505085681668) (lf 963862685005742120) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693637) (lf 7822347338732888768584) (lf 7315693637) (lf 7315693637))) (node (node (lf 14161191059) (lf 3506497) (lf 1062930883168043028) (lf 14161191059)) (node (lf 61026049810447) (lf 954873085252239432) (lf 111063828348996) (lf 61026049810447)) (node (lf 51132727140421) (lf 864786790262095916) (lf 51132727140421) (lf 51132727140421)) (node (lf 13429788191944442740780) (lf 122605479002132) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 6107144219) (lf 3277173) (lf 7305757420083579682852) (lf 6107144219)) (node (lf 93696104730989123407855654) (lf 900803493190008856) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51132995510293) (lf 1117010363385823276) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130791) (lf 1004413779524010034) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 2483101701) (lf 2023647) (lf 7231889363602151653384) (lf 2483101701)) (node (lf 1335331) (lf 900827139132686376) (lf 8707709972986590625834) (lf 1335331)) (node (lf 106115557187741) (lf 9150368772665060474908) (lf 106115557187741) (lf 106115557187741)) (node (lf 9298167940976811344028) (lf 9150449853951027707962) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 10403029131) (lf 3260709) (lf 7305757406889440149516) (lf 10403029131)) (node (lf 12416524425) (lf 878304194132918326) (lf 6936804531906789441586) (lf 12416524425)) (node (lf 98531217785703672605851654) (lf 7084369471799921393704) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798663) (lf 1135024762163740748) (lf 7986798663) (lf 7986798663))) (node (node (lf 10537312403) (lf 3195211) (lf 9002893894868871446548) (lf 10537312403)) (node (lf 1369129474381430828) (lf 981897981551394894) (lf 9003002007648207601732) (lf 1369129474381430828)) (node (lf 61028331806735) (lf 963870381587218476) (lf 61028331806735) (lf 61028331806735)) (node (lf 17181819116) (lf 1004400584444756004) (lf 17181819116) (lf 17181819116))) (node (node (lf 18143888187405) (lf 3506557) (lf 11006509092) (lf 18143888187405)) (node (lf 1515577) (lf 7895990173451506008088) (lf 1515577) (lf 1515577)) (node (lf 9003002017000365523092) (lf 837765193303277614) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693423836756607032) (lf 14966784056) (lf 1693423836756607032) (lf 1693423836756607032)))) (node (node (node (lf 13221666949) (lf 2105593) (lf 103363220307976) (lf 13221666949)) (node (lf 10773348923200854310916) (lf 105557613084716) (lf 120957688315946) (lf 10773348923200854310916)) (node (lf 1564859) (lf 7896071240443822080028) (lf 1564859) (lf 1564859)) (node (lf 12987084341976450695200) (lf 8265042170506912530496) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 85771370446980) (lf 3359023) (lf 111060070252556) (lf 85771370446980)) (node (lf 1053944579064422562) (lf 107214866579514) (lf 8707746009480191049784) (lf 1053944579064422562)) (node (lf 1477224663142137864) (lf 7600923341861002149928) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1876169) (lf 1564767) (lf 1876169) (lf 1876169))) (node (node (lf 10268893319) (lf 3293523) (lf 9003001981259928535060) (lf 10268893319)) (node (lf 8929061901273685835922) (lf 1135026965952036954) (lf 129755928952906) (lf 8929061901273685835922)) (node (lf 1513254010252525640) (lf 954868679756480556) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16846315699) (lf 14966636582) (lf 16846315699) (lf 16846315699))) (node (node (lf 103914386137229) (lf 878297595049787416) (lf 909818389160394790) (lf 103914386137229)) (node (lf 12416639145) (lf 9298023787849274884120) (lf 12416639145) (lf 12416639145)) (node (lf 9076798001593970114710) (lf 7600959373956556062766) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 13289119814) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13356032135) (lf 3178761) (lf 8707529812508821061644) (lf 13356032135)) (node (lf 88859811120682653817520134) (lf 123156241842220) (lf 1098979471933243440) (lf 88859811120682653817520134)) (node (lf 9445602264933595545760) (lf 8265096193911231774748) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1990885) (lf 9298113881832055013440) (lf 1990885) (lf 1990885))) (node (node (lf 9530605704) (lf 3178809) (lf 7748371182666264117268) (lf 9530605704)) (node (lf 59926672416805) (lf 927847087293972544) (lf 8707755018878469062716) (lf 59926672416805)) (node (lf 129207314768011) (lf 1008898681950797864) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040960235) (lf 860290892316508172) (lf 16040960235) (lf 16040960235))) (node (node (lf 10330428896601853558792) (lf 3440993) (lf 828752495148138532) (lf 10330428896601853558792)) (node (lf 16443187349) (lf 9297861658262689251352) (lf 8707854110164899299410) (lf 16443187349)) (node (lf 133605361361107) (lf 117653516156972) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104933028069) (lf 122607894986800) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1319067) (lf 756694358065217564) (lf 7748515307749944885286) (lf 1319067)) (node (lf 1531963) (lf 6420223628153316507676) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 8043735274921919152174) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419804) (lf 134153237332048) (lf 114852675792889672658419804) (lf 114852675792889672658419804))))) (node (node (node (node (lf 1597573) (lf 974959) (lf 7231790284410349322248) (lf 1597573)) (node (lf 6509830169) (lf 1135014318951071772) (lf 1062942977795948586) (lf 6509830169)) (node (lf 35738222026781) (lf 981870486713892892) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718491165) (lf 9298023804341949300790) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 13490266249) (lf 3391773) (lf 8707628891700623392780) (lf 13490266249)) (node (lf 31338833158153) (lf 954870335063883822) (lf 1062960569982206000) (lf 31338833158153)) (node (lf 1026930679425286276) (lf 1134999473395957800) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6778560549) (lf 8265096218100487585864) (lf 6778560549) (lf 6778560549))) (node (node (lf 14161240211) (lf 3195205) (lf 6936804515414115024916) (lf 14161240211)) (node (lf 96218744414351) (lf 1117002669690388552) (lf 945863679390908484) (lf 96218744414351)) (node (lf 51132727140365) (lf 954858784151683116) (lf 51132727140365) (lf 51132727140365)) (node (lf 1957999) (lf 1004411578487455764) (lf 1957999) (lf 1957999))) (node (node (lf 10537361555) (lf 3375481) (lf 8707709969688055742500) (lf 10537361555)) (node (lf 101717107957927) (lf 963853888912719896) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330785989) (lf 1135026961187029036) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577880247) (lf 990896933328093234) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4630618117) (lf 9445859000902036996286) (lf 828737101985349640) (lf 4630618117)) (node (lf 417827) (lf 1008913530189774888) (lf 8707746001783609655338) (lf 417827)) (node (lf 139100906021021) (lf 819740899189112860) (lf 139100906021021) (lf 139100906021021)) (node (lf 1826911) (lf 9298059835337991585850) (lf 1826911) (lf 1826911))) (node (node (lf 13624270987) (lf 3211559) (lf 103363488743436) (lf 13624270987)) (node (lf 25841543503883) (lf 927848737836482614) (lf 107764085456946) (lf 25841543503883)) (node (lf 8486466157489772093634) (lf 9150404808059149271080) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2023655) (lf 1117015860944044108) (lf 2023655) (lf 2023655))) (node (node (lf 117108525703317) (lf 3342667) (lf 111060607123476) (lf 117108525703317)) (node (lf 11289668611578869858322) (lf 963886881576763476) (lf 115462009143366) (lf 11289668611578869858322)) (node (lf 100949364644900102929465358) (lf 1135007169977434156) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679251) (lf 1004413778584485924) (lf 7852679251) (lf 7852679251))) (node (node (lf 51131384569877) (lf 3408255) (lf 120957285662756) (lf 51131384569877)) (node (lf 31339772715033) (lf 6863008534118911098904) (lf 31339772715033) (lf 31339772715033)) (node (lf 47834326425623) (lf 9150422825756193669166) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114361) (lf 882810542942093372) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 4764803079) (lf 2105537) (lf 7748515291257270468616) (lf 4764803079)) (node (lf 1368103) (lf 10939367468) (lf 9003001993354556440618) (lf 1368103)) (node (lf 35738222010417) (lf 9298023790048298139676) (lf 35738222010417) (lf 35738222010417)) (node (lf 123709958095008) (lf 954868679756578880) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 5301985295) (lf 3522863) (lf 945832893065330700) (lf 5301985295)) (node (lf 26941055131685) (lf 954870335869190202) (lf 111063023042616) (lf 26941055131685)) (node (lf 13490495625) (lf 8265006128515753967656) (lf 13490495625) (lf 13490495625)) (node (lf 1646761) (lf 860288693024784392) (lf 1646761) (lf 1646761))) (node (node (lf 14429642899) (lf 3408215) (lf 7231871364596804927524) (lf 14429642899)) (node (lf 16443187379) (lf 1135030264486920288) (lf 14093533264) (lf 16443187379)) (node (lf 47834460741651) (lf 1116998268757737516) (lf 47834460741651) (lf 47834460741651)) (node (lf 68727597867109) (lf 860288695306485802) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 6936696433977169445004) (lf 900827138058944536) (lf 1098969576328527910) (lf 6936696433977169445004)) (node (lf 136902151184567) (lf 8265042148516679974936) (lf 136902151184567) (lf 136902151184567)) (node (lf 67626072694859) (lf 9298059828740921819182) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846315707) (lf 945866985240674378) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 40134926082057) (lf 3178765) (lf 6936714439023520940044) (lf 40134926082057)) (node (lf 127005875314855) (lf 136352529055788) (lf 103359462211632) (lf 127005875314855)) (node (lf 565315) (lf 8265105201110486532124) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 8265123235300205346880) (lf 1990887) (lf 1990887))) (node (node (lf 1204243) (lf 3391803) (lf 6789149498030877360148) (lf 1204243)) (node (lf 33538124849165) (lf 963877535526600768) (lf 8707773033276978577468) (lf 33538124849165)) (node (lf 1053962173196812426) (lf 8265069178910537269288) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943819) (lf 945860934504169484) (lf 16040943819) (lf 16040943819))) (node (node (lf 101715094462601) (lf 3539297) (lf 909817289648767012) (lf 101715094462601)) (node (lf 16443023509) (lf 6862945483724127797272) (lf 134156257230956) (lf 16443023509)) (node (lf 8929206034056162730178) (lf 138546787221548) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104664461525) (lf 122608834625584) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1826977) (lf 783715955829489692) (lf 8707773021182350671910) (lf 1826977)) (node (lf 67624059232299) (lf 7379454319987958022172) (lf 67624059232299) (lf 67624059232299)) (node (lf 53332555816989) (lf 8043744282121173909550) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792886373586534460) (lf 1062964973599031378) (lf 114852675792886373586534460) (lf 114852675792886373586534460))))) (node (node (node (node (lf 1597575) (lf 2105583) (lf 738665108900970504) (lf 1597575)) (node (lf 12953329821) (lf 107213658357800) (lf 7453313361573549899818) (lf 12953329821)) (node (lf 68723570860061) (lf 6715398554930970476572) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510733455517) (lf 1008906378532192310) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 1006739467) (lf 3359007) (lf 909804095509233676) (lf 1006739467)) (node (lf 92919941079177) (lf 981891932828155950) (lf 129749620490288) (lf 92919941079177)) (node (lf 47834058006599) (lf 7379481348182792060968) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876133) (lf 1008919572671742028) (lf 1876133) (lf 1876133))) (node (node (lf 15944596496389) (lf 3342661) (lf 9002839851673342902292) (lf 15944596496389)) (node (lf 1071961176664260750) (lf 119859854393420) (lf 1098986069003206724) (lf 1071961176664260750)) (node (lf 59928551661581) (lf 1116988373152940076) (lf 59928551661581) (lf 59928551661581)) (node (lf 1958095) (lf 12819005460) (lf 1958095) (lf 1958095))) (node (node (lf 12550627475) (lf 3506553) (lf 107763145932836) (lf 12550627475)) (node (lf 135802102669463) (lf 1134990677302935576) (lf 135802102669463) (lf 135802102669463)) (node (lf 134705007206597) (lf 6863008546213539004462) (lf 134705007206597) (lf 134705007206597)) (node (lf 9150697582724241866934) (lf 882810542673657912) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 9463472261) (lf 8658067521) (lf 909801896485978120) (lf 9463472261)) (node (lf 1466531) (lf 95668450738220) (lf 909820588586516522) (lf 1466531)) (node (lf 16980091037) (lf 7379535384781250838556) (lf 16980091037) (lf 16980091037)) (node (lf 778319) (lf 1135009369000869946) (lf 778319) (lf 778319))) (node (node (lf 1155085) (lf 3162411) (lf 882782498147827724) (lf 1155085)) (node (lf 32438747488267) (lf 1008913531129298998) (lf 7231970454783723536440) (lf 32438747488267)) (node (lf 8486466157489704943750) (lf 837761894768394280) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911015) (lf 9298167932724164952142) (lf 16040911015) (lf 16040911015))) (node (node (lf 14295474325) (lf 3440975) (lf 9932767252) (lf 14295474325)) (node (lf 12550856883) (lf 1135023667417153620) (lf 134153707094086) (lf 12550856883)) (node (lf 999912930287337614) (lf 954865381221548076) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7718199347) (lf 1062972118612672548) (lf 7718199347) (lf 7718199347))) (node (node (lf 85837127663781805736280084) (lf 107212584542232) (lf 765703199339659302) (lf 85837127663781805736280084)) (node (lf 66524816023593) (lf 9150404799263056248856) (lf 66524816023593) (lf 66524816023593)) (node (lf 12618104422856248573974) (lf 7600923345159537033262) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615731) (lf 14966816828) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 9597689991) (lf 3219847) (lf 909801896888844296) (lf 9597689991)) (node (lf 56628540153895) (lf 113262784528428) (lf 846777889042399280) (lf 56628540153895)) (node (lf 96718788228421268288241712) (lf 927827290380402716) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 876645) (lf 1135012667535753280) (lf 876645) (lf 876645))) (node (node (lf 1695887) (lf 3227955) (lf 115458116829196) (lf 1695887)) (node (lf 33538124898341) (lf 1008913531397734458) (lf 120958627840056) (lf 33538124898341)) (node (lf 58829174317131) (lf 7600959370658021179432) (lf 58829174317131) (lf 58829174317131)) (node (lf 7315742795) (lf 1098983321566609416) (lf 7315742795) (lf 7315742795))) (node (node (lf 7896026202252887867526) (lf 3391835) (lf 6789167521225479897124) (lf 7896026202252887867526)) (node (lf 12013838485) (lf 702645107706527768) (lf 15838576720) (lf 12013838485)) (node (lf 50033618214931) (lf 954873077803057196) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936103172250681444) (lf 105014769614890) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 270363) (lf 954870333587488792) (lf 101166210285606) (lf 270363)) (node (lf 12953526441) (lf 1116976278525280280) (lf 12953526441) (lf 12953526441)) (node (lf 104576584825607806998102042) (lf 1008901980485681198) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9298289549712696230074) (lf 1062960575552520266) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 79791760605869319544422404) (lf 3326221) (lf 738667310071709708) (lf 79791760605869319544422404)) (node (lf 8486285992611741450374) (lf 878301994572759086) (lf 909834881834975280) (lf 8486285992611741450374)) (node (lf 1614019) (lf 783718697226567720) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 9298167925027583557696) (lf 1925315) (lf 1925315))) (node (node (lf 5570207763) (lf 3522875) (lf 9002758786880050085908) (lf 5570207763)) (node (lf 90673421238059478307651596) (lf 1008913531800387648) (lf 120958896275516) (lf 90673421238059478307651596)) (node (lf 59928820162635) (lf 8265096200508301541416) (lf 59928820162635) (lf 59928820162635)) (node (lf 9224444023324234301610) (lf 990896930777956364) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 720660063086346376) (lf 3391851) (lf 1098968476816900132) (lf 720660063086346376)) (node (lf 1098979476094877844) (lf 7600815246673852039192) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1744981) (lf 1117005965339246636) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 1826864) (lf 2023543) (lf 2023543))) (node (node (lf 1826971) (lf 878304192388087836) (lf 115459861659686) (lf 1826971)) (node (lf 94905178124558541550600218) (lf 8264898035527627112476) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605901) (lf 9298140893534214635566) (lf 68725718605901) (lf 68725718605901)) (node (lf 139104664527069) (lf 14967079004) (lf 139104664527069) (lf 139104664527069)))))))
set_option maxRecDepth 524288 in
private def p40501 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25a448e494d83de07e40c2488592d22212126c695046225344a48989134622bc4c6824d28d30f0c3b05467923e221e4828886a8cb014412a442f8d8a10baa31c6990d761f32a30c44d10b208b4237545f90b208b4238545d81ba03c2a2dc43d28b321342385457907e1182a2ac22908e1514e23b85110d1e1242a28c68d0fd21c32a27c6910dc208d405093f7058a51369de88a8a8971f344238836a85b08aca1647b98f661ee441b48db81560b1207ac9a311b503be07a81f301dd455e14a828f22ad061e8b9828b2395060e0c181f1030d512608c857c872311241c8407b8062124403d886990d2245aa23c69f04a950062229400a88b00c42485443872e10baa20d3190a3e4362a1fc69f287b012412a44f3816613caa1dc64502ae00ac0cb820aa873241c467c9b5119d50de4b694359356225a3e6c7cf0f9a1a22a19c229285b03740795345a2f24744145904084ab08e412a427f847609fa98ec0b309e910be11d842ea19b4a7c2829290a0bf417c98e942d2619417e82f85070a0a436a82fd3450a3e433282ad05520ca141482f5431889a11caa17c18f0bb950b62868505217d150632380e50a8150ae05984f6a8531f542b785e8a0234154832851f2021509e487897392ea25caa05c4490762500610c8464a7fb1f2c0c983fca7f7113c3ed93f98e3620da4c1c771101524b62c980fd024d12c6359805d096121e603e8871915621a64d2887090cb1c84397485d8d161a7c34e9187259608c401e885d049e1a7c8c386992801218617c824e90bb1a74965869925c24fec34d92e3116221a448e8861258e509c95887391152217449688db0d3a4b2c34f869925c211dc8c3803d04621a2c33986710cde19b42488495281621e42bf858727f24b7496b857b0dbe1744275800b01560cf491183ef05a521864588869123a22bc432898f115a21844c1869d259611dc34f9187007a1a6c971869925c21a2c3f482f927fa125438693f90dbe4b5a9fec69b25c61a74965869925c21a2c338866d0a0a4ff428d92d725be4fe427b94030bc21cdc96e54278d3a4b2c34c92e127f61a74965869b08ee4b8c9f7835b223550960d48632a847088c0c25421846222a4126541f8fa620daa0ec1d5019d506e118824ca83307440675417a80a22b2a0ac955136a222a9fcc5930b1a161c88d92df25ba043c9fc53dba7b62462a09c92112294fe6338866f0afe161c9fc54118fce16443b153f7846200d49fb540f8352049aa06c23105be093aa05c47727de125488d8587021e4b72a04c6e105d21c22441c91b10ca220c0935407923250164ca8982a8071fa43b15401a5c20bbc9344879898221e29fec5050a3e4b5c05990a8a7f7144496c53f785f6093a9f9c79d02ba0ea243cd3f325ae02ec0599223215221e417482e125c21a948c34879a7e64b5c9fd891910c221e405990a927fa50029f9d3fd0d164fdc48e886911624fcaa00c09d018d4ff601e869f230d4fde9fb84770d1612542bf858725ba4ff49ffd2d509864b629fec0250cde00842bd85d108ee1a2c335809d003212ec29484e7125a217445493f38d3e1a648c392e104624fcc12753fb88ee1a2c3378025004202cc8548037092a15fc34d92e30b1a161c96f93f9a5ba17842bd53f78d364b8a9fac92d134624529f9c2e305f6488c05890a8a7e305e40ba820aa7df1a4c01d859309294fb6396872b106d4fae2c580ff024d4fa634a824ea7cf1e740ae85caa7cb084c0f6864f113e26d44b553e3824e4f8645793df9312220a9eec8ad27b721844c18708a7b31ec43da8836a7af012c24b53d5828e1e149e9c1710f5a4f464488975133d4f3e38f872ea79b1bd4344802505a54f2e3908320a79311240a2878707264f1e3d688e7136a265a9e2c7d10bd14496320865aa22f120c88b470f8d760a941cd806b05011c2e387865f0e15447e36f85090e19445e37e80bb09e9042e085912506da445a085c37306ca447a084c10b0212082a9ddc2dd27754f0e46d89a3131915063948540a783114c18f53bf82a24ed61e8817c9177191c2a0486d90da22ea493c969124d22fe9da88be9247268c496492190ba2482002c0050006248a9d8c47f27614ef64d188be90bf217c49753bb800a000437082c4a773054c10548f390da23ca9dbc8651299248e1f887390679238643288e090bf217c49148b7916e269446e53b5934626029d9c9a5116d4ec635385a509350c6e229831a926b21a449a48c1916e269446048b5934622d29d7c8df1187265446153ad843a03340ec415782ae056c01553ab82b20554015414d829e05340154471889a11c29d4c7d1033a17a29d3c6990e5d10be037828083d710bc10f847083cf07ac0f387c507fe1fd49d2c8f5136a269a231c44508c54e8e041808b00554e869cf908905f6485a9cfc2ef05da0b5c84b539da0e645f4174915ca73708ec18b82cca73346e48bd82f521014e5e17a82db245d4e56965858125b94e4e10d815103094e460cc819d09ed4e3e410881f0902120c2a2538d890611fc9c692f70a3e4b9a9c6c50d0a0e4baa9c5c23b003e19e4141424b8462092a9c4c23b0cee0d2c1415387963e154c58e53859046206c0cd840ca707019c035820aa703012c24d537f85fa0bcc1739088a6fb0b9c17982f922b94dce9be90e30a3a4dca9bec51f0a3643829bdc21908c1) (ReplayFast.packedGroup 6 0x24ea47ac9b511e9239e4da88e6832b26240ca414b9312052a4bec989131d240e4c4890291e326244784945932a2512498c995126123664ca88d8928726944a14669934619a242dc9a310b525264d18948903326f440c497b936e20624bcc9bb1031229e4dc8818914b26cc40c46ed92fe1bb2334c9790cd1228e4be8668913f25ec33441ed914a07b2449c8a703d9222645181ec90d7227c0f64195912606520a5c88902950036435800c90cf219c006486390c6003242dc85b00192186118868d10c1168602785a109350ff622383fc87ff111c1ff45df8c76177a2edc63b0bb516e631e85b88b7b18f42de45c18c7a17022ddc63d0b7516fe31e85be8a7718fc29d45358c7e14d229cc63f0a71139e23d84e689d711ec27544e588f613922b2c47d0ac9539e31c864e8c9718e4325464d8c721932a67c47f299d4f1632193c4a9870864a6154bd854252f2877c44f21dd52a623f94a88cb7190432d5481889a5202239c22d08e5522611d9488a70311fc9c054738c8a51caa49c23d292546d622791b4a91f1214a47547b87c251eaa21c6c5288553964229400a8db1baca36545d84525172279c48309e551263a89448a857120ca1553ef88ee4fba9fbc69127ed4ff622393fca63b120c98e44b188f212c29ebc47f27ad50a63219428a797114c9e553a98c424ea218ec453063915163238544859b08f416642d1847a0b42167c23d059d126623f8498892f11fc24b45e58c86179224dc47f093513e624184f889e3120c278453f8c8e14fa29ec6470a79150e3238542874f11441d343ab88a20eaa1d6c451075915de24285768823113c208440b889e102a204c44f08110a0611d828084fb08ec13e428384760a0a169c23d05a54e6e05a939a8afb12142be4579890a15e213dc23b04f512f624084bc8b9f19142e745cd8c8a17322e5c6450b950e9622883a4875311441d441eb889e07aa1a7c23f069d0b5611e82d4897f120425f44bb890212ea25bc481096d12e624084b889eb120c27a44f7890613da2bdc4850af5171e32285c68b9319142e4446d889a11b2237c44d08dd11ae226846a8bdb190c2f645e98c8617a22f3c6430bcd17ae32185eaa723120c9c846578c82195a32ac6410ca919663208658a9971204a6554e387ba5312a48c6a52879521e2429486a17708f485d46878d0e5242a2dc21f28b54f9e32293e6a7e711449f9470f84761c3a9d8c04f2761538607994df80ce09fa44bc6390c9e25b44d58897088e06349f281c101a202fc07554dd82da536e4b7888f933a223a18fc27b05021afc18f48a1914207b245ec99d1179256e4ba895a91d3267447454d9844603caa6bc76129ab124c48e8990a1ff03f470a50f9a1f243faa69c21f08e153464428990a99f1a8c24d54cd8e221c4c34453c5834a4f12a65c06f0d8a12fa071c0e301c200aa249c4770925532600b867104a9531e33c801f04fd5316228879302a20ea2a61c639108a193aa60c8450c1204845dc9437297543ee87d858b0b0e44a287dd1430b264c825ddd0fb17762dec1d98cb097770ef45dd51ef8fa2188440550fb978a38341db8ccaa1f343e487d859323dd43e62c5858721f152fe22980dd279552f611c86bb288e003c14054bb8422105ca5cc18d037d52de0d280d9041552d6420863d295a154c4ae895f136a26ac4b589570c9e07842de54b38d321b6aa58c8410c122ee410994af92ee06fc44ec9131139526e10c949aa95b064c3e585530bb552ae04a919d844605f2877c7d3081543b6877919d21da16148d046538c72194aa54c0450931529e35d86daa94b1c7438d8688a94711440a883a4a943084c30486391082193c3d3949f92de266e4ce899a977318e410986090c9d2dd65dc949f16f20ed45ba549f87820eec6574bb987860ee41df8bb8a8cf519c4e383c11459519e1e183bf13a9519634487cd27f148063549464a3e7453c997858926e1385623b803b024a519c2494bbf9c2a2efa721c48508fe16b2621ce4318aa310c20a8c1aa1ff43fc900858923e5527651c8b03077a27a2a4dc639108a193ca4cd42708c5525e0c785530bb15256581841715c1524e24186fd0d11390e7218d57082e3512a48c679003e0a02206c44f0819385670a83bd076632da70accd9076e38525dfcbbf17060ec45e65483a906086c0fc81daa91f043c2bd548da90a5222a45d1b30b02467aa44c0630501521e32186450aed521636186bf106d0cee11b833aa907086c0be4e43883610847174c7198e2390c20b8e6ca0e70bcc17e9072a36b1f4c20650efa36a43bc2c090f2a36b163c2c491b4a7f321249fc5481909a11ba5ddcbbb07622f12a3fc6a504a921ce4b48872a62b0eac0a881590135432e86590d50a564372985d30b262a14ac98f547d84761aec13e547b889a089421d846e881f113c2075479889e1f4c207537f8336077285dc6fd01760b4a190c4530641425e226821f08d54226844909721160b7485d5097a6fe0b6484b5089a112426c17390a4a72f0bc49cb5477846a028416047278e4e1c94344448f88ee123a873c23501420b1a32dc8550cb511ce42c8472a1a34344a3b90c30a0a439aa3bd0d128ee140c86254778a12434686990d10a3642f2a3ac5170a261404988547382a6172aa38c50b0a0e4cb2a37c03728d551b611a80ab058d51ae3478494923b)) (q (ReplayFast.packedGroup 6 0x50e418848cd919a38f271ac2d1016a02c407848c7843a2124aa894e90e5e1b5c36586d1104e1c6c4638e35086e066c8da9479101208fc3a382d1004a1a2271ace451c82152c71a5479886e51e2466ce450a923902463d4e9043a2124aa886d72b92572ca2d95cd064a1cbc38d87170da20fbc16782b5082a231c9049217119a4f5c28a851103aa4a12ae6ce7d1ca2152c73255c99c0237542a58dea918f231cae455cb9b32359c2a58d7eab930c9415a8311119e241c75b890d8432540a466d3a101de0ab49ce48c781ae3a82408c2b5082a0bfc46388cd119e2434188881108c556b6ad681c0825b04b409d802aab8f15a42e555b58e5256d242cc8590cb1571637d82d2ab871f0c3fa55c18c1e182c6344971928225c2adfc607042e56eaadec15d0b9956eea73946b0fe556e6476881883cf0ad40f3546f907a51baadbc0e30641179e24284830bcd56d60728320ab67066c0ed55b18f160e422a0c541217652d20ddd4ef0375553eaa7893eab5f068410555ad913623f2a93c18d0f8a549c0e055ab911e2222ad4c18f0bb5569e0fd85eaab4b15a49f354b581ca52d232bc2210cad568e110865aab43012ca675571889e55c2acfd46b29cd56760fd80f2ab37223c4858464ab331bf445d55978456196aa7ec21929f956560d3840ca19b4334940559392b225baac8c1210379563e4af896cab1b118c0e0889b121d562eaa48492ab1302c4ac3c71b05a156164aa896b0ca5515642b9454a9d3212ca74543b819a50eaaadc18d2ab5560e0cb8199005556060cf820aaaff054c2e6555b883e556aabec14502e151661149458927b257c49e5479833651e2abdc70d10fe261aabcc2b5241155de3ca8836aaeb1374ab9c7190a6d55c63eb840d2adf1d2c41b556d843e55ae42b8470aad31c641885567921e25cc329556584360612ab1c85b1152093aab0c18d082e0702aafc60f107a1942aaec18d2ab71f141ff55598dea0b3aaa8c0dd2aa203ca848c2ed21214ee632293b8aaaf20fcaaac4630fea554e4bf8908925724142ed4133925625c2094c133025200aaaa8c2a72795553e4ac85beaa9b194ca6d8170aa970c6c190872505a55526459891eaa8f122426e930caa8b024c11195312a8708040be55418f9613742ee553f88c253ac0b8553da7560eaaa9dc0d70a7154e63ee85ecaa6f04840b655358bda17ac2b48634aa67127c3c581490b7d54c6049952f844603aaa96c1510751428683f909105ae4282a95c0db01e554a607780f10116036424b84f520bd549e3fa89b1913a26c2a92c2fb2121547e0c987cb07fd4eb610d8095275a547aa91c51705fd54860c985dcaa3f05340bf551d82a20eaaa8dc09529b15466031827eaa2f037c2a1951589aa03caa89c83d0c161c14a37d46f0ca1544635d827eaa1f088489254978e3e037c9d394970a8554360ce85eaaa171b1425e40ed83f603b2a84c8010b61541e17d93f7282e1c320f3c7c50fea079c4d388cf0621541606e93c0a9d3189ca745503908a118aa80d437038153fe06e94b6a9fb211423194fba84e1942a7cc18d038153de01f94f58166033aa79c89b038153c642d8914a9df50d444654ed84564492a75c891121d53a61108658a9af063c3e185530bb552de39093c0a96b1ca49e054ad8e320c4aa4ec6bb2911525e35c86daa91b4edc48d54718a0e466aa37c7f528d725fc4b64473889a11caa33c21f2861017e02f80610415518e433889ea8af0894a18544f83da25e2a22c71f0a8550be34994d6a8231f0c4c4517fa2e61a4c8bf540d8c1e539aa05c72106394fe647f8976a7d325fc3fb53e5817e03ba9e6c7f30d1a1fd244bc213112d4f2631c93e4863f08ec18f537b8f0a52d298ac4512629455e11d948c80f711dc03d50738c76525a0c3d157030d193e420864e977f08f49e64b758d1a50424dec3bb279126ee32194b6937318eca5649b78a1a51c24dac51f28dd1f3e3e793f89367519ca4e49ab85f241ca4d4cb75177d269611d946293471114a2b499d88ee51aa4cac2fb289d263e23b944491b71bac46d498b90ae1cba4c4c63b285d260e01c93e892eb1a54a064969908a502a496c03b125925964238982866f08dc19b42478462091a232c44508c90c462258310858708d416142c7846a0b1a162c235058913b623d84ec8ca318e4328439388920e4a137c23304dd09ae119826a84db08cc1364269846609a2189c44b062513a623d84e8872b11241ca438f88920e3a18ac44b062909261188248858308d4160424f8462093a19ec23706790ce611b8338922711149bd4461888a118222fc44508bd1176222845c892311dc248448d88ee123224ac4770929158e23e8562895f11e425744b388f212ca2b0c47d0ac1159e23e85668bb318ec2ec45dd8c76177229bc63f0a6d224e48988929223244c48848ff922623fa476c91311d9235e48988d683db25d40f6489b92ea226a482c97512c922464ba8890801b241400648b3920a22ca43fc90510fd21d6482887491cb2414472486792d2219a43ec96910f9253e4b4894e9283262c4a0492b931624aa46ac98b11a923364c588cc92a726744a94959933a2562494c99d12511bb64d586ec92ff26ac4d4495f9356257a49cc9ab127123de4d588f6919326ac46448a5936a2292435c9b510d525764da895c92ab26d44aa493b936a) (q (ReplayFast.packedGroup 6 0x1e276fc58b0e6e500a03fd6850cfa0d541ad807f1de23e7c7db8ffb1eb60b7c7fd8f5b1f6e3d34229844d1eea0f2e18184571a1d01fe1aa8f4d007a01fc4c988b328360cae14382891ed901fe77d835b06aa5a1433e810d06c65914198823f00fe0f2c76f8ffb06563d948058fbcac9b0ed41e08ba0a0171e8401e86830cde19dc7a6823312ea0b7c45488b1277a247424984c11efa0c0c80588db1f421b6c05993a2a0173d34229844d08ae0c0cb26813d1b810cae01e8f4d2d323f0c7b5828905be506c45688d91f0a115c181832a9ff7113c22996749dbf59141b183cb2d0a1cc43b090068797401c2c38ff080ff011c01e835b06aa5a143378677021a0d8cb228edf283601fc45788f12d465a942bf8ffb0b0e16347dc8ff503a205040b083cb08ae3dea7fdd6a50afe00f476f941b115e23c40238ffb1f86160480581d1028205841e584571f095a9601e8edf283622c448e88231062124c3dd96a4ad470d54b42873106625a64b5187609dbf3d34144828b1dad01fe3d0803d08a20d54b42866f0cee0d8c12096451e9a095c226941b116221cc48e96a509265a8c76f805500fe058415889a8ad4b3d3412b824109820ac436d4edf9db6161c76f56a386aa591419896990b0e3e9ab50c5870ec10cb616b830306595a7e22784530dea59d2b4ec2ef05c63d42466c32511993bce77196731de5217e42f84e8a23f1f9c88f569b8fda447ab4ccfb506c63e1ab4bd41b2a9212427a6cf4d03ea1144229947d040e0a9c0795695839e033ab49ce0d07763942b48c0ff089e1144b22834f0e8e3fea43cc87928355a3e018849310d201f2b46c3bb07823492b45c6750e295a264748888ad0f0e0c1bd9685889e1144086834ead07051cae59681a7a205b2b3fc7eb0ec559f6379931cacf71a843ff877cacf3164c87f5677ab16506ab3ac0b105a959ce22784532ce31bf405d82d4acdf256c4bc566d91520922b35c6eb09d159a65ef9667acce3882a10c85b2841599e1d983bb1cb9599609e817eacc718fc06b81ecacc3219c458565f8d8a01bc141565d8de650aaa0bc82b10461f8440387630d4615fc24d511f8d22093ca0b911eacb71784a15565980ca12f2b2bc0ab0dd613aab2ac80503aa1102b29c1a9088159460d4964f8fc21102b24c6a72c9159362288453089a36841dd8ba4ac9710fc60556498b3e4e02b23c83b13795916227845102321d441a75643808a125ab0fc6992c3d59060008003058e4ebc19e48d791ae2062b1fc44f08a611345e18ba5056a2e32b1ec44f08a658aab1dcd57076634d2b1cc44f08a65562b1bc2d907e2351ab1ac73901fa58c419d88e301ea22144c6812507821d82b18c3b5076658c2b19c73901fa58cc19d88e301ea22144c69469a8d20492b19c3b7077258c609294d10ec158be05080c8ac5b0fc437090e6ac5702c41665629840607d4a5480990309589e01c812527c34f84a0d54a98d3a080c0fa94a8ac4b1d84b11c97d115d5886022961f89ae125aa54c4992952013c0be54a98d3a52a2a47c745291d58761f4813d0301586e228845300c609eab0cc4470f8a2292b0bc8e7120d58564888818ac2708f411d831cac23154c26e85f9269155be3a7956eac1f1f143fa560d8072091ab05c8550ca955ce06b9572ac13147c89456078f0a051c2df560592e6241432881df0bb9580e112846a90e301fc438941aac03069c3ee85e88ee3211c3b887baab7720f4add55ff81b2036c01555fd8332065cafdc089010200aaafcc18d0f8a0ff2afbc5f309ba15249a1551f8f1605241c9431f884e0ad4aae431b8452113406e945d2a3e4f0418d881f08e250c421c83df063d57d630781c0abe7051caf8c7850b7957be45988a2abdb0cc43aa8380abd71a5c24955e987c6214ca1855ad831a107cad65527883e549aaf3c5f51d6556b6ad6955caa3f5174058951e91db194caed88ed12ed57969d5802b06820ea2af1c345081957860ab85ccabbf084c0c785f72a035404a7355dd90ae50c2ad8c3bb2b61576e1dd81450f0e0e4a9b9d37321320bbc83a537385f60bd48b750d1a1560bb48c449b7a1a226dc9b9930eab531f0cad455d983c216f2aebd0bb047a17b405c81a105a619fc0155399a7325756aea82fb05de428aaead2a705da438aae9c15d0b9d2dbe2fa8b6eaba31f0ca3755cf842e05c2ae5c7850f5157260a281471a5d56c60a2954c822f045c089820a98f7182c30685f318f556662b485c6aad354b40a8835b030155364209523842e5532a8fc85728aa10b416986f510c9540e21d9458863f0f3418f9439801e00640674ebd889e066c1054ea18c361962748c19b081d391640d87d70fb64e9c3444e41826e05fa5a8c21f07be5202391c2d10e465662591d17121360b849044b17829256c2468c415056a547a466c2b5082a1f2c0c9950307fe23dc48448c981622042463c09701e5204637a82d08ae753a4424821d1022191c38f80df0e5e03c4079854311761c4436b86cb0196020c24084bd28564ea42b993a316a22c5c2a68b229023516c10e955129d2231c38087111c6a51e44668e41102239f46cc8e011d7a105419282b501ae4824ab4880511a248544649522902315242a68deb1cca35fc74883250432025c07780f3017e03444084e419d6e3a846f08e5d1aea086438c80d7056a105419295031c7b) (ReplayFast.packedGroup 6 0x1ce478889832836382412e825f04b236cc15d82bd28c53c4639c80fd115222c445780f5110a24744be833b067a24b409284950ec61d841c3838d07f2083c30b883b03821eb44cd88989e1b0afc16b8f0c857f38247a6844f08a634fc68b8333057e3d82766cf1d1d9a3c447a68e09070e0da47894ecd8d2e00f47a6844f089a3b347af80fd1c120e1c1b48fb3100211040d481d5024e3ec49ef8503123612527b0c697007a11dc119825904c25082704c44f08a2114c7048da5056a34b27afc697007a3d34227844d1f322004220836903aa3e1c7cb82890a0630cca0d4ecd8d2e00f41718ecc9eb7125448f88b3049d3c7678e8697007a3e3478c80fd1eb63f7c171824f1162247424a85111fa53d6e34b803d1e9a113c226880108820da40d48f5b1f413c7678e86a11f323d3422884531f060c0c6d28369070e3eca7adc12705124f82350c8010d413c7634b803d05c63d6c7888f5d115222c44a4891d092a146c79181d5100618cc2e885e11e3a3d660838f589ebb1a5c01e824e9eb70b8c34b803d06d2093c45488b11292247424a851b1eb63d3422884531f2e3ec41c38da506063e027adc1d5100618cc2e885e11fe203fc7c98f598e7e1592160c2c11f793c06b3189789de73d34a0d82871ee10b061608efa9dc70fc47798ee301fa11dc2288453089a06dc20f84171dfe3ccc78087ff1c2e372c19a8ed29e67141436f870c9da73d34119844f08a6098c13088a310b61b7404e82d48e130b7c17c8ee32c723c02160cf3b00f20b047e242c3870e0f22160cf93007a1a5c77388ad280a22a407a93bd1e660b0416f963d1e150b061608f0b2ce65a7c7fd8f191e4a1b74282870885830fc476982c30582199c005833c9da73b4c7a646a18d423d0637987149e6700f434b8ee7115203d49de8f4d01fa3bb416f83f1067a199c78ac2c31de30c0c7be4eedac7a3d92773cf4d2836093c14382df2c7a3d42769c3031e193b361278505186722c448e8494920324444d04873867a239445143fd88560cf407a890086133d3422183070612513a052c233014a016400643cb889e11442268e071c16109461942b784d6199419d407980f23cec15b835f07fa59141ac83531d9a0f2c7cf8f131f4e3e7476f8991123a4fbc2888fa487973b341ac82b706c20d7c1fe964507963bc47db963d10e63d6a1e5ced31dc23c54b1e8f0b07963c32769c8230e0220ac4048ed31df61134b1e8ee71eb23d443f4845705e63562773c0ff0e6e164c01d8f4d08a6113476c8f7105ba0c0c77396311a1d3b9e22884531a153b661e58f7c9da73bdc7dc963d1ef60f2c7b04ecd86a60d641b08f051f863ed4b1e8ed31ed50ade1b08079056e3b32769c3cb1f090ade79982b71e020d4c7d983591f8258f47b383cb1f050ade1fe82b71da60d4c7764ed5916a09b2769c3591dde58e477183cb1dcd0adeb1c964529220d7c1ac8353056e3c2c7b08f570076164c07f8ed5024a059c1568ed29dab03fc39b859311024f7c4a4891b0aca4fbc2e8965d1eba13ec7af42b78eaa3d342278453089a0adc7898f9d0b263db416c83031a2e343c68685af0832105c690862918090adea4882b71e2a3ee401d85930e6e03fc7b88f151e9a080c0fa845108a60c0c156817d1db2059cb1f963117410adea48847707963c347bd803b0b261cdc07f82ad1e1a3d34119820303ea1144229817d1daa01540b381252c7e2204b18885b17120adc5d04f339f9258e47ad835906a63edc7cf88739eea0f2e7a68453089a0f2a1fec0791e9a114c22683fd0d261a347998fc906b20d4cb1c8f751f6e3e7c1e58f5a87fb01e41fe868f10e63b367a68453089a3d04806835906a658e47e18fb51f0a3dac1e5c2d9079521ce1b08f3a87fb3ccc1b08fca80f301e434b8fc4865b0a1c773432b807a506c1958f4c80ff4f6c24a407980fe3c7c7a68ecd05123f1401e807f04825914a0d88b1115e2214439891d12fa01e477d83fd065a16247f8432d9e9a00f4144941b116221cc03c88ad11b222141964edb81ee5a42196cf4d051200f422784511dba0cb41a78edb01ee503a196cf4d0cfa1d1c7fd8f85065a3daa76dc03f089e11441a787358042033a1fed645089e1144226859327de124c26087351db603fc39b93eb024a1d843b1816507760f041fe841f1c0d1cd62c987350e621d843d08fd68e6b164c3aa83af089e11441a7968701ee3fd439a81249faf164c2278835104611447eb81610126049407b93a7069e19dc36d4fd7807e164c3aa83af2c8a08fc2278451089a26a404183831fea1cd409280f701fe0d3c7f2868309f600ac0598fd68e6b164c0b287349feb164cb22844f08a24fac0938fe501ee1444287834f1fee3fd433e866f2017201438a47358826113c22681a907fa593c3b243fd8eaa5914198844f08a211341dd83c11c0e38440c685af0bde070444a88f507fa57e439a87629d9b3f1403f8ecd1e3e3eb4b228357007a401c7678ff1014e506a766cf4d050e3c347a682871dce3d341438ecd1f0a0d5c7b64ecd9e9a0a1c01e96452016093c7bd8ecd014d402e7a682872c7a3d447b682df06a23dc2053c7370b1603fc23e8f4d0466110c45488b1115e2524442897d0ac615949f581250ec21d8c3c281470f86180c0c7820f10761eb49ea899f00aa24140f6885b014e177203cc05502ce)))) (q (q (ReplayFast.packedGroup 6 0x3902b69c077076e573ab68c82d104e1d4ca52505da0ba13242639306a0bb41742619058ad9f1af425d56cd84ea0eaa29dc0d70e3214eab65c21d01b6082ab64c35506a2076ab63c2ad288d5b1632380df0415278e2fb94e693c327844f1868890b318248a4422d845a21627adc03d1eb55b0e05882d2ab5f207c41388069377088c4dd95fb0c8656ba7ccc8531f315b0611580f0ad7f087c23755458436551404980cd019605340be56bd87d20602b5dc18f2d6d5ae610981bead6f084c0e0556184225582ac2c8412b953f9601c8fe49d571ce419d4c779082085cac295f298eb1914321860d0bee3aaa631c6410c8a190c6318c750be631da5f0c5f517c14f8e01c93e328353b961718ee4abbf2104aef48db8462260ca2688daad6b1624a004f8581ea08dc334833d0dba3e12b59d3c105055ac601d8493122a03d407e833b2bb63852b57d62328355ab61b785a8ad57074431642a385465222b54c67d0cde1c52b3bc03d2ced5a9e11a82d90606236ab52c0b105a15a8e322864709715a762c085031ead21c602a8870ad331a8c9eb4fa38ba63e8ab48c1070e7e21cab45c2e5037203227e4c5991f913da617d82e11ed13ede32086431f6d5236295948cad0f03d419c567586ee403ab2ac1a90fc218ba9f0c37706e220220e9c1d30c82190c2d193e0aca31e1c452564f8dea0b4ab20c59b1f8558fe375866888cb08644228465284e530a256c55f095a216ab18c04102f60a8cae9c0630135013e02794ceab1b190432185fd0c123ac2787c2ed1e1d55762e98f58aaab1fb417e8f32aaa7220c247550b8c86191c27954d18f4e266c453549f8c82190c3ff8630a91b017435984ae9fcb1cdc7f293eaa90f085ca24c84129ce5086a4f87ac9f3b1ce4443869308ee24b407e87630ec2083c0c78f9d067a0cec30185db083e05144b0896711d223fc44995db014a5572a0fc147042e20f4a6e94e6a81f19acb454fcb8c82190c7e554038d461682a00c507092913e6321864701761bf427c53e1900618ba9edc6410c861f84318500d887e20227fdc99b0f593fde32286431f713fd62fb8bda9fdf147424a4fe5a9a21d8a5f5c80d06d2201a5f4c13f03b52f9e1d483ab068609dc3444b6996d22fac5f3860f17d12fae2fb860317d53f7e5cc85f5173d3f5e3bd882910423f4e21f880a9d5f19143218eab0bea3aba71ec8452802035c38c8e3c9df302540bf4eebaaa61fca2bec6450c8603dc07f80fd1df23bac3a8857c9f971ffc3154fc38c8a190c7e14fc98e8a521a7e1c10f0af13f0677c8eeb1f731214a244fb7900a074c3174fb5877604927d9c6430c8e3ec637984f08973019425c4fa79aee35cc2fa8d709f4320f43fb4f9f907e1f0caaa407f8dbe1a3c03f4f9d8e7a1f1419e4f99844a0faca184f9780de542a7c6c6390c0e1d64327949f0f512dbe21a91b496d32da45b78b6a9f0f2124a0f40ed83de03b27c2c3ef05a53e0e02e826c9def1aec77b4f8185f6260a7bdc6b909753c8e17b8f229eeb0bdc1274f6b900a3c927b0c1b327d53d7e3e885e49eaf174c7524f538fd631ca792c6f50e293c8e0d993e3049d3c6e37984f4813f027c0f64f19856e0cf2789c62b033a18d2788c19d0bd93c36421944e9ddf028c36f8eee9e0b3b7c0d98991110a4faa77fc6e105d2439a77bc39705013bbe28684e89dd31de44044ee38f3a574a770c107067a0adc12742c19dc2198412488a9277a03d41604ee18672590447088af048d3b4e01c83f101fa0b1c46293bd11c222a419e88f98cc2093a455d48d09291c26a0d826f276622aa160c339066e199c00582c6857f3cec03c82bf0afe3f1401e869705820e0447c8ee91dc23bbc38480fd049e22a445888ad116603d44429405024e06dc7718eff067a166439f8ef691f33ef401e86971dce22c444288a911663e4c78f84770afe03f409381b71ffa1dec07a8453089a16647f8873f067a0cec1f8841f082e3d947698dca8d4305fc1578180865b107c3b142c19f8a0afc79d807905820dfc77d8697007a15fc19588b1123a12541968f131e463c3428186a11e310cb6b1e832d1f250cae34b832a865b00f47a68fad070e0a2407e8f4d04d63d347788f6485833cec15f857f00f223e47748ee11e0a1ce407e8f4d065a0b0247ccf3b1f8a0afc03c88f906d216c4785c44f089a595247cd63d0d2e00f42bf88f91e163c94171824f1162247424a85111e3523e61b4963d0d2e00f42bf8f9311f23dac80682e3049e22c448e84950a223fba47cd0012c7a104c34b803d1e9a23e4b4e824e91f303f445488b1115e03d4442897d125a3c4447c4f0d9e46146c79242bf857e3f1245bc6950e72506c19d82b781ea22a2135c2b71152506c330865d067622dc13542b7916a03d415b42c180721a54786941a857f0b0479d8079057e3bea782c3691e093c76119825d04be518a15fc2bf1e3a163c78f4f1d857e3c7c7fe8593200e3c4e0ea844f089a200c2204ecd8422563215fd63d057e3c2cb1e8f5301fa1a5c01e8f4d1d9a3d5c1b48f6b0e723c34a0d82871ea13c36227844d116222bc442897d024e59443b14ecd9e9a1144229844d070e36947088d2d064a3d4247cc73906760cf43b18761070e0e34aae87e50f5a266c47c42bf9f263c342098f131d9a0afc16b8f849e2703f434b803d08ee3d34119844f08a6) (q (ReplayFast.packedGroup 6 0x349ac0ccc930a92322aa70d51929c1605e30582171f41605668a85491a39604e3c398118f8a5c64453578d81ae083cbc6580f9926601c646580d90761c7c3908d6b1a2635cc5c8844b01ae5fcc21683cd181e34f4694980b8c1e06340a293c8af6320ec3ac97b0afff030c21381212ffd60269cf9084a46b0c0c91a57278eee5c9ac03c2171f1a1d6440995beb00b343c1e0973b082610642128d0d180a066c2068331067e5f146855803882605ca310c6212a1953bea778168ad035a043d458018f0e5862bffc7050c2e1fde0e189b10fed5ff64208652a95f52bc3265437a86e1932bfdc33f27e55fe60ae83acafef09644de57f5ae32063444457f3887255b27d0d59f1f415eb604a97acafe30f84a2b57efa86e53e2bf6c1490b795faea1b94e6afd343c416b9102ad6f50dcb5b57e7903e5eeabf2c2db20f112c62588f82ab7311243c595b92a3d5f8eae795231116203cbaf554faa9e14e2bf0c5530b795f7e17582f121015f760a297aaafb7051c2df941502e15f6630784252e555f5e314880aafab0ed48d557d385da4362be8c489099d5f3e24e95bc8b7f051c2df57cd867e2dbabe5c33f16de5f260fc83acaf8f0cc419f8c812f8b0514b6e57c386625b72a7cc213083653e2a7dc84529f6244a2dfc49f0f0a16fabe0c907122523b610b88ec8377083c0dd816caf7f104469c57bdae9a072c40557bb87be5c92bdcc54b2e5d5ede01e8494af6b5a9492557b38f0e0eec3d657b18c221fdabd7cd890c1635b2bd6c0df29b156aead5816caf572114a9157a9822a082a9f4d3e912114f4e3c3814527a55e9e99a84c526315e96420817127a21ea2bd1c15d07555e8601e941aacdb22d4b364ed59daa22a29e3c7590f5d40be017803d205d3e0e3598f82a4774f1ca8f5031a46248ec2629030af3f0f8cb9256d3ada6548cbcec88b101e0e4e4738392af37084421289a28edf1dbcad75799a652131499e4f198e723c62bcbc55326d9070e0e181df03893ba63e188a682e7209c40f8ee882df05cc0f0816eaf2b0634a58579383ca06fabc8c43929a55e3e3058c88af1b06343e29756af17183caaf943703895e26bb7806f0e525b3abc3cbd11c920f04745578585ba457abc1c19f27455e0634f9398aeff01ac14057678866033a842d76721095df6ba6805eaef700fcba657798f0e5dde4209720aeeb154c63b5773a04646bc264919eaee35a949cc51a3834e10428d0d1a1235a468c28191bcaedf01bc13f576da0460a3c8ad576ba3720b748b5516d80aa21a2842d16d05b64212bb4d1b12eca0bd4b61907eaecf0bd416e9070ac2f210c10a9616aecb46c416e9168aec708547fd5727904e207cb9357618f0e3e32bafc9552e613fee2308ffb12155d760a89422aeb7004400c809aaeb320ecbabc787028a513abaac70f04155d4e10a854b2e510186031806107595d464208927842e194a460c5492e7522e60a2952284db230413644b19172249c258574f82ee1732ba6c0af0392033aba5c49f2afe3542ba4d023233e13148d25747893e3532b0bd5db2c2e1182ba2c3b517115d066459741190d04ce0998652ae870ecc1db8c84aa7f0854a9f5741893e323ab9fcc8500ee3522b9ec07102e15cee10a9728ae730f041e18c84ae6f0864b90573583aa16c2b99d4dd0ca55cc624f85beae5f0864b94572d840203aab95d4c3284e244ab94c8452ace244ab93c623100d5c961149430ae4713749a95721a842194ab8fd71b0ca55c7669b91ab8f0e1eb28d0d1ab234214248cc51ab8a0a146c8d5571b92de5c663c38ffa90d300c44345717834e17b2b8ac4d500ca3dea434c07d10d2263ab89c19b08195c466428c970832320ab87c0dd2e1b087407956f98f0e239cb7c570b881e3a440d180ceae1308740eb56fd992e5c2464181ef033611c4b7e57098832107c64294d317d95c1e03284baae0b0fbc07a833cae071f14adc5701ae020bcc1789084ae0341dc17a9196adff03f475556fd992e2fb42128c84adf72294b7cc9970f515a4605c82d09de73bcc17982d924953bce97d82dd245511f623e96909dc31cfc7704ee79dce3bca722c8271c8955563479554ad170284b4556b580765ad2791c0351e453e3641d8f8c9e0b1a34782407f8a0a01faae8c5f52ba157d610995f4ab7f20f4adf556987a255a28abd61b22ad278e10989e29eb71a5c7ad56bb8bee5aeab7bc0392835500601b94009f0f113c7c34f8184623e027b0c0331ec13fbe01b8fee9e671a3c799564b8876592ab31c44b2cc558b6173962caaeb035caba554183265502a6bc5fd29ad41ce2fe90728c9f18e432756f1908226f2b72c6972de15b3617496e4ad8f0564b66558d8c265632b0fc04b2c3d57e620f95f89d4308847504b5188722d42aafc2132abd26d623b89b4930708c44c14913908a244aa47c0432d8d16762ce948eadeb037ca22547b909a51ea9d4c64327515bce1ef8440ade300f424856ef94ba295c2a48a6eaddb07bc0fd80f0add72bbc575854715cd5ba617582d7245528ae5158325064e286a515ca2b06462932b73c6970b1e3d6a7f2c58b1fc95b9605086e105895b8e2f084f6ab7b1e74ade56e18d6a1adc41b42c385120b0ab10c69d2c415b7e34e93d6adaf187cb6b56dd8f0e0e42b6dc0b1015a4f02b6cc65112e214e2b6bc5692dab06742f44e418436) (ReplayFast.packedGroup 6 0x551cbe383272e3d551eb8e8327191a3244645954719115c766a68d4b1a9e551c6a9554f8e423a6c367981927d23afc389871f104e207c34d86cd1012201cc0e84130bde5ce4b8e8d551a9a152c9f486cf0e423a6c3668ebf0e26209c40f869b1012104c40385ef303a5ce4b8e871f2a9e1874c0e97392e3a5dae6aa8d4d1a96354c10b9769affa5cfe4b89574ae3b0c9cb958c92aa9f35546a7973f042e19344b7888f02de0484b2553e98e421b3c74d8ebf27d21c4c336869f28dd4fa6389871f0e4219b46888c7f1a1e34541de93e92c165c9c30c8d131a2e13c468d869d0a8e551a9f4cd151a3a600cba94ebf9d36047c39086d11959336e6b48d810e2e366c10a88450ca625ac49d953b093e364424e896f133636741e095bd2e3932b675f8cad064a0c8c66d4cad9b960ca46564ebf9a42325c1938d589d37565ca818e9a9d4747e418192469d371b3c08f871f27d23a4c74d8ebf0a8e3ae2749ce930a9a152c7514e939d1a1524749546faee247f29f4c229023e1c8434c866b26be1b4434f94e1235e47e41778287192d24f6aa0893d2ae9373e6e98dcf0a923732918c2ef16fd47f6c11976aa33734542a58d1c998f151c2448cc6a17f25b4061943529f1392ea818d20823f565c08f4d0581ae335e0a4954e998f466c16b82ed198e48c24d8c9b1037d331eb5290be994b37243ac8dc097b320ec211821527d21efa5e4cdc1065232925d5c1472a7d2dfe92582d7236107a66f08deb0a8e375208fc1e90e42047c5bf86d116e52ea65d48325179215245e34ba9975615245d44bd388465cba5bfc81f2e4a0f7c5bf4bb1976215242a68bd297632f442a58bd896ff047c0f4872116fe2e065c0832317612dfea2a8413023e07a438f87210cda1b3c395869f19ae0c8c5bf8b7b0a965fcc2168b5d198e2dda66bc41317562e9c2a597f3085a2d845d18cc7aed2183c10987c505de51ba08fc6cd023d2a8e0078019043a033a08fc11f03d21c8455186d1198333041918cd69983371c1948ca89547047c0f486d1154532f62a4854d1c9532d616b91ae99631524b6c4aa3842e20f438f87210cda609c5518323064a333c66687050c161524a73896b127655cc26d869d0e561a7c82f91b105ae5ed2551c217107a1c7c390848b0e0a182ca73896f12ee266c48887bf193a36fc1e185490e561a7c3d691b110260baca8947bf88460f044d1448b9b7a0ca4650411f8d9a207cb92945503d21c7c38b848b023e0c8c1ef8169889633dc682863f10765fcc1e6842d17fe32d4bc68cc6823f207cb9283af28aa1c7c390868b0e2e38046f48aa3107618fcbf983cd07be10b46168da7195236d4107818d089205143c387c52c32229c4bc8819111623a40f688ff2bb65b74069955b051e0cd419982bd02d2047c78e448b903e5c940f491fd197a0f7c30587050646085c41e94550826207cb92871f0d161c5c66080d70a925b64a89865108f21efc3e0896d12721b3c65884a109161cac34f91b0891708c417686690a4e22a4245941a9983085c41e84131982567eacf960e998310b46604cbd83d20c8c40f972507be207cb9294550e3e604a658c44b107a337cbf983cd085a035c5fb8cb1301632f2c09c44b107a339c06b97f3079a10b45fc8cb3301632fa8fec81f2e4a07a4c0983df0c1620f410b87210e3e515440f8413305a1524328896f1336544c40987052e4a0ebc114866b29c21cac34f87ad23fa46c41438caab05b1c14bf9842d184e36c40619526b027207cb9294550e421c5c41e8639075e37841e6842d1b4636bc2249812b0571f14453582997620c945e5573b87825ceab02cdbd1b9a37846ec842307825d4a5d2c4dd0f86570cb0289ae96e72dcc194832317492dce5b9832516f1335e1928cd6aa9f127c3c5954eb04f609c19483231b91609e655832519b1327e64f8329064636ea64fcc9f064a332ac11c2d705de49420f4d5970da207a43909823304b1b34c0e582383d2608c3668b9cb047207cb9286cf03d21b341d7871f192a35fc6cc8d6700ee20f42a59523028a0f3469a581fad4a0b4405a80eab03b32546ab83271a3d606e68e83271aa960662678c86b02b0514bedc83d2a453e9e3f08fa70bfe182c6c9578faf1e324a0f4c6d103d135aebed8d6b1afa151c6b94d6b8a9a35aac06c0d905a160162128c18afb735946ae85491ab507a6acb81e8899f35241938d1083d307a422a84ceaf8f35346a585471a91133e38f8721099e07a2b8fcc8b1912151c64355b984b21f14adc44cf8bb655342678c932dfb0c9c68e554daa9a0c9cc0a8d12aa9b606464445db96e20c9c5c344cf84321f84413881f2e725ff4b9d896f082610644749805064e320cb7e97c7081907a638f883b03d232145c68d551a9a0f0c10b86cf2e7e3524bed854b1aa2194cad8954d2e4225bc4b58d2503ca204c494899b12ba13349e3849d1a9e3b8c2a885691aa617d42ed41e98e3e1c8440f871728aa5c9420986cf2e3e60341d7883b303a182c10b94e712de25ac4b68929133624eca1a897f23561eb4c0f88130fea606c2a68077042e553426781e903ca141428f853703825fcc608571f875e20ec5c98b9b171e152cbf983cd16be2e24109971eb01b207cb92980d28a935ae2a58d6ab043322c2a58c86b03b324c68e83cd3039607e1e68c80b03b5fdc699581b879a))) (q (ReplayFast.packedGroup 6 0x35aac45ca4514865292c44c96f29cd621e10080f0b0671c7438d9832b10b29e453d8688b107085cbbc58818f8a244cb0ac7852c295f0e47497c3309106b642082170c725ff4b97973312d606b4435587f91d229345288d25294a0514c2796dd1aa20cc4c24587d9a9e61d4692574b8c525d2ac3dc81f085a61e40f78470b0f31c6c413840d081e08fc1a382d1004a5292c3bcd371b1261d60a294dcb07b0f940c1553187ca60f20a7c223106a209c419881f290a0a0c033814f2a62082c0be80bf031204740de58738f0a5862c38c7730f753a4641384331d2256240eb586fa9b6539ac36cd331a5a601c69b586b833610cc19f840cb0d308ec11f83a6b0cf083ca73896f12da223ca1a9793af2605b2806c827103e4032c32d6190f8a107cc31c9a70fe561864af897ab0bf06242f6585d903e61721eac3d52e4961761e69724b0b71d542d658598e8e1eeac2bc219108a0ed4329984f12dd61561a3840cb0a720ec3ac87a8b0a3005c01280ceadab15bcb6a573182925cc2b04c19b16dd16feb0485be83d7207c38b81eb28b62e2cb0c8b9eb09f266c58b87552b95613603893d4b0970db44045849904e20b42b5876d0ea5611e2b785e4b08b0d9c4045843808e0502c20c96f307f266cbea583d827a060ac1dc6211b2960e609d80ceb06f293452886888b8f15ac0adc5cb0b8e056c25d5835890a12042e3563bad1a58eac19c82d02ba0eb49f38751847e12143a88688b0630f7c21d846cb05f27244e58688b05b29d453b8688b04b297452f8688b01729bc5398688af9f29845318688af8f003c00c81cb8396033abc7c34307515e3601f809a962f1e2c0a48827105a25644748b16aee30fa43dd5765868654b2ba5c76910155c9e1a5840ca9bb085c09094dd17715b66be78d50ac97051c63b95cb0b165ccab04c78512aa265c3d655afab7a323a918c23d0476502a85fc5ef0b612c5e2de8b170aa20cc43a94dcf8ad651ca3d7d14b2c1241b23d5c7af101e1eaa66cc5e5034a13d2668c56b0b8d03e636880f8995732946e5414b844e196a07cc14b01f12f265e48323064a334207cc6d101f132661938d1681f303e4bb8872117a7565c5bfd81b19251dbe9189764829703e4bb887212b2e330208fd5971aa903e638f8721023e2dfc368871f2ee2047c0a580f90e422f4a08fc0f92ee21c8408f876f050a2f4e36698268edf1b44390811f0ede0c9407c86cd19551dbe368977101f21b3466c411f81f25dc4390811f050a609208fc6d1023e03e464c871f0d9e2f4c10c88450c925dc43908717105a322cc0e80d730265b642f7978f192e1c4c3b74c998e421b3468f4bd381f25dc43668d56899f20f4b9340f98e3e1c8407c84cf16ff2dfc19286cf1b9d2dfe32486cf1ad5133e07c97710e3e1c840a584cf064636fc3678a4b8a9636ea267c71f2ee203e40a587210d9e5f1a0a5cd4d0a961b3c6a440f990825dc43908827103e03e40a58329064636f434c84cf1b961de40b98807086a10fc2f78dad184642fc32544cf82961a6439080f906460ca4bb8811f044636f433687050d3e38d45bf414b8da21c8407c811f0296086419288412ee2209c40f882d0916194c4b69435099e32b4389877902e6201c21a843f0bde326c5f7877781865582267c8410432194c4b6897f08462f4c3058705075e0ed4b078c9919360cfca96414b8da21c8407c811f2ee2052c3678841193e33342678cad0e2605cc3bb8435087e192c65d90bf17e9133e38f8ccf10821c5c416978d2b5d052e3688c9c81f3210408f87210cd620b4c058285044603e419383bf04325c843c387851a1634640a883d12f46546413f817d001e00640338135019e03aa07cd80b0e425dc438f811f0d9e133c420863902c2209c40f87171a1e35345258a4f0896035cba58d590e261de40b9964b100e104c21a82130bde34e432996d9031a25bc4b5896d0946127c435899b127650d4ab996b9038203e4051803310c6052c1dc91aaae975dc438f8d4d0e42343cc05811f0d9e133c4208717105a608c325896b127654ec24e974ab047182c6a5580b8da2047cbb8980b04321c7c36788410e421c5c4168c7f1916194c4b5893b2a76604e24e957f2e81602e3688c84b00710643e287590fe5466e32484cf2336152c1938d4caf8f1b44bdacc9f0a96333aad7c64b12d624eca9d849d093e55fc66947778bde1814ad7877719a15e363058ccc9b9f19246e7854b0a9a3762bb8c11f2e7f207cbf85739ab2e3802b93c60b0c955c7e04a80eeae3b322c644957519215ade307860b181d553e693854b1a55551e3028609181d4fa630286071aed3afe608854b18193a6e1098ebe998f5adc326411f8d321c8408f8cc71d364fa45b9411f998e047c5cf87212a062e3436885daa95f152c1098609295d3afe75f864ca7d319b4129946e9d7f25b406194352d75331e3688ebf0e261b3c74d871f0e4219b49f49547193e0c941918ccf2a9e5c9c6668cd10d3a1a7c663554f8e3e4fa4aa383231d360c9466787210d9e327c75f8713198233342a5821706460c94413881f2a9e33443bb88070bde1874326973f19a9553e2a5821706460c9430284890c9a25ac4b6893b286a24e4aba957319aa136c3108bf50242030c29382f30385551e9f48ebf0e261b3c74d871f0e4219b4c0c954f2c165c9c30c84f10d3a) (q (ReplayFast.packedGroup 6 0x1dec0d683430ea661242a8856f118e104c405859b06fa0e041e78a6da87a095402180ee918f0f04b9d89131ad65534485890f012e256444d80ef2be602fc60a96bb1b1506b638e871f0e360f042229825294a12142408a4113ea296c77180d70a92299c0a381ac90e7210410b8827103e20b43e08413308e21cc3b5834310161d4c2f7855129ce18b44b7857112b257cc6c18d4129823052439c71d0e365f3ca5289f5298229223e0c71f07825cacaa38d79118235b23d5c71d0e365f3ca528bb913e91d5e4208827105a343c5288c0b294a1dac1a187530aa21eac6a7875717720ebc4b793f312b257cc6a847ab8e3e35342b78d812ed51d5e6058827103e353c09094dd0c12051cc338d51082615c4316880a8e63296ca52418b83d61c8407c8717105a1eac6aa8a6f14e62dfc6cd871f10860f0410a94a51afa18fc0c596371a86106423089072c321e1c3c28d331b1a0f3c0ae978e831718fc3988d55042a0f0442184451b3634745368a710e2e306421284611216243c48388e91336233c4638d33028a1e1cb0b96dd2cc65864452826303161f0443987570f51231e06b88270e2e20b41e783432f1e0e9c0a181f904ae598c18a818d056610446a147ab83d603e441382170f56231c1e0968d1ab23eacc358d90918f1eac0f5872101f2231c60b8ee90e3e3a4466d8cac9d231c8410e813f1d2203e477488410c721c5cb818ebf148a3e9c5245703908218e45218a471f4f1e1c20c97be9d7f1c8410e813f1d221c7c07c8ee9294a3afc20c8d231a1a0c9cb88988d028a085cc2b97fd1a825f0c4b74e9183363a42774c841042e3564c3f982331113afe41394a52e563e9c2f796d49b0315246a54c17918e1eac0f5872101f21c7c60b8cad1a6e356460e8d211b0211240a280d71d7d305e42086390e2e5f0422297d9180e27d44f981450f0e529460b8331068e5b74b818c08982f27cc4fa94a50eda1c5cc2496d1182a15bc58b8ee9182d5f064208217181661fc3079888918f1eac0f5872101f2231c09f871b0e3e1c74c078cad1ab26214be083cf06861db4209837cb01f20b4390986d104e61ac42082170c7203e438b8d91301e12142408a491dc6106453389130f0a5864483586d947e61a41e78a2ab01f209cc35813f0e4203e441694a506861db43a9856f1f4e104c20c837d1a1a0f3c1938c829f4f3e9cb954d91908218e438b8a4d14a2608c69c94a529ce0d0c4b598491b21336e69086d7311a336ab0ac3a9074e056413f48c78f5607ac39080f9105a1c6c38f871d118e32b46ac8c1d1a423604c4283cf088a035cbc781431d7f62340d648c78e3e1c8407c8827105a3eacbec8c0513ea27cc19394a517da0d0c3b683cf30921d4cbc78c150aa207c41008c77118e3afa7d5c841042e209c4168a4d14a2302ca52860f06861db4a7398490ea625bc6a8855112b257ca3d5c84103d61c8407c87170e361c7c3d5963b2c2a58dc167980f1f5634dc6908d810dae35a42a59247060623b2be0d88d2e753eae10b97c11f563e343c38d250832348abe0c8410c7261b4c0387871a9e34fcbdfd6192f8158de0cd843330f15856420821730ee4ac6c478f8d0f0e3494bec8c068f5707ac42082170c7203e44138717105a5efcc3587ab075e0f04c348a511ab2353c69c94a50c0e0d0c32793f312d63646c398d508f571c840f5871b104e5efcc3582cf0e3a03e438b980f079e36443d598850686488cb1b92b08f57085c3d58fab9a9e106469f4d91908218e4c49834327e63eac91192b1310235646a38d9112260fecb0a5881908218e4c038d4f1a7e62046c1580f842e32b4c0797110f563262c07d80f300e326664c8d4eaf7f07ac38f8841042e18e439080f9104e1c5c4169891075e0f04c348d0f14a2353c6a68c0b0896529406b8bb906865e3c4b583a7028607e4467825710d60c540c682b32f7d62460f5872101f262441e798950826611cc4b8d59183a351ca608d88b12f623c303863525bd625638e871b104e20b4c4983432f1e07e40f892c72d6e1102c49d7cf300e6212c48c217195a623c3d5c7590c0e193c4b7899b0f55623e6a797d91825611e38d8827067e60aec3c840b2e37068c16856b79c6a10420f5d50303d556e64b5893b2aea55cc5cc84db28c71874c2341eba8c62e745cd88410c7203e44e589c9294a1c845c3881f045211c4b9283af0e2e2e7cc2e8b890f0e07ac1ef987b06a261245b88b8b2b722e5a0f5cb9d1736210431c8b951f1a614c109899703d62d7aa31d6b728c6540c6ce5463ad6e617469a81451b3218e407c8a7714ea52943908d1f103e08a42389725075e1c5c41e94631b0e0f7cc3d8351309232546a295b91b1d518e41e94dd2fe6306a255c4ab28c55ade39080f92d6e6174a818d330e3e35f431f8a7314de529468e881f045211c4b9283af0e2e366c41d971b07be61ec1a8984902d2350cadc8d8cafeb0804079571b907634cc3c387171b0a614c4cb9619085a350ab5bc81f045211c42099725075e1c8407c87170c72085c420985d0e3e5fcca81987b06a260acb5b8d37183a34846c08d470892051406b97f4ad6f210410b872101f2623cb8d96b729cd623e38f8c071a1634ac691988b0c1e112c06b818d309257249e4582b908261b4c159877b0ee3072c15c7870892210431c98072e3260ac69f588d8dae) (ReplayFast.packedGroup 6 0x2294467896f12b21824413875930ca1f0c69c8d53068e069c20882b305a202ec18a85ed071215442b885bd1aa11f064168a4d0e3a1c6c5288689182234943c38d0f08961c7c6a688410c72209c40f8717182e58dc69c87c11ab210fc3b591ef1016354c2f787571a951f063ac87c0982f20b4526871d0e3629443448c111a4a1e1c687844b108218e438b8c0b04262ee4958896f12d63564c2788a50ed2354469c87cb1aa6304e2b8947298230f44bb24b998e4203e46c2873d1a9e1c7438d97cf14c6298441683e52eca34b41da89011a9e1c7438d97cf0e3e35e4609988f1b121da469f84172e5e15246b64b95ae7e062a538c295204d272e1f28901826a5512463c211084a268c480985291431894b0547c19076343c69c8d2508961f143c396fa8ed310d439847578c7e55043e598608ad7083c2b584608317565c0c5473d99323232398c71b104e0d1cc154579824208542128615134615ae485890f111e226cbc9429f948e2924a5241eb8b8e52920d6c1450f0e5a020c5c72101f2209c40f871703d6062c5c389c913962e745cd8b8d0e3e52942ed8219172606b414f8b5f07ea210431c844b173e1b5c5c7854b0ca625ac49d953b093a127c5cb856b2dae3b8c5cc8b890f86594214fc71f17262e3410c88411392272ca528827053e2e7c5c8860d0a9256e4a73429f971a086442089c913965294416860f2fb2539c1d783b512de1db45c4895906865e3cc248578835b1c7c5c98b9b171a08645ce8b87104e2e540d6829f173e2e4430285490c9e25ac49d95732aea136c3108b98853f2e3410c88410c0e193c4b6897f300658dc5c541ad972a1c7c5c980d7173621044e489cb294a2e344168b5f177218244b78959035a2e7c3b5829f2e560ebc1da8b8906865e3c9f98579ada2050c5cb85512be10a7e3b58b5f104e207c209841710162e2c463862c835b21045dc896d12fe25ac4678609171a209c38b882d2fb2600c1d783b517160d1c5c483a70752095c0fc8315056610420c5c1eb0e4203e4413881f031629d453b8d99303a52940d68c1b0af20a7c1fac6290ed23f4a14fc21d0e3e35fc53a8a77294a355c4168d9d2c6e04fc3b68d4508320fd41d7963b2d8e5e3c1a18201074e0dfc128829f2bca032c07543f5aea60fd22bcc1ad18361c7c6bf8d991aae211410b8d1f104e361c2bc85730ca635d44b5893b2ae655d426d983a8af31c7c6bf8d57108a085c53a8a77294a20b46ce860729ce25bc4ac96371a8a1f1420c95bf2e561d541d7963b2f1e0d0c0a1815d2da2363c2a885bb093e0fd636b8d66835b347c38f8d7f01ae36646ab8845042e29d453b94a50896209c0d68d9d07ea35d4306854929ce25ac49d95732aea136ca318d9487eb29d453b94a50e3636646c394c11a8a10d41a398792d2243ba0d6cd991aae211410b863914ea29dca52882d0c1e06b4a7397d912ee0ebcb1d978f06861db40a196d1112615bc0c78d94835b36643078d57084a211410b8d8729ce5f64090896f12da0ebcb1d888f286a5ae40e1978f03ca02fc0f8820102d601c4075418b83d61c8407c818b035a0fd45bf43fd89ba064c3e593fd0af2177a1facd551a3a0fd460c871f1afa035c31f8a6f14e6529410a8843088a209c40f8717105a35cc21f96370ed647bc4058d431b2617bc0c995410f96259c482897911261e1c0a18d33079e5e3a1fac71f1afa035c5378a73294a08541e08843088a209c40f876b07ea0ff469981450e62202c209843508c2350c487818d2cc51cc66b9871f1afa18fc5398a6f0bde18746c9818f09ba2284444895f11d21764b6e85798aa20cc4b6843fd94de29cca52876b1ae61c7c6be882d079e0d0cbc798492da207e46c685510ade2dbcaf98d931a86255c300895f2a810fd65378a73294a1dac38f8d7d0c7e361409083f51a6605140b6888b11ce21acb6e8189031a0cc45b78d4287eb29bc53994a5105a0f3c1a1978f2da24fcc0a185511b1a05b4a0a95f2835b062c413881f035a10fc1fa877b2fad0fd60f5818b035a1c7438f871b087e210410b872101f2207c3e083c10af20fd43aa876b311660943c387a9133e25ccbfe96ef0a921cc21fac3c1088a06a442082170c721f84413881f0e2e202c8f785ef2e56539c4b7896b111e23a449d8a71028a1e1c0b696dd114a1cf407e83f507f915e607c87212c6e1c7438d884103d620b4c3685790ed65f3ca52848514b61d5c52493a90c0a4dec5354579ac6e1c7421f821d104e207c416880b23de17bca73896b12ba304434183432da2305ca7083cf2f1e4fcc2bc4c17905a60cc1d6857982aa15e2608c71d0e3e1c6ca52982514b62924aa08a6a8f8310fc6878a4d14a235346a586890a921dac8f7976a8eaf12142408ee314cd0fce2b893a8835b062c0f5872101f206b4b1d875707e61dec38f8841042e1c84413881f0f82104c40585ef0c3a539c4b7896b133624ec8d58a719a1634ac6948d3110e71524aba47c18e3e1c84b9d988d2a990fce38f84451082085c31c8827103e21cc3b587c10826202c2f794e70c5a25bc4bb88e9118e29c46048c07180a30440a296dd01ae0fcc4494a71882e348cc3a8d3e918f0d1caca48738e3a1c6cbe7988b028a53744fa89f329491d5e4208217181661f4c3f896f1a961834a7341ad8e4203e4413881f105a61b43ab871f10e6))))) (q (q (q (ReplayFast.packedGroup 6 0x2e6642087c0972b1be416747c1842e18243e0812117725374178896d03ca50d40de456b88420484309856a96ff108409085fd0ad52c5e1b2939894e720ec10781210eb206b250fc7592ffd272e4e582f305b248924e5d21b05ba4b2249fc2dd22c124069cb908891d74dcc8684889aa2639723b3c4330ecd1f06a6e81e50b791d9e1a397128ea3187cb6a45db904e20b47088e131c0e15bc1a387528bab1dac3a945bd824252c21ebc3bb31050e264ea83bb1561062ebfe8785284104b6b6e88eb11ce25cc44889970c9e05b42c887a88133026436a812c830b1d442e7412d8e4202640c58f990e3e1c74369959716fe3414c0c82230e2e20b41eb85bd025a0e240a9957f2e0e0612096c717105a321463f8c8b30260864422812c8b7b088c38e882d02a253841d543d783160fa404c438997320e2460b8327043221143c58d150ca6564cb98418b83161c8440f83d72e4a2f4a1ebc18b0e42272c5e941ebab2e324a0c5c71d0e3e1c6c04c872101f2207c38b882d172a062c0f58b870bb660bc5c98b8f171a171cb9283d7172e29145c441eb8e3a1c7c38d872101f2207c38b882d042e07acb928d050f8260642e38b99096e16f403b85d5077a0e2439ec3432c2917560a392d32f565d1a0f5c82d01f21c6c38f871d042e1c8438b83af03d634143e098190b8e2e640a385bd00ee548cae797ab101e222cbaf8d4c8b7b321463f8c8b108a053a0f5c3af01320f5c324871f01321c8407c8d6b0c9207ac2de81450892085c31c871d0e3e1c6c38b882d0e7a096450f8d5d1202035c3b385c71ac22c5c49f896f111214dc32681890bde1754a148d62943f051403b96d29203295452986888e7b19240f58d1100ee34622dec71d0e3e20b4aa78d271a56622c03b85c72b925f8c69741eb8e3a1c7c38b882d1436287c6438c810b7a07ac647418b81321c8440f818b0bb65e7c5c6418b972a1c7438d80990e4203e440f882d12025c943e0818b0e7a5d0c60b8d248e7b1c8438e827d303203e438d87c10e3e341439e8a7300ee477469f8259064e3492480cb950e3a1c7c38d872101f20ebc4808cd7139634143e0981914e601dc69f83271a4a051412c96d29a7f343cbee8d0a94e7085c324871f0e2e321463f8c810b7a323c4229729028a194c2098a7312d61cc449d971107e65c72698d1af050e47e268ccd0b302a392a66bcc8d1a2e35e46af8d2d04b201dc2a581452a465e74ae74b958da60262539cc8517da2114a6e49cb87c60262480c3d301311f063e0983683176164b0a414f8a96127c096cd310ca50266390818b029e02645ca89cb30390266acb8b95029e062c39080f919ae026411180931202536410080db01b234640bf8a6f14e604b268cc2231a321c7c38b88410712086469f87851a8235acb904d41875e04f40be4d3f843221046bd8d611a5e152c3c383b52e410e266a68d490a960e22698c9712a75346638e871f105a373c0a998350b9a529466dc01d0975026666b814f03160264a984cd78e3a1c7c5ca814f03161c844168b7f0f5660646828d1919b6335c044951907a24c5268cc71d0e36053c0c5872101f220b46e798350f822934a524d05a336608266dc72117321c7438f871b01f21c5c1c487c130ae305a66bc18b02a2053c111813d27692e666a88c8f064e34623d5c2230f55291606b854b19ad272e04995309203024c0a883d928451eaeb8f809529b2080406c8e41307205fa2decc9318fe322cc108d04829f565c0a743899a1e35346a88d051a490a7e3ff8714829f2e5414f8d991b0e1c84c0e80f90e361c74c168a7714ea062c0a789cb1835053e6ab88450432024c1118a7714ea20b43048bb912da50d460883e5029d0a7e0c58b9517321c8407c829f14de29cc6aa8b7f07ca0e244808c18871320b438d871d3016304469983b50f0e210c10888c71b361da46a1841708c260fc485429f83162e545cc872101f20e2414f83af076a115c3d581350b7a29145219545182d1eae10c88410e4220b43d586830d0a30446038c170c122ee4111809312da50d40a7c14f05620944a6c82012bfe3266095817c8f571c7438d872101f220b4c4587c10446024c0a8986d2a5a05f4a52833f023a27d4bca8a48853f03e4390818b172a2e641c4829f026a16f43d586830d0a32641f29544993303e439096370432111442086390e3e209c40f8717182e1e1c7c68cad087e1dac8f7880b2a9a17bc325896b1276229464c83272e39326668687cb1a351eae0c58135172a1c7438d872101f21f04049983c8b7b04d410d871d0e361c8407c882d02a20f44608817d01261f0214fc0f90e420e2410c8841106a209c419881f105a0a7c95885bd0f561dacaa3972b08264fb44044c179a160c9c64047ab8e3a1c6c39080f90f820f9404987ab182708ec11c82b08f57622c42098410f551f063e08689145628fa3e0ca41064e287a2dec71d0e36621460e86092e56104c20b87311a8d0a7e39080f9105a0544c3683d118220ea43d594a5067e25dc4fa829f1222105c48943898e3a1c6c4168a4d14a21a246088d250f820ee41d78c85071224046054389905a293438e871b14a21a246088d250f0e343c38f8d4d01ae112c42086390e2e18245dc896b114a0e246ac87691a7206343e593c91aa605246098d5087131e1c42087170c72343c2258bb912d6) (q (ReplayFast.packedGroup 6 0x16f44b7896d03ca223ca1a816b0ad607123dfc3c10c1a5caa2b5c07127c90ff641d8a1e83d307a4a8183fd03d21c842b597f3185d15ae1fe87211c0a026407c81e91bc21c14a2a8413103e030c2b594ed1c0115ae30b820f107a300ca938db687fb07a41fad59717e107a6390809901f207a41fa8dc92e7237842b58c2f07fa105466243fd842a1c7c6f58549108a194c4b5895d11ea2aa455394a5103e58dc21f876b1b6e47bc1fe8dfc8ad71c7c6f58549108a08545548aa7294a1834061865112da50d4ab087691b6d0fd60f48721013203e42b587c107ea289c20a87bf29d258dc6da47bf98461efa513ca270782085442180f908c2243c483890511ea305ca748aa1154a529434286830e3e37a440f87691b6a10fc3b591ef07fa37ea60bca270e3e03e46138c2d0f7e582c2f78619185655046114a27984a53a46ef43f58f8215ac38d809901f2289c1fa8c170826105464d87bf1956087431494792d4a4dfa64dc827103e5d2c6114c1787821c7c413972b118217cc5488c271526379c3a894a487eb03e4413881f151e2a3461283f52949289e04c87c1065215ac38f80f9144e305c16c841519361efcb1b8cab95062a04a524c9b8782308c64d8cab2c6e36ca655c21510861814c2094e699371c7cb1b8b951b3e36c464d83cf0a924882611c7691841305e1e0972b118218146f24a278f8215ac38d871f013203e4413848b184a376c51384152c6e36ba513cdd907825cacbdc85f11b9a377404b8a270c411f062b58c230f8253a46e347c181f22a1c54294a51b7a1c7c6df871b104e1f046e086290ea213c4afb8dc48f83085c38f8dbf0a925ff44b5895d01f218145438a85294a1c7c6df881f2c6e10fc3b58dad23de55046e2456b813203e41078cab10860f042108461121e226c3e0856b183e2a845528c172949307e311960a982f1c6c38f88271bbe030c60b95610ed236d260bcddf0bde18046fd856f278a307a2b5d5970782210c6ef856b1be11f0642183c1041e02642108461121e25cc07c88270f825cac4f185ef0c1a305a655c09901f236f465595971b8d32ae0618a87150a529438f8dbf041e152430697fd12da50d43b494f91b591efe4fb89f9294907a638d871f0e42026407c87bf304e38146e48423195630bc10e86d70e2a37840f4870519ae3804b05952903aa4bea66bcdc908460854a8987c5198b58dc6db4cab9c0a37242118215107e378438280c30c2e549c6db973918072aa455394a50e3e37ac2a495d12f1637f409083471be615bc3b696d08fef07c4c4347bf8e361c7c390809901f21fdc38a87bf195a378c6f68c310dae08746eb85471806380cb058e352a5207547794c039b960f0438f8ded1bc6230420a96371b711efe38d80f90e2a1fdc38f87210132207c41d8c031956085421187bf121225fc6629597104e377c6168aa1154a1c14a5287511bf617fcae14cc58132108c39095971bbe37c438297b0995736fc6e38dbd184608acb0587051d4238d42788dc509ba491416c82db25ee07548694c038fee1c7c390809901f2300c65583c108465cac305848b0dae5812655c2170e3e026407c8827150a2a1c6df8dbd184652942a4860b0e0a1d44bfe8dc512da1374ae8893905e21492601cc030782108cc03972b0c16376a601c827150a2a1c6558dc1184652945ec87671b592f663e2841d2b7d1fde39087f72b2e083c04c80f91b8e2a847018aa510861efca52890b121e256448285791be2377c38280c30c2e549c5ec8db50eaa0d1c66b4579878215e23fbc7210e3e02643fb8de31bda372c1e0842111811fde420820f0e3e026407c8827084e183ca73896d12ee24e44bf89111a0a1efc6e28a85150e36fc6de94a50a921c1406185250fee2f4c26d856f30bd2ff6307831f17fa23f417a889b29f12ff6213831f274a583a3fbcdcb1956370409086150fed2fee00c84ba97e7137491f4bf1aa0605a2539c143075927be1ef846c82d302645398323103e1c5c4f7871f2e4a51541ef81691a0d289e98e80ee93df0264539832308961c8407c881f0e2e18e410b8841144e5e44c3d972528aa0ebc1e683df06a22fc460189ef13e22fcc3c39761294a1f144538bfb3092613c5fe4cc38a92544a513c841042e02645398323089603e440f82292e4a11c41d783cd07be0da41a88413085a2e6438f8a27147a28ec67d8cb91a025294b6880d7028a15bc6978d02944f2104191860f29ce25ac4b688f512fe0c7c6828cc3144e28a466294a51a7f15bcb684d2f8bee063c9e44d19906a20cc16880b101b2082c07581432e79341630788412bbe0bd4ae14cd9890a58045a74a73aa0629ca60bcddb19b2305c24284830bca2a7a66cc71f0e36209c6ee94290ade336260fc4f50bc9305e54694a494e71c8407c881f0e2e5c941d78a732fe661ec1e68c1f186230b461084490f0e20ec31c981094e7207c11484712e4a0ebc390809901f21c5c38f985d30f60da41a88c1715422a947018de91b4e36d4a5296d1107618fc224878714e61f142a88df1114e61244ac95f31bf1305e4208b99182e36ac5568aab1bea5294b6897190ade25bc4f18dfe982f210410787170c1e539c4b7896b12b2257460b8d0519ae5c6453e4d05908218e4541980114fd335ea5296d1309215442b795f32b5237da60bd7191b492f4e30797eb2be9) (ReplayFast.packedGroup 6 0x38bc739834730910fd6a1c8282838b056c38f809903d21c8440f83150dae071218ac323304e300467c972528aa540c216820f079a34246648cb7063e06340a2966311f907160ad871b0e3e02640f483250e4203e440f97bb18aa2c0c7328b011cda394409094a5038a1da42ea8e2f18860ad40c694af1cfa582c30c8e5d09e239e42a38bf2838b03e404c872103d20c940ad881f2f76315418a8e6d1ca2048438d871f038a57343a8913f06e24be20e2c09903d20c940ad881f2f7603e45808b03294a1c7c732871b0e42209c115960b1c6a1c543198e5d038a151c2208ef282d3399472885471cb9056e0ad816929d2516c10e871b0e3e02640f4832506461c8407c83f51c6a10fc36b8ccf198233342a483fd1de60954a48808d01dd0fd604c81e9064a056c0b494e928b61c7c39080f9119e175421f924705b24be20b4c15b0e3e02640f4832506461c8407c83f502d2307c3e086d714562fd46678a2d19823334a52820f0186152430687692ffa5fbc65d47c18e3a03e436d80f902b605a460f83f50e3e02640f483250e421f042ea88cf05423a8a467c8cf197a39542a58e48919f398c72d85471c9d2286a4780ee8f831c6c04c8721106a209c419882d27da51ba29dcaff15da1524578416987ea056c38e871f013207a419283230e4203e4416816914562f245fa8ccf145a529429d8cc117320ebc39e89a88a77035c31f8121041e0c94191844b2c1618642f78ccd19aa030c0c784dd037a225449d895d10d614ec8398145093a334cade8cae8bab1c6c16782d1086a02e4c3c416987ea056cacb86d702d207a43908835104e20cc41693ed0e361c7c04c8325104e207c15682a101de5a9475185d50f8204849f0914b05ba440a3e0ce611c9a152c73545d59896311c2b5c54b18a505a636b871b0e3e02640f483250e4203e4413882d0ea205a4b75856b0f8203bc04581410052043c08685d529491f0602380cf004205023a8d1af05da0b5c86c96a5248d0ff6b74919305b245a20b4c16902420ff22b5d7e921e25a94176906c87fb31246258547188d05a67308e570a8e39320adc71f013207a4192872101f2209c0b4815b07ea0ff45838b05195a399c62b94a50dae22843a88e7f1cf6397c10b8e932ed10ff62b5872101f202640f4844b06460c940b4815b07ea0ff4b1b8b95027e228438d871f0f821c54467943d1982333c66685490edd233e38d80f9013207a42258323064a05a40ad83f507fa04fc2b587c10e2a032c3909637172a087438f882d0dae233c77981db2dd607e40fd819701e6523c15782a727460de41d58683069d233e09f87c101f24f5c46783730b611f0610e96ed03b115ae38d80f902b602640f4844b06460c940b483f507fa1c543909637172a228438f856b1de61f0439080f9013207a42258323064a05a40ad83f507fa58dc5ca871b0e2a15ac9cb90891de6087438f882d0dae4f5c46782ad05420aac07989cb0402036c1dd83ab2d9e417470648cf8e361c84a3780988f833304398cccf0b7b152466643fd90761c7c40f8c4b17ea280450194a529da314c10b83fd0b7a25aca7397fd0bde17d42a58c51188e50a404b85db83de56722deca03140252943b6871f189618fc38b9619114a30f43e183471a7e31421fec7850f0e313c61a83433091056e1fa81690e361c7c04c81e9064a1c8407c83fd160e2c146568e6718ae529436b821d1ca6056cb058e350e2a397c2b8c5470ad63bca0adce530e3e399c38e8717105a39fc4208217029e152c73a97fd02b625ac2b8893b1cf655d472f43fdab2e0ff22b5c1d5273e03bca47908487fb02641fe841d05e60b6420981e9064a05a438d872101f215acb1b8b950e2a49422b5ca01140630f439894a487fb02640f4832502d21c6c39080f90b7a1c541fe9637172a15ac15a87c524a2493c38287e71cb656fc72b43fd9076313462983fd189116f604c81e9064a1c6c39080f90e2a18d4b1b8b950ad60ad4916925103aa0bd4849456b907638a47168e2b07fb1c143ac981682d3565c0b441c5868e468a0b4c20f03521c6c38f809903d20c9407c882702d21c540e283fd1cfe2bf457f8e5b1076185ca5280c30e0a549c716856b0ade069c2f69117263a103c2088359301115ae72d8e630c6239dc278972287fb071407c80990e4207a41928169062a083c38f83fd160e2c147338e5f294a1524061860d1d365ff473d896d0ade50d43b696d129f20d1c71843fd9082071407c80990e4207a41928169062a083c5fe860f29ce25bc4b6895912fe34142b588270b7a1f04a52820f1082183ca73896f12b215fc3b697190bb60d0cb68984907f915ae413856b0f8312142418afb2e2e2b222b5c3bb075e209c2de857f294a1db42b585db02ba0d0cb6883fd8aa215bcaf98e70838b05a404c81e9064a071473f8e6b07fa396a0e2c0f901321c840f4832502d20c540e245bd847a08fc57c91a3158d15ae2bf882d0eda5e3c2ed43158e361c74209841b084e2c1c5828e310e621a220e2c20f0e361c7c04c832501f2209c38b882d108207147308af315ea39bc06b94a517fa183c71594e712de25ac4b6856b111e233c4bf8d05068e39a40d3841105665a9468c831501de07c412b8071075a573c0a28e108ad7209c41683af077638441a1978f03f207c4b5b41c59082083c0908bb90c12))) (q (ReplayFast.packedGroup 6 0x1dcc36d4db78e565b7c6db8b5c9baf0b8c7ad4b6b96d6373e82191d31b970a2c8bd4dc9a51a4a0c26290429b5736ac94d4dc7a53e0b8c9084db78e3e36dcb67843f2871061e03d818699bf337c2a48ce29b87292c2ed80f32d8a01a26e0d04b230e0a2c8ef4db78e3e1204b67801d1b6936ce3bc8db29b6b209c40f880902e636ce3b594a49a7f105c69f4db187da0d44bfc4daf80aa21e26d6c2e32741369602a8da486330c64ac34daba08613249414da7903e20b4c384da58d2221e26cfd0f102ce461a43cc02f10f136569bb858726d5351e9038d472131364e01d8593285d364602b8055239936361ab88089af31a44a0d4d478dc20ba4050957b018d2c266a38c5290d3565c36a808f0e3e1cac36b88691612523c94d93991ad52c2639586d70e3e1c74434970701261b54047871b103e5eec98e82af2c424a9c94d9283251a49a46c384c32f0d21a6077871b0e3e4c74acb86d5011e1cac36b82850da25b7c434876b20864a9c94d92831b0e1f042648b09294921a680694392d9e410c941928d098a4a9c821928d25524a0c94980570d1a21a2600cc011af1362e22387569b13602404c4d8789fe144493f4d83a4160b8c8b94d81a2ea0b8c9064d7b987e311c6a4841b1c4d30069be921705be45f25b5d2a7252630042829282944f2dac5134d79a41249ec17191709ac758ec5c64beb904e207c5f54d5f84262f0a4b8c9712ae5351e716841b1aa935062fb8ea4987f30fc21084171a7530fe6068415187d34fe0c68ecc9a3308e4128802a9a1358ecba28b9c9a0f10d42074b6d9a0e2db2513cb77144d341e1e08b629607005401180ce87130e245814d05a28a161c8954d03831e17dcb5c4c01a2f6474c94190430d2e45b25dec3b507822ef21c4cc0107820e22680d2a525064a4cb4e92a299f7559ca7248598242216267cc8450ca6509c4864c4199f2310420a8c1899f3108420b8d4297cf0f3cc348be699af43bcb8d91b49993108420b8b8a998f1e142dc4c7d890211fc26c4b6b96ee08541088b6a987330e420c8425188130e6723841718f926c64d887f496db30e41d98b6c97972f2c1a74cc5aabe4fe4aad4cbdab8e18c2581cb0313d115be2b78634996f1d6430395ba995f01741374cababf24fe464dc83b2819326608e816c97e7210c5f94c518c2e18043098ec2989f17e43ab48c187822302626c2190ca530be4bf87ee831721040c54c2b8f0e305a613c135070507a619f81e90819308e3c383b51705305e421973691b70c0c46d4c039136070a5f1c4250f7d22263f6842a8f831f044448b0d0a9a2c625ebc87d018d2ec65d88bd717c6151c5ee4b6396ca0ed45b14bc3831a331a5dbcbc3076a2eda600c389076a27425f9c83b1cfd2c0e58183b315812fc6307959e979720d441981112f51068e0d19782977308ac5dac0df01e104ce09984cc975f00f401c9128975b210c2304ba998a638b420f8e7e974717dc72c4ba18ef6202a5ccc6bd097d2e1606f853e9707210c7fd48b7805e22da5c0c8432ec52dde10c8213042e2d925b0d24f0606480a5aed05d2f4e418a580c1f12e5921a6282886895e760d4af04a4b83e25fd203fc03d00fd289e5e5820f18a5287e9a0931926ae5a749ae48898a96152458547c196422cc42a38b148ed3476c181921a8ea31a3c43446f78dee13d2398c6310b5d066641a883302b702bc056820a80d301a425d408f811e03e40ad8199012a1c7436d41998e4202640cc8325065211540ad8223011e20d44138833105a565c660871f0e36328cc0f875127da1da43b741cb815e072a0ccd5970332023c0ad881f2fe203e4b8f943d0132088c39080950e36607c4138835106620b4bd693ed0ede330439883231b7e1da62a4848a8333023c0ad80f9103e5fc40cc825500861d4607c943d01dd1756b83974e83331c6c390871f013206643a845738172082a0ccccc12f6a0c8c0cc45718646370a1a3c14d193200aa0cccdc7149636fa0cbc2ef245d023e1a3815a810f086c09a83e52906076c0478087032e06640158239047e0de20e3c1c7019d0d1e04983e529b20804a11415bab2e0264390815b068e17545c0881f01322dccb92857310820ebc5b994552fe610b4a8183cd0ae22ed45b08bad1742084cbb04573903e02645b99725075e51542169503079a0d4404c8b732fe603e44208571139a273ca5298490ae517565d98323170515ce31c809901f21c5c4208571139a273c5da8baf17462e84a528785088e1f14c2788a68ae30c8c5ae8b7717fa2e121a3d59701325f9c0ad872130521c7c5d4871b106a209c419882d068e4fb4077935f2d4a0b749234347a91e1d4218acba7064a2f120f4c1f9075105a637b931c82b70264390815b02d207a4bf9982683d305a40ad871b0e3e02640f483250e4203e440f97f32c6e2c0c7328b011c5e2e54a5282b5062a15cc21f876b23de39742788bf31cf10c5673286d71d02394420e87c5062a39f4ae6821711110c56b058e5d0e2a15c20e2c48508fe169a0b4c15b0e3e02640f48721103e0c540e2815b0e3e02640f483250e4203e440f97bb18aa2c0c580820f294a0d1c36b8c1f0ed205a473e8e5d1c5e030c306943729f10d1e36b809903d20c9440f97bb02b63a0407c8b011606529438f8e6518aa07141a395971cf90d1e1928e51041e1c5c41e8bfd029e) (q (ReplayFast.packedGroup 6 0x1fba82ac84f10c93ebe06b94ac9f5b3ebc7d6820a9edf3dbc7b693ec8f1f1e3c3c68688a037214c1f19466a0330f74a8e501790a65c9237cc3c129c901b610e80df00da03c21f9c02309ed01b680c901701be5bd438f88bb0c8e212410e80bf274e1cbc9eb87112cba1ae4a4793912752596403683f30416524c15f81cf23de1be41578f651f5a3b647de501981be5c3280bc71f043a545a2bac5752751403606f95152de9170e0ec80bf057d01b62e1806d09793fee3c885cc9fcb215c38f80df274e1cbc7a088ba9fa70374b604fab8cea19f42bd801b09753e9e360883681c7584c01580e300c60c8246bc63f08961c6446b83129f1b05440be4cdb8cf6336a529ca5314aa00aa738ce71250a4aac2c9910c9e0b17ec3ac91f28e130ecc3844ee988720f84b5f4edf8d921b3c3e64ec3908633ee10c8cfa9d43209c40d872e9cdb1b3436387cc9cd71b2c36887cc90a3089c42891249cbb1a5c2c480ff2c4d3636118828b00aa59841234c39890236325d4cc391751369e2c98b7c9a8f1a547f2468d8d1a3b7a683c0331e09233610c88cc99a317c49bd4bf390822fca608c7d31a0d21a64269830906b0eecbe247798f2a33423b3c85129d91cf63cb8c108d6b1f5c3b346218fa21882256c79d2f45122e362976e88f31d54a0b419988f212b20b9c73d0332122c4348da70d6a1b6c33886731a8e02240b982230fee03c40c0812b2bfd05ce2458d470112088c416886903321cf441a88331b4e1c846fd8de70e561ad436d8173291e039cba693f10ef1351e41688690916066439e8da70e4237ec6f3872b0d6a1b6c0b984350d3a1be4a478de10fc25d6c73589a91a8d33c66788ea11cda3972750c3b1077e3882736c3b91c1d376601f8dd89a8f39b46fb926d22de498484c803d0a3e541c6a386dd05a539b647580989cd71cf473646bf8d7e5e22725c6bf0e4254626f3d315075600fc3fb4bcb86f220041bf47798cde1de41c1837f086a2f2a6ecd4e9019d2fae8f88289233d1cf60cc8de1091602546d38beb10d226cc41689a930d220d441986b50d9e5194390873c9b1b1af43444beb8332369c7254bdfa0be2dae75085110a3213fc85e476596d62f7c3b28e5c97bf0efc1e18bc6972b4c9c870850726991d961de8bde83331c745f5886903321be63bc8dd883331c8439586f91cd62e5438e848b0e3e2facb8387e11b1a1e840cc8d892c421d926dac0130036026a6c6c72b0332565c38f8beb011e1c8437c8b951b1a207e6b5929a83332fac2458835104e20cc40f803f01ce03a473681770332082cbde80ce97d71c84a8183af0e562fac5ca86f90bde565c6f387790ed61dcc1b4808f1802023c38e871b1b6a1194c054de78e561c8437c8e6b172a122c26086d309ae023c941917b1bce37ac5be4db594a229346da4ec18a1e13f493f47658eca3afe9418e69a536130c9464d8da73a36349d082e1214939867308e6921b60b848d84d179a5a096468b4ea3917a242a750cea10a02144c9894ea1a18a13ec8694e93a6323a4628e90d8803b005400e809a9d030194b674e7ba1b24d0428393188ecb4aa48858765250539e60b894eb08b937ee0318dfa9cef18043068ec09ceb1a5c01e96969ce741fc27d907c8ecb1a4c01d859329aa1d92738ce71222216348834e718b22163c9444e6d891603a441a883310d200fc04d805f104e207c73697c7101539b62458869007e026c074883510665df2725c08f24d1391e7258e469cd7209c40f836f308939a6730924a9ccf0d4c1d64e63831a035c9e44e619cc20b8ca924e61a0fe0ba48b44e5580ae21e2678ccf1199a0ed46594dad990a2dc41e08c949b1b36b49ce4b95904e207c1b2984a8df3209c40f86f9172a10d46c68cd69c9736b48b582e92101391e92890e305c246e2620c51909fe433a584cc41161138d6580817e9c5f02acb354e138d2a36ba702d0b7232a0b84916448b891603ba6f0c229087652023d5c29705164782245c7ab09161b4c0474db3829a46725becf5d0d2e00f4ac54b6b96fa33c41e08ccc8f571cac24584c110d2209c40f882d2a061b3c2ed8a4b287a1b4c5b5847f1c261eacb248db3101a2facc3483751c091eae395848b0bb6292c5b58e1308fe1b4c43486cf287a540c2608827103e4034404880727022c0c3d58597294a5b441a183511bc1384e39088691c2538b61df83b91a49385614b902496d73854245872b10d21b3ca1e871f0e364c745b54e2b844605fa5b5c4c116d538564348a4b0bb61c84709cdfb106a20ccb6594389c1b03fc2c48e14872f0e0c1cb83809c0b060c6f0c9a91bc128b651c8a25076a28b2700d05509f614448304dff89f647da6fec0dd29c137ee35f827e9bf300c4a174df7a2fe1a5434b92889beb37d480b90190b0e406a6facdf50b2616248344df5a0b6162c82b4daf851636ba6f6c7390ec537ae90982e3254d37a69418de7a552164c885473580261cd26dbc7370ec5122e43495030e561c7c39095891b6e026407c943d09161dba6eecc9f0a965ed4651c3251945122eacb8c9f1982233c2a68325091536de38d871f0e561ad44348ddd0db61dcc98e87211b6e4034a1e96df287209fc5b54de3a08a407c17190289bc349b48e3903722de36961458da49bbb21a439086b50e5605cc21f943904fe1c6c38f931d0d3a1a7c6db8b6a9bb3) (ReplayFast.packedGroup 6 0x3cec01e80a50b263c7c2c38ff12c8a3e4c3478f4d0dc20b8c12788a9277a03d41e58eab00163bc416243cb9e9a080c10381f503fa0e1c1b38fac8333043c79d803d014a161c7f896451f261ce43aa868f0e0211dc7a682331056113c411845308261fa417c8861101222a445680f5280a3ccc7ed96731eca1b841f883390cd2098c6dc410f814a161c7f896451f26164c78f858d1ffa1d543808f4d040620ac103882303ea07f41b888091f7a043c77d963d03a23d941b583f11f5a0e1c1e5410f814a164c78f85871fe20dc47de87e92c8a3e4c347851f05fa043c7ed96731eca1c3445f962c821f02942c98f1f06e23ef417e80370a3e1fa40518f3317ae2612052c68f08ee113c22980a51eca59c47ed86df0a0a58f477d8037136a028c48a891f1236248c443897d09d63bbc294810f1e3e252436f8f4d04663b3c22181911f2659147f8873701fe158c6db85d7033219a43b081250f0a581c3f286ad2cdd064607a82330e7203f4334885b04ce3aaa087c8b31e9a08cc767844327ee3cec1af8f930e7219a435986b10d5a3f3cb8a8edd00aa003408381910ec21d8c41d87e30fce24ac4bc40a5814a043c7f8851b0d190296370868f1d9e3d342218f1f0b36147c4da8dd7014a3ceca378f928b373c7c370868f090e3b3c7a6844300f23e4c052851b27dd029607e8739007611dc1198915123e246c07a8669110e02944be8eab067a1ab449681250ec21d8c0c683fb041e5d6228dc5111fd1043e08789810a3e141428d8efb1fb63ff42f0859b2cb619f42bd49819bae3cec34789811e991a366eb8f3b0d1e3d343468981a21a12547be830327764ef44c08ca4a21b2464a028ca58dc23df416e945106e23ef2346cdd71e7651bc7c981070aa21ce437087550d1e121c23b8f4d0466114c2268f1f0b5a00ec9f78915123e246c07a8669110e25f488686b1125a049434687611b6e098c1c3820f0f422e0c652546f8dc21a3c24384771e9a08cc1af964500f23c7c7f88037014226d407f8737122a216c9de866904ca5b32a32c5870b1a3fc42f08ffca8c719dc33786daa81b432426190c09d9b1914abb49638e4237624a0c0c31d99078e26e87cb03265504a06896303c6250429b544d8b625b8c2d654418b3e1a9c24d4f758d2a3dd2a1bc2a70e560c82a18c21d03b550b65788a31077e2cca8bfc04122fd50a60fc840c93df215c4f75421907e063c3018ecca82f17cc26e940ca82b1e5c1a183aca81b1944ac785dca7fb1f5cc2a53f9845257a29b3c3cd21d3215cb9243118e2e023c1884573859a02d42b950dd85120a2c81b4e159c2a471a19cc73907e20ce2863c83b2fed146628c90e9218e144486e49db95da2bac01549d993b62764015533182de0854acd531f820e44328ccd19928e2469a8ccc5010a26466228cc5190a26147c9b34519a662146498f539f905a37ec1d54e3f864e4e7a708c6810ce61c526b1c3bb1c221d6470b4d3d9ac635dc20c8d3c9ac7108c20a8e3e9a1334246b1534f88660b3288dd2cb25ba162488d50e3a882146428890c09883438c62093410a1a4362871d35f21c614049a74dcb9b964c1a9f8c45310aa1c8441b53e58f260ea29f0c34107494f2634e86b909a21b6a9e2c83f10760f1a527cf4d0466114c2268a4f1a1e4ed6130885aa74b0d9c15f53a384d622a400488b504d14e8635c84d5055a1a7c36d91ab909e1cba684c4551a110e4e8a593290b124daa0f0c841077209648d59721132e07841c947798ee61de29cfc3b104b2471a386c6e10e194e766308ea90c1e3a9a8cdc051233509b6181826ca72f1a54b578db6a72302c49c1c0472d2942e63ff880121713e8641e8fa09b974cfc2c3933684db0284136465d851e372a136d3830cbe197413682c4a707092c76a88a90cc64ef41624ed59daa092a9bfc48b01ca42229bec60f042656ea4afc5fb137107c60f8943092af257c4ab537b842654029b9c35d27e5069630c8654834306940d051b1807e46c205bc0b709e94d360a9821b02fd077610e81dca62708a423552b1935a266cc2948c7876a231a237c3eb044a11ba955c6b92cb11e6633986850ef906860d0802a8ef3211cbb844ef8ad21de4acc85c9104a1e640fc81570d1213bc2f652898e3e49421f9c3f30d1149b6b2180eea4a3037c45d453f8a7a14fc41682010b9d492e3e885eca48b14f429f88272b4d1f660d395388fab1f543ec8688a3ef1a542c187eb1b6d150e06f8542a3df00540138140a3c31adc3ca8688928b19f42bb4925928a2492497c943125d44460239110a36b0b8c7ae51b1816600aa8cdc6a9092d251e05680b3117521d603e8875128d45fe087802aa24b1e44a395111839e53d2886c73f0675441e426846ca1c30bc41f8830328ed436e2c08f5a85830a241c38247058222a43339686a1a70864a7d4fd388a21e4c41b4dd990aa53fc7e98865274e50b4b6d8dd91e4926ee0a989bb29b142260379088a1a31b343638688a18b03e49d350bda7060a0a84cc67f0ce21c52844c6c509754216a26824ea0e71e642e6505f880a571218ec7212796417c18e466d8cea19b436d5069aeaa4f2a070c01901c20a049e550638e9a1d2441b50618f2a20dc3a685cea0bf038416940699ef61ae4034806f2795417635d8280a0b74e941ff4743928a24623a0c7430e8220da82bc7c30bf6)))) (q (q (ReplayFast.packedGroup 6 0x3f147a68203040e07d40fe8451089a3eb40c0837f070e0a2468486a719021dd436c8498820758f47b2805b1e7601e616b8f7c80b701647e28203040e208c0fa81fd08a220c4226837306e20d947d681810f7626a4684805b1df658f47b2807920021b5cb4c407985ba3df202dc1b51eca58e480082f51ef901661018207104607d40fe84511062113402c900100b658e47b28079020606641b983651f5a06043dd8d09036b0b6c7be419983323e4c0818f1f00f202fc02c90012c723d9422781f503fa3ef40eb82e503660fc4604419982063c7c03c80bf00b2400402d96391eca121c101844f040e208c0fa81fd08a220c422683612c8a0d4c1ac90070b5a43ec7d681810f763ef40eb8c7105ca06ccb468b6282070164800805b2c723d941b88fbd0406081c0fa81fd033101e602c900100b658e47b28203040e07d40fe81031f7a01e40ccc36b024501e602c900100b658e47b281031f7a080c10381f503fa01e41b681239db23eb203cc48700f20164800805b02063beca4882ab06f9040e24380791f26016c02c90011df658e47b28f4d0406081c0fa81fd06e60dc41b28f0b200e3c7c2d88fad0b260e1c704405b9e7601648008123007a040c02d8f9306ea3c7c07e96391eca3d34101820703ea07f47be8287060609ac1c383691f59048e0818f3b00b63e4c01e869700b2400422784531f7a066417b8123049e22c443e825b05ee093c45480f5277a02841f882c71dc251b43338ff11fb60cf43a285990bc203dc2bd41999e76016c7c98fbd00b24004081803d090e3d34101820703ea07f42298efb057e23247b283f105be0b041b78fac82473ff479d8103007a1a5c41581fd05ee147412790db2dce22c47f88f1f10fa1674b4585eb2ce63d92081cf3b00b63e4c01e869700b240047678f4d0886401c39c81b503323ef417b8f75115222bc9de80f512fa240c09187e10ebe040c0d8d6391ec9040e39c83f10672439ca3b833d085610a41c5838d0dca1ba4185810303623c32091c03d1eea22c448e88a9277a016c7c986971e9a0904a008fdb2ce6048c7b24241807a3dd4458887d05ee0164800844f08a6090412dcf652ce21bd416a8fdb013a141c06342418afe1a5c01e8f75116224741208ffd10fa22a49de82f700b63e4c05083f128da3f6c06294652849066602d8f93200e00f434b805920023d34101820703ea07f4b1c8f6505c2093c45480f50332164c78f83671f5a0e1c1448eab1efa0024136419980b24004b1c8f6505c20662120c58d1fdd06d679d803d0d2e016480084871df60afc0da8fbd1e1644441b38ffd1fb60cac2c68503186506d602c900108a623247b2805b1f261ce401e869705be25d41f888a9115e3b849de897d1fe251b47ed86f32cba596ca32967f1ff9048e8708f7c80b759147f8805b200e161c243807902460d6c7de82f703333d6c2898fe8824759147f8805b200e161c24380790d2e01648008203040e208c0fa81fd08a220c42268f1f01fe3c8c7de963906a23d947d681810f760b8468440a58782358a02dd6451fe2121c03c86970eaa0d8c78f8edb0b120d747918fbc80b3121c052900700b23e4c1b0964500f20d8c79d8ff10a3e3c7c17d85891eb50166052900700b23d9402d88c511c2048c79d83731f7a0fc47a68203040e07d40fe837706da3c7c7d680fd070e0cda091c05b277a22a402c91b51ec9016e02c8f65014a401c02d8f3b021e0dcc7de410f8dc23d3417383f11e29016e02d80bf00b23d943478487048200f417182bf049e22bc481810f0352073c0e88fbd1ffa0fc4444410f80b23d94171868f007a093c456940500b602fc2438241057e011c0529007021e3ccca7a8fda821f0b8c1ba8fbd07e21fb4770946d1ffa3fc47ed85e10b39016e02c8f651df6016c79d82e90a3e1b8434793dd27ed016e77d80370a3e01647b280a5200e016c1b98fbd03660ddc78f405b85d23d34b178877277a3bc4b664059814a401c347844f03ea07f422996711fb6141402c8fbd0246016cb1e8efb021e075a091c0372c7a3bea02dc0591f7a114c22796711fb6141405290070d1e016cb1e8efb021f043c1bb8f3a821f028c17e86df27ee541c45488b1124621f427580c90ba2107c2ce8ee11fe1016e02c8fbd08a6113cb388fdb1e3e03f4b1e85050dbe3bec17e80a30366032443b887b10fe248c9ef898709d6049c79995550ba215fc3f086331ff90166229844f2ce23f6c28280a5200e1a3c23b8f4d04661144b1e8efb006e028c0878f1f01fa01640cc88031ffa06d42c78c25186e500413094f080b302948038453089e59c47ed8f4d2c7a3bec0878f1f04ca14147678203040e110c0fa81fd03520da47d68387058a016417d83731e7501661c380fd014600dc28286df0d1e11dc11980c910ee21ec43f80f5124619a442d93df11e2261c19b84eb1dde1f1c39d805b00b2096c0918f3303261c640b293c5289d0996229844f2ce2043c78f80fd2c7a3bec7ed85051e9a1acc7e783cb04ce099416243cb88a6113cb388fdb014600dc28286df0d1e11dc7a68233001a247c49b84952d6a12442758eef0afe3fc426085d10a523eac16742c588a2114c6d14199889e1134220410f814a0dd480340a5889e114c0878f3b007a02947b296712c7a3f6c77d850501464fdc17d8bd7116102960cc8fbd021e) (q (ReplayFast.packedGroup 6 0x6d621c909683634b6428892e0816f037c05b4199a3be0c0c91141918e720cf2093d6db019d048e093812282cb143c748413b827605948a68371260505961bb8373224104ee8dd919506ea43c2093c4fb0a0e4362091d3410a26433a05ad64f059e02d4190410f8d2e59da081c71f173103ae06e832081ab1e442e540d389ba063c4c480c30bb220543e387c90a4606f4292855f0a6e14d4347803b01a6035425540a78dea5b0a052c1512efd028620980a105d65c02050c9ab22fa0bdc852409d8f3a5fe2048c4b50a85021e02080632c620a9ca4e809b298a1b6a03cc2710641016e10081f3012204ec0bf40598f264062028c1452d1220d2022c18d083e0702019c85308dd004e7a68203040e07d40fe80451f2659147f880131ffa00cc7de80511e3e0d7c1aa83631e763eb4803828923ee1a544c988b300b60922028c0331f7a004c7fe80451f2659147f8882b104607d40fe811d036e16140ed80511e760d84803880b0b563d4a028c0451f2659147f880131ffa16140198fbd036e03fc7a68203040e07d40fe8039024e4f7c44288af132247dc80383571f5a0a2402d960c806707f40228f932c8a20ac00985e91ffa07d441186591fe23d34101820708a220c4226835906ba0d6c1a88f3b200e3c7c2d58fad0f761a5401c858301fe0a249cb962727c61f84301860f014a3b2a009c0451f2659147f88ecf1e9a080c10381f503fa1144229844d0026401c39b80331f7a0d641ad83511e763c7c7d686950072162c07f828928364e5cb1393e3115e058c0b2824d12fa15943b087c3031e1e943d183bb078236841848f7c8067004c80380451f2659147f880591f8a080c103882303ea07f42288831089a104c019805120021fa403c8f1f010e3cec1a9963d1f5a1eec0c08f6505ce3422043c7370b160272028c013006601647e28413008a3e4cb228ff1200e3b3ca01969f1e3e3d940288f3b07061a5401c8975075e029a028d69f1eca01147c98203040e07d40fe80ea806701442098013200e01147c996451fe201647e28203040e208c0fa81fd08a220c42268efb010e4004a018f1f03ae03fc01981b31ec222049ef88af1eea3cec1a996391f5a1eec0c08f6516da0b940508a4e810f004c80380451f2659147f880591f8a341c78f8079ad0a19bc2d04013808a3e4c02c8fc5089e11443a3834f00265102028c413008a3e4c02c8fc50406081c0fa81fd08a2113404380512c920d8c1ab80790ee63bec78f8fad030206cc5b68c3480a3021c3f0841300b23f14101882b040e208c0fa81fd08a220c4226880928063c7c0818efb03ae06cc61a80511f5a1eec0c08b6c8207401c0228f932c8a3fc402c8fc51056104c411880928063c7c2c587370fc2080c10381f503fa5a7c7b2809d1e7603ae1a98122813b1a5401c87632c463b9a043c413008a3e4cb228ff11d9e080c10381f503fa021c7d6835706a60d548038f3b1e3e1a5401c858b01fe3c8c77d80a71dcd021e043844f08a2113404e8e07083a349204ec4571ef9021e2278451089a385c70584151a6d01e6b24836303ad01460228f932c8a3fc41ab835306aa401c79d8d471e3d011602c8fc500f23cec35480510b423d340fa81fd0406081c03c8f3b00a20dac7d683871062208c1bb87bb200e01147de80591f8a11fc415844f08a211347fe880b0fd6389470b8e0b07820efc20b8bc11972021c61d4051808a3ef47a682331056113c41181f503fa11442298f1f01fa01447fe81db036e03ac7b296712c7258f47ed9001101a3bec23d80a305fa1fb4019809d187630c49da887681d73d3422784530205014678f80fd00b23f1403c8f3b0d5201147de8f4d00a258f4b2493811eca401c2bf859707e21ce47f8833d11c6237c4a788c31eb2043c2e890012cba3f6cb538f7c80a301e479d8045066201647e2820703ea01441be9201055203aa081cf7d07e20c0c61040519e3e01147de8efb036607d40fe81d700b23f1403c8f3b00a23d34101820708a20db42cf8fad299e0e1c80082fd180d027605181b90a16032203cc0451f7a01647e2844f08a6016c03c8f652c7259c4167963d059a40047ed86dd1df60044348850d006a541cb4d87e91ffa51048034079808a3ef402d8f4d089e114c1f88ef11a19016e17c82df03624002022c0591f8a3d34101820703ea07f402d8f3b008a0dd41b38fad070e0a2403c9001013a0bec1718eed1df501e602d8f3b1e9a07d40fe8203040e01141b38fad05120e1c1ba80591f8a0274b1c80791ec9027641888230f7611442268c811a1204f4b14404580b63cec02c8fc502063bec04e90010d4658e47b282e1008a11ec7ed86f30e2a29644028fe90a2e3ff2022c1031df6016c79d809d200258e47b282e1014201647e286a31e3e03f401c8f4d0466363476e804503320da480389831152216c02e81b51f9d02760818efb00b63cec78f80391e9a113c22993f705f61a4445482411eca59c416782cd1fb61b74008809d08f606640c88369200d090602d8f3b02063bec7a68ef1132906d62698496820701647e2804b1e3e03f402d8f3b0072113c226810303320da4803873913061a5445488b1115e22144be81b520025684785857f08f2594c09341b58e7258f47b280591f8a012c7a68b750dc23ff40ea94f5019e3f6c04e847b0321066679d833100b2) (ReplayFast.packedGroup 6 0x4a5c3d2c2d30d1b1f643468afa844b0894aee47a3873a0a023c1c11d1c851e062418485031e063453587d914911d7e4f287d913a51d36241848515961f645894743957e3b8c5a1473b9dc62ad2394c1f32ad51c2e420864a887b120c59a8b4f16ae57dc594421f843e10f4a4046ef93f63b8c50646ed903611c2374c0250cfe209c3e982d327811b9624184851ebd1b6636c86030c1e2d2236cca110bea283a362c6c50c2a183c59d46c59416181c50846b1927625ac32646ad827e16ba354c5f303c5186e30d85688d4f107cb07468d8052007c012801709ba276a072c72901c919be56487c30fb22bea072c481090603942a245e188fe12142f045e38f2260d22c5c58b0d0619c423f84850efa17869b493270b0e4dd22ecc481090a054c2e4459988fe12149b493270b1245222c5c5690b162d242fc8b208b1715a430285f1163d15a60ce85e68a5f18442fc8b4e8997132c505451f88fe120c4db8b1a899707740ce8b3903362b5c0fd80250cfe195c59d956d15ea298c16988cd296e2a5a0eec1dd1676132ca2f8af489972c6c2f38b390a3e2cfc2ff84ca8a3f0774a748b3a865f2dbc3e983631015077626689df0a3e14bc56b97cd16de2ae42b48af503ba0cbc422858a865f1f4c197458b8eaa1dcc59e96f90b1515a6426821f0ad114be26689df0a3e085c2cf85e7167218ec2408483088e064c3e5859915ea2d44426901b01aa28cca338b3d023a0f0c1e6836f108205b4b998ab91016222c4478787104e21ac453853d0a5e2caa2ccc5e7167216642d0c5f31635166642285e716721f2c0c98447099a277c28f82170b3e18eca73896b12ba21aca9081730b31167e2408485028a051c22145998902120c06885451656137458d451f8bce2ce459f85f50a3e2cf480d84cb15e9147e28f8ad70bce2ce459f85f5099a277c10b864f12ee2444bf98af508320f04489451f8bce2ce459f85f5099a277c10b851f15ea406c59e864f12de23a42c5938529a5162e198833f106a2ae22b4d6c928cd147e2f38b39167e17d426544cd843604d40ed44cb967e19c433f8a6316361c542118705260907760ee867f075e0f041d983bd167a2ae45198793067e0e9c20482712d4912d619f93e488872ae47718b36865f212440541658f86535c41d875912ba618a06ac21f0872076a016c4d52d460354229842b02ca00b442788370bb252fa016c4d501aa00b421585e30b325a8c24080dd297e3764844842f0a2e167c28f885710922ed410e832f1b5a0aa2197c4d500ca1204b5180d5085603742cc85e3297e10bc28f809b00861b14844859f29664e620b2c6c1096a5c1c21795b4805b135406a85990b42422421785412ff6135406a85990886168421590890b3e059422996a3085e12d42ec8837109e127403893f11072529c345937f10921504b7680650902178c28f809b005a57545da820d043a22ec26d829304620acc1809443081a104c12788a9116222b448e88d9280a0cbc2658d651ad25f6460644cb88c2242c4cd89291212133426584770ad22e0c40988170f021e0c33486ed0a221c2c9e384948ad3366414dcd9d2fb2306a0b2c4d50856035422996a30b4210bc25a85d9106e213c9e484d5085616849bf908901aa114cb51842f096a176441b88bb109e1504336948f10ae212441c93f10b32178c2c5859f04ae110c03884810a3e2ed410e820d273205945cd8d99183235546cd83c32f363a8c14d416582ca539c4b788bd05360ebcbfd41658bde13dcb0093e90ad2467c0b28d6c8bb310ac2f186fb0bc11686a5f80d48887135406a842b0bc6114cb5180650b421bd4221884f106e1784ada80b50bb212ea2f0c42b0bc61664b0984810bc1178ea05937f278117869bf86c5085e162c72282d28b43135406a842b2d46168433a86c10d8a0c742eccf87281d168626a94b28b3f56d421794b501ca1664b5180650902147cbc6459b883232da2cccf972b6a12e22c5d6a30902147cbad455f82a65af228fc15d0a3e4f9a2a1c7fd0ff220da29accbd0c69148e3a1854e8a3f114c11180890416045c05c80e28a37215cbf845178e5e1ae4a5944ebafb22fda269c33f075912d6360879d2cb107863c381e089570634306841b01864dea23dc4192c1d11e62f9860d0c0a31b206ac0d50916135403284810d725c5433694b30856596436d80df25124e8433993a71072207441188551092215c23c978d137650aa23cc0df01e2083410e82232eb61c8c656980908f6379c04e83af06620cfc15484791aae302c6aa8cab1a7111ee65689a9055211e46ab8b8d1a1e5fdc6924479864e11be60297d91a39110e36087912cb110ae38f8e8081ab213c26a96a300ca120435c97152cb2037c38f93cf25121e4437980d504464494078965d0bc6004c9f640d5909e5e3400e87f701e2434406a81f50e9a3b32214c6ef0de220da1e5c1651d26145c8604353828a0eecae7433981ae1c64658433799d233d4afb8cfc86570c5cac0964e86131c9c34486f527810bf619f8440858f560c10e820b01e2032c9d542c58dde1bd4a8242c1a32a0bb485b42a999263214136cbed2fb2325a135d05f08d220da08cc09d02324f9a133c12b0301099640d840e84c30dccb9a425ba1be161c872424d8a2600dc24842418c6a18c42f085ac816b1bd405a40c78146031a0dcc6932cf1))) (q (ReplayFast.packedGroup 6 0x48c73d930f0a0243020d8c1b12595142e5ca88bf261e142c86048c396421d545038413090612144018b290c624df43ec87c5159d22ee22b960303cd221615394c68fdb221424084830fda46a48d291af0a561a3452f47ed8d0619c433f8679090612145be8f5d11622474b7287ed02466144346959714be602c2a4935d26ae07442c4913e910b11fc941809908fe120c9878481260e4c6429e852b14bd21fe518852b263119761d7847f10f64ba214bc47f09022d7463e8b0b08fe12045ae80250052007c00b8c7d14a611fc2418297261e19fc3468b0d09ba1d341f782d3246653fc15a8a8a852f221463e887f1176149454581e70cba0a5c014801f0ce2009433f80170906294c16891fd0e2a565c9449455100a10c43728b150f822c345658539162522ee43f8c7d161622ec32e887f052e31f4014801f004a19fc00b848314a60c94545928929fe2c3416983ef0e9a13748d482eb25e922ee43f8c7d110a230c45d98509187221463e887f0cba11fc24188bf172a2954338867f20164e6245fc5030a3a433a45dc47f090a073c0ea85a9161e1fb42cc4889907a2f4a40bc58904b60dd4836465da99221fc32e81e718fa0a5c014801f004a005c529832515160a84a5f465d98fa205c32e9312910b31f4585887f88fe12045ae48538826115c0f3885308d921ee989845703cd218651a849f146120ae19f83a7074a2094a14481788fe12141b983710b5a19bc587465d86d60db43378e43161d0a5e63e904308fe12046e4865d22f60a5c954837706da442c934818302ce275a14bc297050a12049468057090a4a8c23f92830d26161cb47465d88fe4a0c34b8c7d208612046e48297050a39549464297803e19c433c8a2f102e45ec32e829723a649a414083d3294d205e23f8485102e0db41b592a921f616b458748178ce228bc00f867924d20a448e986db298e0a0442785250f261eec1de83612a5a275a40ad76d050e29c23fec69704951fe6872850726a11fb624184850a0616049a347e38efe1e14c1a8b1c8f8f120c242881b109a17945a7475d8d6632ba337c47f090a193687d932b229a16249b645b7958a3b8c5a345958d1a2c6229dc8572f75058e34186710cfe19e424084850286058c2e789e08a7317cc49e4537804a19fc168947883cf14dc3378aff03ce2c1c23f848109062e14578854b15da14e4501862115f61374afb930d0c52122457a453995da19bc57f85370902120c5c28af10a96149454380d70e3218e40f38b0708961a0c014801f08fe19e424282130c1a19344b5893b0a7255d424f8afb15ee1f64372861d0ca23b8c1a78af503120a0c558848910d647b41c592b48a6f00a400f8025002e2ba434689db0cde2bfc31c81e7160e1494543844b090a2bc429d871901ae1d7457d93a90dca18743288a030bde2bd40c481ef042619344b7896b12da254c49d886b286a14e429b87c715ee051c2db814913aa2ac404a93bf023a06f428385948f8f12042428ee30bb21fb23aec66f0a762bc4399c4dd0d63120c9a0466f83ce1f1c58346518906121492545b58bf21ac4aba41e783ce2bb43828a5083cf1fe40f3868d0a75079e57687e314061494543848103ce15a457d865112d624ecaba96f515e1079e3f087f903ce17443158aed0fc6280c328813f0b6919463fc84cf15fd16d63fc8aff0c1620f4337847f090a25b44bf985b0fdd079e3f18a0315f6187c57a8483090a3c4441387f915fe2bb4305883d0cde149454389c3090214f457881e70b6a083410b89d50ca21fd4b8f80ef135a2ba403889292fa119463f18a03033a104c09a81d68b6b035c38c860b107a18e4225847508fe1214328833912d625b449d88a512fe14dc35787ef09be1ccc3ae889f129e16d498b850721ad16d62da85670202041443541e78a4a2a1c3f18a03090612147888827090214f457887190fb2075456480250a4a19fc16a87f915fe2bb4305883d0fc22a1c3388a510e2a3bcc20e81e68ff31f8cad18a028fdb2ac40a289d48cdf120c24287c50cdd1f8e24095972dea2bfc109883d15da185c2928a8709061214578853b0ca225ac4b6893b286a25fcaba957315f61f6456480450a1a1a9a346c48109062e12292c5250d1a0c6c5838a030fc6109c52847e38d1a149418d8a0312c62bfc10994ff05662c1c014801f004a005c24184850fc6331456487d915f629443e1951313b51f8e18d896301ca14ea3e4c7551c85149618d80250cfe120c242852515f61f64374c2d329fd14963468a030f8e2bfc10986e901ca2bc42fb87c915d2152c326896d12721c045768a5109ba030c29247c98dd21f2440287c701ca2bc400b848315da14ec26e86d728fe4a449788a5105d6469a3e4c7c715fe039457884832bee2bb2374c6e90f8f212ca7647a58c321b92374c48315da009400b868d019e280c52880c315fe1834072853b042619fc24294bf29fe1934169896d0fb250d457d96bb01420a84a64468d81ca0c6c57880dd0ce2009433f8483090a29443d286e9160e1c84a7f80791bb20b4c576871529922bfc29d87d90e0a1a34305883d15f6104c5d246e981ba1ba43d280250cfe53fcc3582d28f4b52fc343821d2aa11a3652880250cfe120c24287c70d1a465c97b82d70f4a48ba346c483090a0bac20e91ad0d1a2b223e3ca51004a19fc24184851802) (q (ReplayFast.packedGroup 6 0x2408381050202002c24484e10ac218f4064845902ea229c4bd881911d225fc44987f51b6e53441e48395060e3b520bac78b0f0a0f22005c00b02c20004149803d0cbe092c45788f1000622a44918125075e09241238f5b0ab6139c31f80c9078a05d2051c16100020a4c72e803d0cbe092c4548949075e092412387ed052e08947ad80a3044e05e410d866f11864482051c0010fda00f432f8293049622a44a482251eb615fc2c38247115e23c405180c902c2000c09283af04920a5c341867102ea1dfcc1a82c309460f243d087850efa2aecab4930289471e2c0498a34878b1dfcc1a8b1d0fc61e2c1e442c38efe1f8c3bc8b2482eb1b8c37386df0bde0a5c4bd897912fe25cc3fa94c302ea2c843d285d9270d089624484e10ac905d60498a3c81930ebc0644125875e20e422d945703cd032611281e6814718f431d85668007112422283c48003091c3f684c108ea11fc2408483090a4c1c9879321233e04942bf84e30002154c2ac855b0006430401a80a302ea093c06488b109c22f5a124c413117505d614b86830ce211fc33c86910d2a4ca499583632cf60dbc95b80870bc61ec496591f1074e0e1c55d40c9806a08c446f824f095257ba001c4e3094e091a000c4e3048e11fc8cf81250afe08c4242932109064c3c24093070fda0a5c014847501924ca434886df0006128c000803521820744c2181750b920924161889f129e24d42b3849f09d90b0e39b873f0585128e23f87ed233e0324994869109c6091c092847509024c1c241930f090a4c8400186df0afe0a5c01484a3049e001c05188a921820744c2181750b92092446c887b0e6e0b0e95b83632655000e36f86910016000c2ae824f11b222a4250892309d90326271824708fe467c092857f090a4c84241930f09024c1c01480170e0e0b0c25390c1006a155432f86630cce093c45488b11242252443e8567001212cc26f80c90352155e58e85d90281155623f919f048e049427184a7218200d43838231090a4c84241930f09024c1c3f684750946041c2ae92b706c64cac34a824f1152248c33484a109d9129e012801728310b0e12384e30e0e11fc8cf81250afe08c4242932109064c3c24093070fda130414b8683005219c423a8679094a127c25385570aaa214c27684a3126e24d401a88f3113e430434a81d12656610c1b1836f010e59ec0b092b7259647c43d082c28e0f11fc241930f004a005c051870690a711fc241930f004a11d400b865f11be1c1ea0c90c089c7091c23f81250cde138c994865d8ffe4262251c2310cba128c24f800d10b6254445487068cbb08c4276865d126e24cc25388b3276e1c1e47c85668cbb003449b84ec89c70494337847f233e2ebc2bf8483261e1a0c33886910dbe093c456940509c61df43f0870689c71fb423f8483261e1214990919f024a2ebc33784750bc6092446c873f256e0d5c1ae911b10a64ba2124c47f09024c1c14b84a1094a1acc59691f101ca2212092c47f04924cac32e8331233e091c3f684c1052e1a0c338867909c61a4499481250b46021cb3d91f106de1ec496583a7070e2ae2092c48508fe4c84083823109820a5c00f8017175e44a4451888111520494b068161050a026a451c48508fe4c84083873f09064c3c2409307004a19fc23a80f512920cf42b183ef094e216c05582d32465138e242847f26421974083873f233e08c4241930f09024c1c3f6847511462ebc12788a912923d642b184a5094e138c33448a388fe0924995865d0662120498387ed09820a5c338867912564b2c043919f23e22facb36826e8493121423f93210cba0cc48cf8483261e120498387ed09820a5c33884750cf21a54451912912564b2c4a98249010e2faa4a9c48508fe4c8419882970ce219e445480f5263e0e1c04391f09257130414b801f002e05ec494c2af0135237e11889288cbb11fc23a87ed09024c1c241930f090a4c848cf92b711be4cac451865d225124a601a80a32ac5197623f835b06aa1972451c7370d2a08c401c898301fe22a445989490ac6159425284a71146138e271885a91bf11fc1ab835d0cbb4b2c23f865d2505214e429928291b308c434886df2bde093a43dc0f50462121423f932109064c3c23a873f020e19a419e885b0dbe1bac1f780a3125109be02e86b304de0e1c1b192b6848f1fb423f8481048e467c287d1a5098646ba123c8d90fda130414b801f08fe005c241848511be026c142850f261e4c842e9887b0cb2169c2d4836306ea4adc9748f590e7e041c4a888e511660cf4123824907de0fc401a8691125348cc86080a726511966241848516721b942f385690bca2cfc0f7881b0cb21b1243dc48508fe4c842c18585265644a41b78375272a4ba443d92828a1f0a5c00b84c1003e026c1428481090a1a5c01e824b1162247428784950b02240e99b84c326ad143e24185030a1e4d0246fc8d90fda130414b80710ce219e424080931206237c36d884f2b2e5bd4b9285e303ce24a4495858112a628dc51888610a960864422813292a7120c1498f5b0a064a4a495c481090a4cdc4308293254524a624096f508fe4c1c430890985264a0a481c7ed11c70a5c04984c10ce219e41f486da91bf11fc24093ff259523663f6847f09024c9c99d84c326b923365ab85ff16911fe623f84830ff24caa45fc47f0906) (ReplayFast.packedGroup 6 0x46948dd81070d2608942c38761070a2634151915b0d6619a47c286eb22d5002609181990002121400482f705da00d40068697072a19bc1b392fd0b0e4c0a1cac199052e007c00b825b072a13044944395890a0f1c1ca425b852e05ec1f48100801b11fc9414009890a048c1e38199046e0a5c012867f08ea11fc33c8481090600340049307261e4c8499581070d2a1d844c680f5263e0cf41c283ef05460b4c8f892330d6658fa004c199052e1a5c01e82af0011003614b802908fe005c242857f0cde05ec0a081d104b64302004c485078e066411b8297004a19fc23a847f0cf212042418009260e4c3c990932b020e1d844c6899301ea4c7c19e838507de0a8c16991f1001a48ca004c485078e021c00483958926245448f80f507290f1e39f873926d90e560cc8237052e009433f84750cf212042418485285e4d449b6933f020e4c7c19e838507de0a8c169920524a6003602e80ab00190666043812508fe12148c392cb25ba4b8c34b803d0e7e161c3b0942f132622cc08282850011048e0438395024606641ba92c6833304948c3800105d649a2091c087090a0e5496e873f020e04948c3847f25961a5c24092d5052e009423a911b078e178c3ba8b3702465e840878a331152129415388b51f0a477c93481991f05048e000926906520c8c09143c7810e120496a848325ae4b64346852b16650f16092847f007600e48cf439586d20b0a183c71526510b0e09282c3053f45ec0929195000219c433f82f3053e46e2161c0010ce219fc15b82eb05f20a7c95342b7800219c433f927905de0a7c980424b88fe120c24292cb25ba4b5c96f939502f1092623f8483090a44a42d49137228645242e985810cb1091e97f81798a0622acaae4087824a021c0bc8227844e0a4c146915a844f45ec14491d282f3021c14283310002007c33c848109060a04a6380e50a4a115419483bd25264a340bc852b253505e64ee94e32859041634b97a0810f021c1138125052e12148bd92a30d2e5e8445480f5263e0e141c3824723a5021e0928001004a19fc2428087020a14941e382d111de03d498f91b305ae4932082c087044e0cc40008297003e005c192810504920a9c0bc4105824a1204242824b236604148d2424b8d2e00f49d197a084930494242915b23fe1a5c98f82b72f41021e00f8679070a0e1c1248525010e0a04a5f4249824a0004012867f27160b448ad82d72385021e1c38227010e049414b84850766115c153920522b647fc8f48e5d06ea43f2113c29708fe089c1c2838723e2091e1538686844f11fc09d8485264212049838331052e4c7c46e93b30eba47c41538297003e005c0bcca39144a538c369809a827711fc0928909233d021e000847f0276021c0bc8687298e0e142928329044e08949414227890a4a8a112c6930e7208920bcc0870e72049423f848517d61a4c0bc8387051246cc112d31f11ca264cb504179824a456c14991d2810f04ec39c8755075e0cc4092848514720dfc0bc82250d26021c8ad91ff2f42161cb124087852e19c433c86d3010d089623f848109064c1c98791f1298e039443f4179875e0cc412b8387144a05d63c983a682770a5c23f8481090a0a1409d930726420a9c8f88387020b041498f413b850a1ce409282970d2604ec2c38761131a264c07a88b3263e0e1cbd082a722b504ee1428125052e12042429337236600f4153941b23fe22a41c388b50eb90496a4782968247149454b410591ba4ecc3ae41018cde390c59e40c9820e0fc419e93af28d9031e261852b049a4fd477740a3876229fa001c19b0811000600094c900020ab414b40018fda00040018009052e120415793fe801312049ff8297002e130400f88e30135000e00082470fda130414b801f002e1204001809b050a002405191a50d2e00f43fe88b110fa247406480c7219103262428481266e00a499a84fb092a15fc2c4913303a2610a051c297002e1fb4260801f0006026c15382850002009433f84c3253647e48d7805d0d661a5c01e8ed506020c0c168924680071fb40008003090239a2005c4832525000e1d782490012000c0518661000200f4149824b1162247400087ed090204ec3308001048e002c0918494801700043f68481090a240c23f8481090a1cdc2c4800b098604146e5400ba6c20dd489f400980021fb424084832666130c9a04003875e092400180010fda002c34b803d0fc2000412387ed019220140808f33280e0022080c481267a130c9af4009800214147998495130e002445982930495032600087ed090204ea001c003024a0ebc1248001048e1fb423a8481014608c434b803d0526092c45488b1124619a443e891d0192040409dd2ed09864be2080c47f0902121409184950202130c99b8dcb0b1204161ba91328203048c08084a10d56129435781048247009400b8483283a048a082c485092a15fc27285d10c7604140ea862f26ae3f9c42885d90b0e175ca688b44820b121440b90de8203120499a40c98002031e28380c6814700043f6800b8902143a004c485236616242c3813a80070ebc12482470ce21b7c3758003232a46e47b5916a8007091c1d782490dbe1bac0018671090a4bf49b58f6b2499000e0b08293000200f432f824b115e23c4001897d1152252437186e70dbe198c09283af0492091c2f787ed0146)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x712006c481090a051c0a285b680171d5400589ed16b6085c420800d01a215a45a7823729ce17cc594423792de266c17281cd875e0f0415140d18352210410b87550ce219fc23f84830bde08dca73896f13361c54172808717be0ebc1e081cd08d6079a006c00b16b621044f682170eaa285c00685ef29ce25bc4cd82e507820f0c0f3853b147900364208481090a003429281e7155a112c1b6899f05ca0f0c1dd8a3d158a3b8c5a38147078a34bc06880d7166a4e3c1ea43c58f8e0f521b6c841042e1204241848512e6278c5a785e70bca49140c481f9104a2cd4b3185cf028e2d1a172c84109021214172400d9082085c240848507820034172c7a92b0a03263c385b6801b267c4d089731222278c2308cd9082e2b92005c00b001a0322161c481090a1e143c386ee835b1c64780400d8eaa17bc0008125001a0a7c10c8423035a3e84a4d835d05de460214fc671004a19fc29282d10e2a00040928122835b086421191951f420bbca4d40c9890a047423f85a880171d542bf829f001615a409f80c9035a0b94891837305850b962b482e4835b15a441e8755004a19fc1b685f51696279410b81ad078214940f38a9f087203540cd8adb056a0b4488041ad89021214b4181ad072b2d047718abc86db009433f912308660dcc21c82d321e6079c88282d7293503262b4883d0eaa009433f80c9083a108c29281e705a203540cd8adb13a61f0c2fa8217220a539c17382b7985e25b2064c2b70ad21d543418671004a19fc33c8483090a60bc53b8a6b058617d41b691452272445488e873f01920f04882852505a10ade2b4875506ae0d8415b82c285cb17d43058b1e858720f434186710cfe11fc33c8483305e29ac10b87c30bea539c895913921e625b47ad897f0a0a1fba15bc423054706d40f3429f804a19fc2d18001024a0034878911306ba448421182df0a4a0b448814249a6fa56ec10b89c48017192424184850002002c124836306ea4aec959860f0db210743ec89fe84df14944e7425ba8b6079a112c13d0449092e222844b0a4a2a92123cb2b0c4a282211bca070c522ca2112c77b1c8505e6014801f004a005c4ec413ba8be079a083c4dd282100260068331024a009400b8009020e50641c0410788fe4ba40069303090a4bf42c38107024a1a4c24192f5078e0004012867f216e38140bc9400801304ec1988671004a19fc11b800903a2089416996090e29002611b811d001a0024198812500020a5c03880250cfe005c06797df044a0b44292884308420dec1d7817b26622712112c001044a0bdc16f9092844b0494000908105ca45aa0ccc16f22f504ee0128017044a033c112813b0332049400080250cfe11fc2418bdf1c8e0b442928421140d089609d8199046e0cc4092800108fe120c0e88bdf044a391a11bc00d066204941c04225804a19fc16882d30a4a58242118b288333121400683c7024a0004012867f08fe120c981919525fa4bd49749301007a041c2c382e30a0a26749168179922a5c14169413b824a000409d81d52731048e8fe8deb22f5021e0928001004a19fc0bc400d866204940008671004a19fc005808702461c54006817983aa10cc1698e468247049400080250cfe1ffc401960905a647f46004087801600243d081250d0619c409180870efa200c14f408788fe0494091919f090646a40bc91b90a0a1a3c24291b3020e021c8c3800b001215fc2d190f1078a125448a891f01ea221c7da931e82f3197400541238ce219fc0918715027505be0b7909305da484a0b7c2d705c2428a09dc125000261449cc4123801600043ff8803056e0bac17c92a6810f0da4006c2c30017049423f8483090a002c0cc800d010e46a48d991b70ba65ab432c408780160dbc005819908fe12142d4824914160da404381b7044a4ba2043c001010e4bfa006c19908fe12140d4836f0b520da4265400b801a0494000847f0016467c09d812306ea4ba41759282827711fc241930f264e121499085d3027612049838009003e19e4aae865912a216a443688e504de4c7c8f88385076a1494141400b824a009433f847f0906121400591a9236646dc28181070e7e174ca45856512a2252c4728931067a595c1f782d322d5002e005812306ea05e40b792fe82f3000424282eb02f2160495141798002021e17592a4801700243d08331024a00040438375044a0bac952800b090a4a8c01e869702f1089601e86970906121497e824725e9021e3418671004a11fc00b84850b520de43be843f1002033c28f400d824a11fc11b4009824a11fc0438009001a089411bd18725961a5c01e824a844b11fc242819906de16a43db8b3c83330dbc091c47f090a09242cc85850b1e4c82006c009010e04940008297005211fc00b8481090a169c0cc800d0cde178408e817b0282522c2b4836702de0bac0918ee307a62d145a58553264216349b6412382462af456085f10ece2afa0b7c47f090a4bf42c092e88247048c15782968247048c5a583ed0be208b45a94123852e01c42f183e30ece079c09189e50be2279a091c14502de4cc4445880f108a25545a497e116850036000829700e2096c59e89df07c60f9c1e9859f03ce28cc55c8329042a1d9c0b88b3b111e242c4b44009846e049414b802508ea11fc33c8481090612140918199078e00248cf91a92366) (ReplayFast.packedGroup 6 0x2cea1e3c173037909be137959716a6002c59e8b250c0a120424184852dea2ccc2a483c716961f649d48ae116b620f4267896d12fe0f2423d960f03ce104cab643c984de12141e38b4b27522d6c59286830ce219fc33c870530590f1eacb8b53164a1204b7a8b330a921cca137cb252b2e2d4c0058481090609bc3168b4b2dea57dc599426f890612143ec8ae104de565c5a98a130426002c59e8b250c0a1204b7a8b330a922f0c2099455292909be5098b2501860002125c483090a17b478985e4844b12042418485226a44f4295913082d7120c242961081a74dbc996858726f1002e11280d3078e2d4c137824b1552149422a816b2e5e002c4d9416b81a60f1c5a9824b1552149434186710cfe19e40b5982c8017034c1e38b5304962aa42928455044a002c1c4827102e603aa125c0d30d0619c433f8679305a09bc069822513d2085c12581e7108a31340b58325293109be069848109062e1459985491649092ea81800a82d7034c005842107aa284a069c16b05460f2406983c7049605ac2ec800b044609bc1ec8093027a3e32137cb11146a11d413783bf1d860ca453343c981a60f1c125816b0bb22c441378abb0f0e0a5c0498a3503c20ee454d8c170a4909be241854b25122cb20b5c481090a129c77183c70496002c23684830a7e05ac1e4826e82d7129c24084850b92050c1e3824b00161dec0b5426f908200a400f8025002e27944e889dd13b217cc325896f12d6266c49d97d52aea09ba270c2172e65129e1e3824b01a6002c2368b4109061a3458e8b2d0a92129a125c0d3001612042428b431dc6176455f824b13cd12ce04b82968497092c107821504b62842125c48325122cc41dd814508da2d2431d824b0966239caed8257297e2a9406b886b031e064c508853715bd12ce44581c502e1129e26e9340892b11fc24189b7164111d6a3d81e681a7034c112c225001511ae2108e9a837b1204241853c81a7002c2368029003e009400b8481090611ac24a89e5138a06f449d895d078e279c2fb8213095225b4a1a893902e60f244ec80d30a7a2772069c9bf0d0619c433f84750cf2034cc1743c98052007c0128017079227621e3c4a7001506f6005846d13ca063c3bd8029003e009423f8017090a25ac44a84a913ce188c2d7811d13b218040de8211094506f634186710cfe19e40de83c7305d12a642089e2894f1dec23f84850c46169a252c3af220d12560e2800b092a1294421821527a9129600584a3aa06079a24ac3af078237840f3416b842e11fc24282971c86169c038811d0bde05aca6d864e88db1874372446b80160f56314847f090a1dec35643c98a921a344ee43c78052007c012801701862762064c481090a1e1406443c581260a5a18fc54b0d1a2cd2172c0932339053e38c814e8547025414b41cd864e526a068c3bf2fb1002e00586710cf20a5c04980950db5002e00580d12b2e28440e68b49053f187c2b441cd81a2002cacb8a11027e2d5c5a989e70ba22c8446687c903990996bf981e6839b28440e687c3038620ec3d4899912fe1fbc124c7050001070e24084850f0a1e1c3a141b5886656ca080c63d0c762d02068c00b01a2565c59040d1835219c433f847f09061c54c288bde8183120c242875e808b2154397400d88aa0a7a005c47f09061214324800b001a03440d48101054601143ec86310b5e04740da8b4b17c6149413281e6808b0a8c080800d01a2183c41e821329ce25b44bf943512d623d40d4800b0afe070c0f384252fb21efc57087c5008a57e4a5d8249279a0304b1a41c38c1e20f410994e712da50d44b788e905ca04741b68ae1063e4c4c20981c301862922172c4550a4a183c41e821329ce25b44bf896b127606a432486710cfe11fc24184850b5e18c417284130e2a61445b583c50f0229245208bd30d4e1434944957314bd0f16109883d09061214a8980c30f7a617c5e942e58c1e20f410994e712da25fca1a896f11d20b945709313063f11542928a83079a0f7c5578a2904b2576a172c41f008a1a9c380938c8547040400680d10c1e20f410994e712d623d40058483090a0a8c1728525151e2c7c3ec8acf063e296a132c60f107a084ca73896d286a25bc4478481090a0db456d826502da507c0a2839484cb10b4012867f075e11ac23682d103de09921b6c41f29710b96bec83c116490a8e0d4864908fe12142e881b5023a1cc211bc481090a2adc7718b2c836b183c41e821329ce25b4a1a8d03084e0002080c00d01a200a400f8025002e276424081012dea2772080c60f107a084ca73896d12fe50d44b5895d127623d424184850a92041c4f287d913a60114aad86a705661434ab994ff139d0346005810101a22712080c00b036a284c09f8100836b085c006883d0016192431c847f0902120c24281b51116223c4aa896f2ea2539c2f785af027e0b0c36c87d90bce179492289ff03f2209450496190b9e14b4b038a0c836b00340058481090a08dc77181b501a228340a381c52b9d06d61d783c10786079c0da853b13e108de11b83af07760e240da89fa846f085c41e847f0902121411b85af0bde539c4b7899b038a0d4c0b88143028e2aec2e7877f0f5908de08e813f02da05144fd40d1827e390a006c9ed16b603440058783042e21042f794e712de223c006816b038b01c414b40d18016)) (q (ReplayFast.packedGroup 6 0x5e60ce87f882030e14064800904de1d6434186710016058c3be81010f0a078c241935109ba1a3411b41018192002430886830ce2002c0b1877d0bc212042428ee3001209bc06486830ce2002c0b1877d0c560404308883b0f8a111c3468179165e2d040ef88a50e32258c54f41df8eb220ec3e28997134e572cc0187f3075e079c209946082f318443ac883b088e05e459695410eae1c644ae8a9b134e600c29241798c221f1423f8483090a154c4af93252696257428289a70fdd032613780090d0619c400581630efa120424280c903be186c58d8b1f0eb205e47719797163905e60058b1b001203240ef826f0c362c7c55a878707122c742ec85fb107605e41dd9853133225fcc01826483bf059450340c98192059413780091422002c50587590d8a20ec3e2841f13ea107465b87f303be416a20fc16504de0024508800b14161254292841f13f1032659080c90ad2002434186710016058c3be83ef04de009433f8b1b163e110c3ac84950a4a0b545479257056a296a064c483090a002c0b1862b1e22206c137800916362c8424a81e71dd20024137800b16361d645908029003e009400b80c913b112563e282190b350e261ea895712bd03265ec80008013058c5948163090212140048ee3168e059450b826f00162cfc1ec80c9169e33444dc855316ae25844ac95f3092906760e8866e8193058c0058b3f02ca285c1ec8481090a00247718b470c7a11441c4826f0192111c321861b033a12ac5ab8b3510821524325896f12d6266c4528719155a149425389ed0436054406e820a894f086442083c12c950f662f785690a5d00260b28163142e002c59f84a716ae186c594852f02c6059450b84a716ae186c5a7826f00162cfc562868d166a2ca41ec8413019255044b0895911d20f545a385d913da20d4004960a894f058c0b28a1700162cfc32484a70c56162a253c26f108218e41ec816302ca285c1c480c9088e15a425585ef166a2ca42a4864b12d6229438c8aad0a4a105400043d982c62b140b28a17071209bc064844707b2186c2b48b570bde18e44208b2909562cd42a4864b12d625dc45289110e32129c55644ab82c6059450b8483090a3c4441381bc87b3058c1ec959716ad107e15a800087b3058c5a78193158a059450b838904de002c59f85f119a22d1c1ec896b12ee23d41ff841f1222129e29284a3876a244a20fcaad056a29ea1ecc64f042e17644f64389890612143de87cb1e222d3a0d6c63f035905960d486830ce2002c0b1877d04de00a423f8017090a11c41ec86330946107c1c48b1f16363c140b285568713128c20f87c502c606a400583d90c6611c434186710efa09bc253960b0946107c137883b0f8a06340058b3b04262fc45e98701017e0e22253c83b08fe120c242875926aa4dc499787f30a0e162460189ae8947058c0d4800b07b218cc23886830ce2002c3be85e1167d12560a589ec88e311c430b8613167d11c6594861516350f66acb81a902c6002c012847f002e120c31a824b0bce1ef440d81ef08e20f6484c80cf136d11c6209841708e2079a1ecc26f00162c845948b1b042632da1c4c00b02c606a431a826f08fe120c24a851f136e084c594841f196d058e0b18651090a4ea40fd81ef004a005c06780f0862307eca8d43058bde582a0e1c47f0906121498893490b1244e20b1c1c3109619540e194e907b2064c3e5884b04de17bc2558163140e1a3458c8963151e1c6406b830503ce128c52d841b056a0ffc47d88d506221cba182c1930f9618ec2238029003e009400b8481090a210c1088417060a2c7477185d9156a5d5c4ec416382c6258c0e141638bde070ca7483d902c627e43468a932a82259c44e84e303ce1ddc52041638bde070ca7483d9088e09bc23f848302c60b0c3468a090e321d5c42184a703cd058e25585ef03860f640c9863b088e09bc27181e71086084420b868d07120c1459695410e32035c4b3875711262274488877f037e2eb40a58162860b210c0c987cb0c76111c3c289b912ce241448888ff12f2118c18283fe8713079c20b821104de210c0c98481090a3b8c2ec838908c2243c44d8905037e550409089dc89c753a423f8483094f614425344ab8bde070ca7483d90f9618ec223826f001611fc2418b1b14160f243468b2b2a82259c482889d09562a5c38c89791086079cc289455100a2f7a255c5250eee298a1e4c26f0016120424283c8894f2f7c251c80528bd11d63c287870e762c721ecc00b1672070c535868d165e11fc240848329d2283c20d8b1f30a2184c0618bdf2172432c1ec846d900a582a1ecc47f090a42b42c390b4838709bc00581c316722d240008b1f108212ac3028a0f07de009433f82d309025bd4a2d94ff165e079c54f8549082a0c94a7e41c38386128c00584430906530c4b5895d08da550494483d888db002c221826f0902121458d8cd1163a3b8c55a83b52e56105452d44438be216821ecc26f00162cac6688237076a5cac20a8a5e8387002c59083d904de210c1f780250cfe1a3459881c30e321ba455243d996422cec2fc83ef0d0619c4012867f0cf2120c29281e705aa2a943468b3109ba516cc05862d056a490a1eac5532fd90f263c2878708850e562a4853883c7120424287850f0e0e520e1c1c30be615240f141c3888e09bc00581c3189e) (q (ReplayFast.packedGroup 6 0xcc4209840d03f2173c41681bd1632035c547852510862dfc52d40e58fa6212c21b86272c1208840cd880b06c6076a069c0c9001a53a4060868d1632052c0068a0700162c6c014801f004a005c4ec814102420892060c00d0016030458d40c9801a2ca4092810701a609bc3ac883b01ca18fc341867100161df40068481090a1f0c82b80c902ca40144d3853108ea2292083c10701a617ec0924107820e04ec341867100161df4069826f0eb2401406480e502ca14c441d863f001a120424287f3134e22943c287870e76003458e416588fe12042428dca820f1a0c338800b0efa034c1378759020d058e0068b2082771f0c092c00d0012120c2428acf0fb22c7a083c001024a0be48dd40e5801a1652060c0c1270d034e006800b163503060068009090612143ec8ace801b0024137800b0d0600a4338847f002e12042418485001a030434680e50efa034c08387d90c362b945698759261613ec0b1814b0b12050489d410780160394069960b10aa543c31940d38016003407281070d0619c43be80c10d1a0024137847f0906121409d87d90c5610f4069875909f64cba072c0c10d1a0034004800b0d06009433f8483090a2124072959702761f643169479117e074416887210e5e59ec337413b95be152456941018a26161c86a40e5ac16030423f848328ea0394424868d001204ec2a48ad3020213ec8619851086e066c197943082031b94060868d02761524597800915a60394006800b0052005c24184852692070c069855306c60404596413b8d1a1b94072800d0012002c014801715be2d24598819d02d6070c0698b4306c604062ec96090281039600685ef0c0a17e418286e51691034e23f8483090a4c449a4858726a9030606086b08193120c9a840c1ab2e003400580c10bde034c372810681830034004826f0906121406085d10fb22b7c420864b12da50d406493a90ca227fc0c4821301ca1224283874d2b220c444e940e5890a120c3ec8009275227fc109865103121f4413788410c9625b449c9435090a120c3ec89ff003e11fc00b8a492bae6144061908d0a4e0b9c0e040c984de0024242848301821f64006800b0d0619c43be8ae50eb20402060c68d01820034004826f00160674420864b12de25640648ad3165e0394316862b0fa651e410d819b089e009433f82d130d62adc3c383d501ba4ee459640e584de2104006800b0d0619c423f80e50efa2cd43ac87c302f24cba072c00915a651ec21a81e714be11ac504819b0999032613788410c9625bc4cd80c1001213740f18adb01ca2af409d80c9141e05943e98849086a202c3aa87a928f60ed40f3416584de078c420864b12de266c0068b4f118e0774c2940c980122b6c006800b0d0619c433f8a6b02ca1df45a787150e0a03220b2c19b086e133209dcabd04de2104005862d0c565f5412d40e589ba04ec0048adb001a09bc00586830ce20594072877d0c562d3c3ac936482cb09bc0f1800d001611fc3168a0f2636161ca50413b89ba12042428ee3168209bc0f188410c9625bc4cd8959018200240058cc7093e1d3404a93590c5a18ac36b945b02761eb2060c0090d1a05944ee84dd01810596137868d033a2104325896f133600340b281df09ba5dd411b41df842e09bc420800d0902121455e8ee31682129cb2581dd83ce0ebc874419d96921374598416584de0714ad84163890612149a584fb26b504ee0f3826f075e0efc4d993931459041e238861107b2285a072c7d330d5034e30285f91691032623f848501a5021e0b9872e801b09bc043884300161214241800915ae1f6459c8a63001a282c0c786010842030c064937b064a023c59d8dd9152d00360058a63010e003459f800915ae0f2413780250cfe066c21b94792c12077416883310bde189c3908b3b298625bc47480e5065228cc075825704e22ae41da838e81cb002c0048ad704de11941da97cd157103260c7860108422502043c00b001a2cfc0048ad703ce10c4a2a400dab2e002c0048ad704de20ec3f08249090a120c3ec8b390bfe1f0c31d83c909022cec315800d095225ac4b6895d12fe041cae18b2b0826109407281e7152e112c45287170e521512006c00b00122b5c50584330995002600480c904920324004800d001605940ce826f1076058c04386710cfe11fc18340879416186c59c85ff0ce219fc24180870e2a4d4c27d9362810f282c338867f02761c54043413b9416186c59c85ff0f8a077ca90895d134e11ec09d41df9416186c59c84dd0d1a091a0cec00d0016059450580c904de002441d8163003e19e42418b3b0c16077c132819d0a4a079c54b8439099618ac125881b21325afc77483cd07be277c55c8283146609646ff88ec84cb1c1453141df82c6002c0b2800904de20ec064800d1676182c1248b3b14160fbc3418029004a19fc23f819d0a4a079c16a8439099618ac125881b21325afc9759237079a0fc41a792b8833b11eca3594c282f3182c27d8505056e133a080c19d0bc1003608080c900121844137875902ca1a0c338800b02c61df400681790bc10036308883b058627ec00681e7076a4ac4c0141018192002430886830ce2002c0b1877d0bc20404064800904de1d6434186710016058c3be8025002e077c30d80cf0ff1077e064800904de1d6434186710016058c3be819d8c6a) (ReplayFast.packedGroup 6 0x69ca2a41e7847647220efc23f047208ec11e9183255e486c0ef91da834f069c1b490e8834f146c4e681c5087610e455581a713ed078e1e6823f04760e9c1d2881d03e1077e15e82bb066a0ccc12282431e3907763bd821f28f647ba0dec1bd038b06745408a3f083a106c555945b13ed06f60de89f70eaa08fc11c901b08722a9c1c0813f152a1d64a2d8aaa837b06f4a818aaa837b4fe40de41c38bde183c1168aa0838308fc11c837e837b1d5411f8239154e1d6454a81a7139a04f41f0837e834f069c30b8a8c834f083c553883b033a2a043e2818d047e08e40d38a2107be0dfc08e8a3f13621c1454641a7841e2a9c41d819d150208fc11c823b078628fc0e081a714fa02741e68a9906fe051c64c41a7833a2a04553883b041e069c51f81c1078605140de957c83831f140c6888b111a23d4a1a897f2ab6070417487f4837f083ca77836c837b01c48748229033a2a0423494ed112e2a820d3c3c3041e20ec0ce8a81047e08e41bd8381079a047453e836d028622620cec23f047a10b420481ef0dda102a00bc1a7002d05e611f823d086a43ba0b8ca8d154227dc540860d1a7d05ae41f832908bd05961098c9a82c7000407680cd2b05050e3c38145111e23a44cd816d106a1ea408e95ec82671a5c2648dae825b1aec1539488824b00ec3499632820f103420486fb2d49034e06f80f281931c849cf40a3907e3bac22f4025804a3b0494a84fb25090096948929d0a064a0200fc0010fae1f6c8684017847e08f43ee8410801b0fb41b2945480131a4c2494001801a00940e281070146034c004801f0cf20a040008481090a5bd4a5f801703ce0c9c5458a7f1526565c5528219108a152c32988b912de04944ac91252a662a6a051c0d3020e071400f80250cf20a04051812d003e19e414084812dea52fcacb8133157e032455b4133828609640994143954a2a4c064c54b019104ce0a181331549050e000813ba9ca242c45e829c826700040048481090a2cc47d788d3111e23a4a8f8b43224a1e442e789e7028608540b8412d800200242408ab32dea52fc5868a8b01ae1c6412c831311a623a4a8f85e31621028e0f380178012007c00b8f990145041e00f80250cf20a045128009297e288c369801f002e28bc05184812dea28c438c8009090a4494acb8a35148a28da072c7191489032600080c1908a33ea012c025052e002400f80170da61b5404d402580120004012867f07ba538c02c81510daa531c11194ff01ba0b4c2038fac8003039400084c1002e003400f80a28003000400681dd0012009433f9597146e0ec455f94e300b20cfc37494c68147026c14b40018146030400040a383ba086405180e519f2152c2a685948183032400694c903ba03041d780090826108420a81070762271c4f88773184d041e064800d2992030408387d3025a2714c3589d0825b03243e9848509061f64324800d29920ebc004884f0ee6202c1c18135027a18b2083c00913a62abc4ff877300b204d41cb40c983ba086400680a301ca03041d780090002032451e89ed063e0ec467c8ac5082a054425a8ae48193077410c80a301ca1204241842319f2526c2a586070c1e17d45c28a0916560a7c59740a3875e0024064845b08b203940608009090a00343468107024a4494acb80a3146a28c451b814f1445028e0068107298e0024060812500b20c9c0514125938e0c9c4e7410792c60034346845b08b2039406086830ce219fc33c8481090a04944e389dd13ce0a641d8854b0266274424f8106824b00242429125001a1a3422d845901ca0a5c0008071065228c451b88610a9604ca083cee313c1039608384b301c9041e07280c1078a275a072c0c1075e002407281250546271c08389d0824b03941d78009145e2acc083c3b10191039600480c101a6275ca718059298e0cfc012867f0dd1034e36980088183030414b40c9a02e079a060c0090da6058400b801f001a026a03dd0dd1c2900a64918e2e801b1b54004400b907a539a004c26f00f6002400583c101c9002e014800d140e00340058b1b00120324b04833100f6030413780d3001203243e9800d30d62ad2069c21710821e1c0a2812c801300340048ace805300340048acf0052002c03d8161002e06a40a080c101a6003424184850fb22c6c316885881cb03240f3843109490306069816280f7007c00b800d005200944ec85d9163a002c0698b21024a110c064807b018225bca61825a818300340048acf0336032413787850016049458d895907aa5f3455a407b81ca007c00b800d005200944ec809504de176458e87850182002c0698b21024a110c42084850906002456787d9098211fc2408a070c5a12a499c932320ce25bc02b807b13361a4c3d340e581a60324006800904de002c2408483090a04ec5678b21024a281c3ec8443095218b44bb80e512223b8c55a81072a06079c21084a28277087406980c9001a0024137800b0052007c012867f002e2b3c590812513b22c2c227947903360f1c2218b190f821c2c4b7895905a203749dc8b1d01821f8c24f85b8820f003452d40e5890a03049b440d3801a00a400f8025002e034c2ec89d9090212140698ee301920034004826f00162b3c58d8125156a1f4c072863b08921e1c0a283bb140e083c09085fd031e05b4ad5888b111a239ca1a8391037e)))) (q (q (ReplayFast.packedGroup 6 0xf3452187870286014418788a683bb000c11f823906f607741bc40358c72030c225823f04762114486890f120e07b401a88a4838321049ea419d800a08fc11e800321de030c15a89fd032e1084a818ac6832f2c0c0df4171800a05c416c82d7043d05c6061823f047a000c8778239047627cc5379459149a28ac0bc819d0d0a19cc340867b139205c436a982c82e31efc52b401790d22932002c00328b2001411f823d000643bc52681792459001611f823d000643bc0028141002e2b1a002c23d0472001420d916102e22c0c0e04171847a001420d9208828351640014005847e08f400190ef018651540028a008147106c0df4017847e08f400190ef0186001619281792411000e0618005002e0ad4001823d1c22028c9174017802e0014a2a80c3047208f456383251c223002051c23d0472001400180c3056a458417787011801005e00b823f047a10240cd8b02802f000c0df80048007005c0029455047e08f4211842702e2000c5004017800a515411f823d160a005c20a842115c6000c50a4017800a030ca2a8b05064a08f400b8a3b0146096456181e32af22b8a051c00501865154582832503cd005ea2a8b050472005c1d783cf07ca0f9c0f84017847e08f4061800501460ad4571840903360ae40138239002a0de41bd80170eea0504049894c802f08e411f837b06f22b8c00b859d03c62b0ca2a8b05018608bc11d8b590f320ed42d292af2306476c96292bf04c61a5c23e40a3a8aa2c1411f823b047a470490c921b070e2b0c05194a316b20f044f54005a8aa08fc11e81ef14f200140cb84250812066c4f94005844229e40f780050d0a19cc340867b044a0f94c174225879e0ebc10a89a312160f9c53a883f0472050c5214221800a1b5411289c914f207bc11f823914ea0f04110837906f610943cc813f13e50896002823b0472024c158421f818608e411d823d043e45c2110c0c3047608f43b4925e843f4584181915483e32b0c4f58b59042a210c5d68143121507bea2a8a4c814708fc11d83db02e90276061823f047608f490c925906064762002d455149a030c50d8327000a5154342823f047219cc340823b0cf608f453c8a47032e20fc8e48f7322e2482412c830d0512290c22f809d121e241c53280a32c3208543c2982f00b260b20cbc1971499028e061844b047e08ec11e91c92412496412c830d06160fe4521961903da00d63bf8a72800b5154061823f047a005c205840903c61ef40c481ef033600d45828a3b15862d3450a83270762001405185dd0c022c9a051c9671222539432d8b54800b00d451d81e315860fbc061825928aa2c14193823f047208ec11e8e3f2392454c8df91c528da1bac0558ed3118a4ef487a88e111520dbc00291d6806b08fc11e8409033600d44f94005800a25d201ad455006a109452640358186028c01a82591435028e0f18a42806b08ec11c9155047e08f48e084090336102c3de801707de51540618a2b149a286c53489f30762180c108942101463e7c01a8695210a3bfa0f1c23f047608f42058409104a5f220efc147107a0f0c3c297a52b9e1facc374033a03608fc11c83e300660de41bd877523dd054e0a98ffa837b0fec1c5838d289d069e21f84cc832f1064523417982f227cc20b8a4682f3105421089fc82e32934582841d158d030e91880c2824310fc58140c3837a05c40cb8a3f047208f40618aa12c1639844028e108187030c0b88a8d02f2048454280230d0253f4306860b0be6069c4fb40c3837a2a340cb8a3f047208f4c048e11100a582c55081df13ee030c306909505ae420a0efca3f047208f40de9809032e071621f8e10837b05c40cb8179147e04845428239047a2c0c0ea960b154206f4a7e843f1c221dba0dec19716060754b058aa1151a008c340860b0be6069e5558a9d00da13d4310417180022a340cb8179147e04845428685047219cc340867b047a05c458181d50cae2a8410c854915224a2403683f31556384400b87050c1649548de8a8105ae069a0b8ca8d147e04845428239047a05c41949809144207140778aa1012e1534544417180022a3451f8121150a1a1433986810cf606f470881c5154221142a48a91251201b41f989f7002e030c0b841c5832e11b470841bd947e08e411e8e46832f05e451f8239047a06fc0de8c01038a0b5c0cb41c5847208f449f9196837f08e411e81bf0382070e83b82db22c1070616b82ed211506fe11c823d164505e651f8121150a10542118a8102f22aaa0dec121150a08fc0118681037a27dc5468e1119ae53a40368a8115422a4427a8845043215243108a9d03261f2ca0b41bd83522c0a0d3c7c52aad067604983e50561048651f851b139a048451081a7154e06fc1ef843b08722aac4fb820f033a25b464d8473154106760d38aa7037e10ec555883b033a2a043e2843913ee048451083df03c629f428d89cd077607140de823911ee25fcaad87f105c60b748b741bf824227bc51041a782421b5451041218a3627340f18a7d028a07140de819d1502270411d83b7034e07c40ef843b20362aac4fb821f024207043d5811d038606fa090c1e314fa146c4e683b7043e406c4fb843b155605140ce8a8104760dd43ba8a950242185487b828b037d087e80d89f70a3627340de823923160dd43ba90eb02422a520f8c3e3034f) (q (ReplayFast.packedGroup 6 0x17bc0fb81ff026e076c10283c91c8220cc410872f2c4254221e4c3950c860f241ec840906523dfa205d5e71d75102672c85f51cbd0fce4108ee887b333cc2fa8cec87ab08140fb8180834f069c1fc43b787aa0e542f78829040a208441783b7006a0fc450283d918d20fcc1d7840918920efc1da8bf9186e1dec39e83ab100e09dc12243f387aa0e542f7803507e220a41f983f1006a17bc41488210816104c5d0440b8432318c1ca85ef076e00d41f883d918d20fae3c28b8287b320a441789650ee20fac3698413075e3124bdc8c5887ab0e542f7882f0c8606a41ec85f7076e00d46b883d51cb210842058eb30ee21b4c1d797b91d0d102e3218d71084220a41028821105e04f43bd88070e221c4c20583bf076a33b414f8e1c881708140fb86432f723be474343d58c860e540d4803507aa0f62204c3f107aa00d21fdc3950c82190c1fc8eb11d7217ec75343779f860e542f788291042190c3238ff306ee201c8048fb10b063d5c7ee43779f863fcc1ca86430c8e4ec41bb8fc72d3a16047ee8d6d1f6613e42798e46809f17bc41488210c86191c21f813f101a3f0c7d8804f1f8e3fccb4e8fdc87f30fe430385f11d690fe675485f51d490fde5f08bda87e70db462443eb87d61dc21f8c3950c82190c1ed8eb91d62180c63343db87b231ac2fa8c6487b317dc3078eb487ab20a42f7836c879335c42fa8d76806b0e543218035078f0f1c3048d40878f31942f88c60876f0e5432086430c8e3a7474f85f718bd0e561db86470c860e542788fdc878b10fc0ed4395872a0ede27e8fea872b0e543798fdc872b0e541db85150a123f521dbcfe109fa3fb21cac6430c8e13cc80185211df900d63208643006a31bc63385f918f100d632086432b1a00d4753439198ea318a1c7c21518450e361b49372871355042a4895d12d6133a1c3c4192e550e0ea708aa304fd0e0630590d286f7085442193d286eb0ebc87489a886df03fc2c4856283fb07f40fa85c286db21343bd843b10150d8e2169454817702ec37e82d0862f1044105831729bd0d3e10d81f903ae0d1e06580cd02990cd633d86730db50cce835932909924d7a197c047038d0c7e61a8b6518a60f5c62a41c7815e071a005c7c30bea22944b5800a86271aec11d869b0f6a4f643a086fb04410c4635e8fa686131e142f885532bb2193a000c00106110b1e00082c6861f0004adb430d800245fa185c00123610c1e00087d4860b000427742e9800247820d0c0010341038e00080e285cf0004a1d42d58002560a161c0011cd50af60008e6c857700043c742b9800254f215bc0011dbd0a8e0008db2853f00045f3429d800234620d1c00103450a5e000834684df0004afd4265800257f2131c0012bfd096e00095e482530004094424b80021c9a124c0011c89091e00093ac848b0004a6642438002529211bc001134908be000944a845b00043e6422580024eaa0a6c0010299055e000815680570004015422180021a2210fc21f05ae424210fd16905b641fa03fd0031f8e3f74177807e842725f49ef946883e31e442af83750f7507be11f823b07a605d20f3c477049a00dca7841e3842a39e20eec239047a06620a1c21302850736109888882d7108c0b540c78d1e031a028c78d00a106fe4228c4c80f31c8403c41bd90ae21920cec15527c1065e51580c282f302c482f41718c763e720a1c83d17e105062438e00820311545b640a387822e0204ec83d17f9014633b85c6806b184c73b40338766585a013c8432fa9005e00b80051c2208e411e81228047371c8bc4017802e565c53740178006005c21c8a4c802f001400184130186073453c860b14ad001621f8003818608f40138033006a0ad490480c3006600d4002800300461a04192945b002e2bf40368aeb09ea2bbc310839515f100d6002800300da000c0028681004613d43108027018608ec11e8a5714ba29a426e922923ca0c0c93a4033847e08f400190ef159a009c00280c300461a04a74806d28b62b7427a8035148e2b1c310832515b217cca7e4027800a08fc11e800321de009ca74803300a21054036803480a305040028003004e53a457e8aeb00da1524577403595ba2b442a48acc8067295c0028003004e53a4537854900da2972013c005047e08f400190ef00461a04a74802700da516c01a84f50c4200cc563821915b900d60138005000653a411f823d21de030c011868100da516c27a862100662b745688acd15b257dc2da862915a900ce061841515d62bf4577853915f1009e002823f047a000c87780c300461a0452394e900da29bc52e84f514ae188429c8a68802f000ca748004802b5d441dd814312dd001600a8005032e27ca00ac005002a51545004015847e08f400190ef02f1001600b8005047e08f400190ef01861a14013867300461a0400a8b030066291c5268a5702f22ee452e84f5183e582c530849b0bde18645ef8a690af61ffc26e893d25ce0404979403380062c0c00b823f047a43bc0518ac702f206fa00bd45f000b001411f823d000643bc061823b02e2067452389f314de06341098033013a47241fd830d0616005c521803528b2293200bc0c306160c3431c844b04b206f450d8845002d00ce31c89f3042608fc11e800321de291c0c680c3089608e40bc83f107ee2934a3d8033139229d442081dd075e) (ReplayFast.packedGroup 6 0x31c0c78fb1026e153a063c3d50d260fcc01d85930926246c4be891f110e245407a824d076e01c432086450c861ce40dc80fd024a3aac496833d1b261d8c224832d041e20ec0b893d502863b2204fc9231242191c1db971507e63fac3228643047e0cc47dc818f1f9a3ec434c8193035652341b68f4b0dea04b435d83430441001e1ea869307e600ec2c98493122a248c32383b72e2a1914321809f018e001c11a86e1029206aca858fc083573fac3228643032638bc09b852b03ed05261ea869307e600ec2c98493123625f448a80f5049a11dc39c81b901fa3aac6c987630cd220ec12f89bc800f027c1ea869307e600ec2c98493123625f448f8887122a03d401a80070e7206e407e892d067a1d8c10795ac800f031c1ea869307e600ec2c98493123625f448a89231242191c1db97151fd60db427c81930dbe05243b186651fa214ac2748007095d0526063809f07aa0fcc2c980351ffe1fa41ca829f035207542be81ba818f0f5434983f30076164c249891b12fa247c4438915129209341db807101fe1cdc9f58db71c1a084c1b78d93041e1f949ea409f87aa1a4c1f9803b0b26124c48f88b31f02107c1fb809f02921f940d780c682930f5434983f30076164c249891b12fa0edc3b1948f0291031e32383b72e2a3fac1ea87e9072a06ac27c8193018e523c79a41ab9e560d647aa409f84660f5434983f30076164c249891b12fa247c443891501ea09347f586370e7206e407e8eab125a0e2c19e8763041e112412e81ab2ab6079c04f88fc835f0f5434983f30076164c249891f110e24544a4891b049a0edc03880ff0e6e4fac706836f1b26084c0d793d487ef107c1ea869307e600ec2c98493123625f448f8887122a03d43aa8647076e5c547f583eb1fa2031c1fb812d070a5bfc0c984f906db0db47b1441f87aa1a4c1f9803b0b26124c48c94052811102e1ea8feb0a2614447d9950b1e0510263218647201e3ec47f143ff806a3ffc8048fc91fe50fee7f583d509f6144432186471e7e3ec479b43f9a91e0eda126c3b7291e09321fbcf4909f23d12126c24d1e790fce1ea8feb076e191432383f2849b3fac1ea83b70c8a191c12683f38982130c25c8fd0849b0f5408288b1123a1a5c01d8feb28a6093473a83f31e0613eca858fe087e7191c32180351ffe3ec41ea8feb021e39d42bf859309f63f2c7f143f1855a524206ac3b7291e03521f5c3d50b2600ec08e8487006a3ffc32086430aa24fac6db85ad2ca90f6603182a72a210f567e39621076d0f2610b878528910f1601a8fff1e72590478443959f763fdc7c44391805e0a2c4384377a7fa08821b6cff71ea90a7e01a93db1ffd08460318205854a3bda0ffc2e30e1907de7dc8fcc83db5b6c01541bb8076554a0dac2871eed069e34a8dec82931cdc39c81491e71064e32286431f1e3ee47ec418f8c8a190c7cd8fb91ff105aebdb9549020905267fb8f2e827f041434b95492f6d04de7c78f910a563e2a06acefd1e7a0bb47bf404f8c0e17c46cb4035872a17bc4148205104219040fb81ff105e190c09b8d731d6203542a88ff7006a013c209813f16de3f5c1b6877b031e38ec6338e5b100e05241d781b507523adc70f961d07662f720a4c2110c82190c75887cb088e20a441781491d6e05ac36a8cef06523dba0b5c6410c863ac43238e9f0c8a3ab431b83e907ce2f7467781470652069c22e4149842219043218eb10f962eb448388f511a20ffc6ef82b329fd04fe09b8641072a013c209803501aa3fdc2a886431d62191c74f8d730c8a3ab410281f70c6e0fc475c813f087210cc3e18e5b1c7620fc0c981bb17ba587475b8785036a0f541f283d119de387c0b581491216243c4838959120a58642e085310bbd06d61028641105e0ebc1da81b48377111432086431d621f0c3238e9f0c8a3ab41028637105e051c10a81a713460ebc1d981b58752387a0d3c90b121e256448281ed0b7614cc2ef404f806a17bc0fb81ff009e2fa41f8404f905220845d04035806a013c1fd40d58bde20a441080d5034e202c3bd804f0069069e06a81370c820e543218eb10c8a3ab4102882f0826063c21f843b006a319c72d81b5023a04f41b3835b034e2f741d4814703760ecc70f41b581aa17bc21f80350ef616aa06ac1370c820e543218eb10bde08140fb81ff105e191c1f883fb027e03540ed81d91cb613cc2d5835d0eea0da475b83a91c3e0ed47d18fa8831f063c0c98c67086e38ea0d3c20903ee02fc0784137834e20a41f888210bde00d43bd880b0826190c1ca836d06ee0e4409b829f036a21140a3953f00e20ede10481f701e50dde5d18c48853f3fd45b341b587e2208441485ef006a1dec40387130e220e5432183b307820ef40da8ced0bee2fe20dac205105e1b5414f8e20834f04dc1ca88210c86069c1d7804f07ee519c20483c1077a102c36a83d8809f17bc0fb81ff009d069e2f781f703fe069c0da804f809e0f120dac3950bde07dc0ff864307f6102c09f877503b216c436996de834f17bc0ff81a7036a04fc06a41b5872a17bc0fb81ff0c8606d20d3c3950bde07dc0ff8643034e06d61fc83770789069e2f78395034e08640fb813f036a3f5c69e83eb1d5d069e1ca85ef0c86396420485f11fae395a09bc3950bde07fc32183b7034e0edc09b8093040a390209bc3b707e6))) (q (ReplayFast.packedGroup 6 0x272236c2ed05de02ec04b802d251211ac23688c925ee4bbc29592fa88db42c4857852b216511ae6518cce86935a94058867506920b32234c4fb00fd117e6dd8ba70782375222ec4c3231d00a6018807d10de13ec014445b89f639d2221c44308b30b048ca44478492103a221c2c105ae48b20c7c18f05050b0616c82eb22d6000c16096390dea0b3c22184450fa61c4c15d8108888b1a6438a444385821bd416788110172023c00186990e2a21240da81ab0d6e091221ec0030d961a6439681ab044110c617991b88693000c0158283033e0d24083434f81620b34001803f0106068c083834500550b0617982eb2371056621882eb05b20bcc178915f2312232483a4135a62604d41a7815883af5f7c1604159800605643cd881d08a2087486286db03ae03340658225074a10f40798085045d10f61a0826283af087400187f701de5bb407883a5010a02340eb80d9021a00aa1a7c21d04031aeca704135843a000c4d48135069e06020acc451075608040ac8a4b0fee00fc117429397ea0c945f7409db04e2dcc1ba83c12c2a327419f809d19750a362188293051a0a648aa83d9204110c68c182d705de0bb490d92c91192429a080c101189510b69af91af05de4a6a214c7fb0371093e0fa820701e102f613180bd0055017602e870883ff2074416872e807300e4348824f115a50140ff9249223e48fa0ffc69103fe1f9c9a191fb11b64a72088c11102bd107e73283b31c45102e6c0928e88131a54b7b436f8f0e0dba203c2d107f619b21ffc329064636fa1fdc8112b0e46aa1fcd269230e0a1c8ef43f7a30a499c14391dc87e734c494d42e1851a0a4c8ac40238ede008a10fd0a1017e087c8bc82e124210fc6a8e80590d6e1b6a09dc3b104b204ea1f5c3070bd5007e227801f018d0f6e90191b7050e4a921eac3d920aa529a1e2d503182235ea1dcd04f098a4bb21dbc3b3078238821cec1bb28710e6e84e92810a0249fa1cad6df2c4203ba1c5d6990d4649b2132d0cd1b0e4a5c27d92868437370c5ae41d992e2557a0aac155023504a610d808104ca027c06c80e7025207621b7c259077248ea0f9c1f32a850db62288151013d0d4eba894270df10cee11180dd013d069e1e8956480d701ac033809e8013164c01c8009123625f448a80f501fa1ce41a981a72c8e0cea1b0c407013d0d4e34b90fe867b0cf41a991470b1a449a1a9c5810b0644ba19ecd05229d0cb635d812d0e5a09241108797018d0cae42097b327a20d4a189c44d045243a406e831304110c5e3fd8714862753fc87494550e42113420180b904660b4c3d9866c862311341ce839b046602e404f42c7905a1b0492884ba853f367c8114007800e0c5a135c0070625097e003831084bb001c195424d800e10a211ac0070a8508ce003826a845f001c1634213800e15ca105c00720c10826003906882b7001c0ad41f7800e418a0f6c0070e81079e00390bc83a7001c7e941bb800e5b2a0dcc0072dc106d60038f868367001cab741af800e3af208bc007022d06ae003957080bf001c02f4193800e1f3a0c7c007290905c600391568293001c3dc4137800e08ba092c00727b1042600393ec81ff001c9fd40d5800e0422063c007106d027e003820a80ff131c295805710ea153a01dcc7b07b500de200833f2d6500d65b7877c800f001c1fc8f3c800f191c1db800700765c541ea8feb0a2600dc34b80351e2e130c248891f11663c3c7ae403587aa3fac01d8513006a3d6c01d80bf01a900d601a8fff07aa1a5c7f5803b0a2600dc1f98491123e22cc7ae93f705ee01fc0e98fbe80ff15fc01a8fff2c820f546ca8fb71f7d00ee01d8efd0afe001c01a8fff0c82190cb558f2080773bf47f583d5076e191cb8a803b09863f4201dc647076e5c5401a8fff007601fcb2083d5007a00fc419810f2bd6245407a809f1f9a03fc7a3823b00c604b41ec8385263e031c7c540ff8c8e0edcb8a81b4813f542c04f8fdc818f04340f6409f9fd60f5427d803b007a57ac29589171286153c7f5407f800e3c8201dc00707aa0edc01d868f0d2601fc78483f11e4d01fe1db80351ffe074403f82ad292259d203fc0351ffe3cfca4f8f4280773fac1ea83b70c8e5c5401d84c3013d00ee32383b72e2a542c01f80071fd60f54419803b025a0f641c2807f07f63cd479b8f09078a1234295891501ea248c98f8e2f1e5e3cac08680b101c501fe1db82a7287d00ee32383b72e2a01fc01d809f87f23cd203fc3f91e5100eea8583b7291e3fac1ea83fb1e6e1234a09948c800f0f5404f858900fe13e47d9950b0816001c7ad8f691dca3c0a003cf3d07aa027c2c483f300fe102c07f81bb2a16001c0d98efc800f001c1b98fbe800f0f5401d809f0b120fcc03f840b091e247c459950b09b6001c1db84091e0e4fdca478f4280ff001c804809f01fe0f542c483f300763fac1db80351ffe01fc288851309f63f8477a83f1293e0fec0d488832bd501fe7ee83d5013e162401d83f3091e245407a89210d36191c1db97151fd6121c1048fd1291a3d3c11d812d0d760f641c28f7f263e3e543a38361000201fc79e409f87fe001e7f583d5013e001c28884fb0816031c0c9409f87aa1a4c1f9803b0b26124c48d897d123e221c3aa83ea800f001c1ea869307e600ec2c98493122e250c48a8647076e5c547f58643013e) (q (ReplayFast.packedGroup 6 0x3bc056810102ce04ac018948f05ba11d477984c9081d04ae01880ad02ce0aac4e58031054252fc36a808f05564c4c056948f04a211d40018a4b0e5e20741d5847b29b20b94095826282cf00c415094bf291e58f452585db073a110a080c6d5011e1b2c01882ab015a0a84a47847505b20bcc08089cb1ece115c0b382532626292c2ed872f1b860b0440e8849043a088c1d582d482cf0b6405682f302023d9c01882ab13960a84a5f93130daa523c23a8a4b0bb611fc0dd829c82030bcc01882a1297e1b5404782ab262602b4a4784752c7a02c405d82cd251220ac52585db0e5e117c178844310aa21241af81bb05ca5b7c0b3904d20ca115c080416785e611ac22b841f22820c7c0b38427179d107e20f84c9087a44b4213816716c911ae96784c925b5117eb1e8a4b0bb61cbc2218849037609a2175c003045a0baa125c72504961ad416942538062523c16c82f3247a40cc2638ef2815b02b44508030815b11ac23a969900620a84a478003297e232436a86cb1496176c103839d04a64a2425d8b5d0062523c10385db14960e744f782ab0542094423a828d08e60a7406780ad02b65364115845f064a120c46791e6853b27bc01882ab0542523c23a80cb2aca0a740ce847a84a7094412980b30de65974a7a829d044215d438a448fa586412426492be840f07d410380f288d70b6423a969900620aac150948f04a252fc4f788c90daa1b2c52585db08d6123c5ae84570926124406984ba8927036c1ce81f501e51246b4c821d045653d494488cf097640c2235c5db149652fc46482d908ea5a64001847f051a0874ab280f301a6098cb3e819d08f611aa247d02b2442132490e4213901607441be41a383f2068c109448d849a1c52243c3252c9a36a41d98bb28203107c21e84270ad6040220fce7d179a152c20f447b88be0c9423d44438162110a207d19b081d121672683251ba1120e23a83250606233c91542d5988610f416a84271869120669e8e4888ff0f14134447bad262f1223ac0310dae1a7c53642558006037419080f90496095400880432a9603b49fe4473a57e4b0427d92c288875a9437d844288e349049198503249d11ae90f921d09f6488222ec24d046a1c52223c0ed2e11110e14e95e3059907360c681cc85bb414416e902c881f489c16e92ea8583103c3ed82c0874341ac1d092e085e302c408382cc85330bcc17884570886404c14c8b7888870bcc178906f02ce404a21ece1707762f3a218c3852dfd0ff636187a285eb0bd417982f121550e860b3914a86ef095c7a681b30742093411042f5a14e0bd4964425b8f3a05740ad825a85d71dcc423880885ab0eec5b1841b176d0b06001825306ed07ee14082d5044a027a033c01b01c500c6018806683af1a3c2888523131d00c601894bf03ae00c40fd94ff01d205620fdc03103f6075a134c26908e6311a134c423084231720fdc6990d761cb4000c00301ba07ec000425dae1e033a0fdc72129fe176c0d580a680cf019c218919482b31c84b6d803f01c6114c001825d044a04b205ac9250a9d019e17782eb260200c400182c10dea1c840eb80a70d321cb405a93cb03f6019a05ac72d0d32029c39086f508a6000c35d832d0442176c0d5409d9d9a091204dc0dd01d2018cbc6948901c6067c1b6407d857604da033c1ab04421adc0da87148063515421e82f30062110c8dc403180ce110c04e809b11925a641fe84711e7602d416c81590bb6407401884c9193e0a1415286cb22a2015403e886f1242070c6bd821d0196034c6e18f1b08fe45920e1c003088d0566157802d193e130c8b240b58886026c03396991e76232423883fd013a458405a90210062132464f8285054a1b2c36a915500aa0c0c03e8dbb1baa21bc45a8f8304d2463c6e1820d184502d6221809b1192019cb4c847107fa0274157802d08ba327a04dc0670886070c40886f502b2603405a80110032026a033c44300ce10c421e406788d6292c07786cf0d921b4c36b94550886027400188c907fa019c23d928907fe11d416c901d22a2459c147852b22ca134423884fb199a0c946504475a8aa1b5c001809d0da61b24367846b01de292c033847b25120ffc46483fd088640848b09155051e0c0c650919109f64634268847488f759f437997ad044250541f6406788d603bc46483fd0dae5154a88848b00ce11ea235d455088610f4179809d055e135423580e7237211ec8d7447fa91a459a23ed72b1ba511ee4648443288a59f41ff847505b24594295916688eb4644295918e88e7109c72941c383860b64178907088d7025c01684432dea0ffc23582d905e241c483f907b017614ac83e446b8886464c83b918f05b614ac8b080bb23210ffe1ff846a88e3463416c9162887b110c8ca409b813603ba05ac72b10221bd405a80b90879116611480f08887075c16088c905de0bac98042c185ae0bac916409d813a1162146ce49064a373204ec44305820bbc04e88c92601027607782ef2626027422180bb05820a340eb88c92b125a9497b92510cea4becb8392ef0a560d3c235446d8e5610f204dc09b0527088c07841598d76000c40886f50d32006405c82cf04424e243eb840c826b00fc0318348813b116436b82c1051a110c989846d02b203bc52588c92b125a9439786750da620744248855026a32b466082932846) (ReplayFast.packedGroup 6 0x4ae04e810b05321b5cb6f8031039e07540fe811b01ce03a40418037087e0b9a04ec299006e1b54047811b0062022cba680e701d2020c39686d10d962c0c39a809d0026027c0af812b04aa128a04ec6d70d96046c14c86d5011e022c06789472e0e027441882030b99027608d808b053200dca7a8b030daa023c15380eb119200c4ba680e701d21cb4acb86d72dbe02fc36886cb013e063c25182c30139063e0188413076e10d408484112a6a17141ae835b0c62127c32685a916c2124a08dc0372b2e0a6436b96df0daa023c36886cb0062081c52585db073a063c1d782a501d608dc10e80cd019607540e780d31b863c6c5ae84cb00560684105811a84ab0b0c3888254823710fc1a883690e2a046c2d8894484170c54265872d011e00c42098af3041617243bf82450ada10f419282151706375211bc6d5011e0a9407588c90bb6081c525839d0e5a1b5cb6f86d10d9600c4581835106d20d9c25282c3100a091412f85b103ee2d743268484831f00dc525820705321b5cb6f810b0daa023c365803118260ac4087821d019607540e7970f01a613346e18f1b16ba0c54146829f05ae11c2087c5db040e292c1ce872d0da21b2c36a810f0256029c2519505046e1c440c7825585ca0422095c3b7086a3c94252833f0255043e39686d10d96043c25182370139043e1db82d9021100de14c810b0daa023c0188037054e022c075810f095e048a087c0cf0162048a01bc29902161b540478037021e0a94075962b0245043e01b82990dae5b7c08582850062304c15882571e9a107c10e80cd019607540e781c901a601ac0158f7b024642ec9cd82a1022e4ca48dc906b2f320954087441f806e1b54047803109461026424872e85b30ba43ce8283059653fa01bc3ef2b2e0a6436b96df02161b5404782850062104c01b83af054a0d441b4836701d60b6407e85ef036210b423e88ce85b3037c4a38ea10bb61c8c2084037806210cca1c86d72dbe1b5404786d10d960a141588037024612f405896f5019e445c02382a1265246e4835933d0d2e5e6472a42a185de0a7cba4919f235214145e84037886650e458197fb05060374a7f8127059600dc02382e904420dfc3a28a4b0b9503f616e819126ee46e495e840901fa3c620c8c2ef230246ec0c891b683630b64bb9410b883e1b5c36a808f054203ac01886d105320d641b2948f14960e9423d85db06e608e4b6f828d0362232408581d5100a1292085c03106e20d9420985b10215129ea4782070bb6292c1ce8049094e370a20fc03105320124a4786d5011e1b2c36b974d083e081c5258dc3073a129e10e8f7b128e033a20fc2990dae5b7ca478b5c832303f439c8b752786064218bd48f0bb6292c10386d72d3201243658b5d1b860874a7a928905db0e747bd42db8212093418b429981de523c9cc87f70daa023c15380eb055e523c36b82db02de00c4aac8401074a11ec14c42db8daa023c15380eb291e0b6cb8a9289017605ba16dd48f2c42129ca0682ed233e130c8d2421f85b6107c261821e899f2dec6718bf710b23382266c811015a58e406c809e8953019412fc84904be031a253d7d3235d0b9e0658e1105cd127e01d849f094e12a4192861718a511f6192847c8997030c1928ae6880b1bec20244bb807e02cc1858157022e172a25cc7dd23450b6e16d82d705da423a25ac4b5244a0b5c8c444b585de5e12259c15b019d12be058934e84d70064135425f84be12f43ca8244883f107c16b82ed2119101620282ce8957104422044a99cb60c946ef44a79cfe0c94701410b82161212252c4a3281e0edc20844a388825bcc874449f807630b46ef86171c05126e2d885e50c9a0e22249cdf1185237ccaef8dee82e3212418087fb02e10c0639083010186114c38888490e261fec248c2e5018d0b2613c83010186114c20082c90806089400340678032019a233c4670621120e06681fa88ff0eac1a883ac88eb332c67284eb19c511ce42381d288d70c040618453018e0c8417286c30501117e18080c308a6037410e94bf013e01ac1408225019a1fda22bc7210602030c229884f0576031a221c0a506750246048967d2a6910f65e28e511c9e394cc038e4c883f5f948b142dba0f60b6c8b2440f8b1e164c92b43bb867a164c8f943b986a210421dbc6f107271f5c1104067801e019a1c4cc5b1d323a5caef8e9486bf3a3c7428bd51c9a3a644608e968667182c1c4431f83ee16ba17ac3b70776383a179c40303921102085c10b05e6163c2c892d085e74b342c992e48217042c88c858d22390bae12f84ba85cb1e6c3cb822083430c1c0d085ea84ab0954177839285bb452c17790f085b30bbc19942d5a5c20bbc8c342c1813e3b340af429d8b0e05aa14cd18705da42a2135c02102bd05be0b7908105b645aa12ad19f21e2163c8db4253a4460b5c8c34183a30a0b5c910412b818e10440d9879e815b100c05c964e8063000c0188475015a4804129812b0d3e523ca23943d001e004402689012b0e0b4416686750df619b4227884f0292007c0c1931305ea1e4464f8299097a0ee4974412b84a600c4056847508a61a7ca1e89010e420954a23804d0d3e000ca5394bd0d7604ac135884f0f26074c175837d003e1bec183874f0fbd094e01880ad02cf1a94536412ba94e0f4ca5e4101858a1c52056c031291e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c840bc80b1029203f434c82c50212593c19682e528660fb207ec031006e002c22980dd246252fca7f80b10d7602b4387819102f21c84a1c80fd07fa21240634191843a072406681bb03f503f600580ad0e4200c4a7f8179297e1aec05889632462037401b943f2872033c140820507fa00fc023846708820da41f782cb03221b3c110875301fa06c62b78630832302b401880370016114c39094ff02f2052406e94bf0d7650e4140846706d202c4067804b008e00fc4b183af287e06c412081910859090601884130b62133c194843c832300dc120847525120ca446740fd81fa0b740c8906b052a46e208bc0852a55002e05680370062045c005803b8da65a643d986c70e561cb434c943f017e0f8c1b38197057e04dc246400b822e02b4018803b019607540e480cd0cae08743968699006e00c4bf9843f032e2dcc1f69827198232b438a822508a21bc4379824d2d8a54343bf800b07fd057e1db809d0732104201dc2550452113408b872b0e5a232434c80ad006e00c4a81836906ce0f347f2947d2cfa0a5c11b940f0e2a130433e86f1049a1e7c2d9865b012218c40af803f005a135c25985b10b8a00ec32683231bb637bc6f895f71bc9057e12a9503006200dc08b872d089a08dc114940f0d321c5433e80ad079a09343cf865b0e561bc414b80910c621cd47f2947d06ce0da4464943f149612cc025815e807718c401d8cef19fe32a45ff8c51053100ee01d833721f20eec14c84b126110a6687c83bb2469057e2d8857b0c9a057c40a8ce919ea152467f4255822e1cb44648699015a00dc018819707da0d441b38451052e50e412a95110d920a641cf82da85330eb4a0a8825048a12aa125c05f2f19045e08b8037025750fc09140f9806e2dcc018808f008a1cbc1a88cc11072207410b80f8822f02b401b803102f258f4b52962b2b12052433a8401008a262c3978cc1107220742198b77070603e601b8b73304e0fb41d780311b620eb40e3984d1495036606c94d8815b43a401b8031022e114c07c94ff297e04ac05686bb088504ae11180dd08a653fca5f87210d76029404f840905e503e608b80dd08a600dc0cb80310256087406581c9019a0b54190940b01f2092a095c11729fe00c40958179022e0b1434c80dd006e1c84396943908d504ae14c8117006e00c4a5f86c9025600c408b829910ca212422094ff02f21b24a5f8037287e0a8407482c929110a8601b80310da6046c1504299822e03742298037032e00c41518299043a032c0e480cd297e0b5635d806b03f50a8e06e8699058a1cac1909505294e05e422b4299822e00dc01881f1a97e1c8435d8127025750e401f828102372194525881d109204aa08bc037032e045c111811b02530254a8d80d981b6036409c81f2823700dc08b8031193e50fc0cb96df0252046c146959719821b1c464872d2872088c0f884bd2dea0ffc2a5815e838f071c1948570851b1cb400982368253032c0ea81cf019a07f4151814d0251046e01b94392a22046a0e3cca7064a334a08dc037193e50fc08d884f2b2e1cbc9e78cc12b12060e1ff854b0edd046e01b8c9f022e50fc047866d0e5e0114b52881d198212d43b7951d0a9a33c208bc037032e50fc018811b008e073c0e3835b019e50e405880b32a224a241ff82990da61b24367808f022e1cb414688050ff61c441f58183053f004c0634117811e065ca1f84b5022e26a214cc0370062046c0e78047019e02cc94494392dbe327cbad82539ef62d7208dc03716e6065ca1f80bf0062046c10e80cb03aa0724066960b19820a7c396872b0d32232412986d30d92545cc13838307fe3c6c1f582d9195a1fec38881830532031a0c1c0372c1633045b99827032e00c4209877f05ca028c1ba82d503060c8c2de42d9842e065c018841300161dfc40987870572330c6d18cb3064e383a005c841042e18e4018841301460b5422583230e32002c66a42d59b8a57dc6de4253853e232434c80370e561cb4018811b03aa07240cb943f017e5b7c15f82370d8e0e0c129807d0e29094e01880370e5a08dc395960b198219f437886f3049a049494485eb0f22094c2d882270aee377450f429f806e046c06680cb032e50fc14f86d30d92023c1c1872f103a0ae4150c37505a90a7e01b84070415046e01b8197287e02fc018811b0e5a1cac46482550d920a5c1468245179606cc14cc2072c420afa146c6990062110438a87db051a104214bd77b0bb50a3601b86d3067e0dd412942558d3200dc395872d2872065ca1f80bf00625b7c64f978d057e08dc36382550e2201f212ac6c70d321cac39684410e2a027437982c716b908de34c866d0db610a438a411b806e046c105d43f23f9046e01b8b73287e02c4067803f0235080e137826329b100de01b83df21d200da0f3d80d3011071635d81e6827304e414b418f8446024c525820702b653649c181f2806f00dc01882230126292c35083672845057e65a924682570bf41d4411b853e0bbc1d04117874a0e9c112882505ca02cc37f411381625d9cb15410b861a0afc08b40ff8d7241ca04ec44f018e03fc1c9403785321b5cb6f810b0daa023c36886cb0062565c01b811b054e0abc041808b01d2039c075974d1192027406581d5039e07f404f812b2cb2094cb7a967d038a00ac11781a10226121c2d488cf143d) (q (ReplayFast.packedGroup 6 0xc00592771ee245c48e49271020a22a449080a12e2a59f4939927509865232050c0e701d25bd494480a109764aaa09fc2a7297e00ec01a800b069e300202ec00b21460bdc8bd403b806a00ec02e80dd286d017602e80fc81435bd494492ab0de60ba202ec0352dda00ec37a846d2ab101263888713045a124201dc00b014245c484d82fb24f500de3fd86f10e2900d636a8035027e0f940c74035827e05c402483730472017405f80350826002c36886d70d960d941b890e906b2176c1038a4b02f205fc396872b2d321294a7a8037062e12cc40282450bd608ac738803b071105fe75080870822128a0bcc20706e21b2c36b8373082608740ea865701a6370cb6f8e7116ba09841af417182e21cb409f86d72d32017452582070bb605e43688035073a066438a86f10de60934163877f16ba0f7cb4c8413001605fc0128e491d16028c5e8419982e22014400813f0dae5a6402e82070d96002c0cc821d0196073c036821b1e3616c473880251d0906660b888052c161c443fd880100ba292c2ed8207027e0e74395872d0dae5a640bc86cb0da202fc2098b030442097c1b381f72dea2d74b3e849a8323292c2ed8207073a0e54750802300164f3c39782eb0e36102c5ae931d04ca3a0c295920f252e0b8c8bb41858016360a0bcc05d1496176c15882571e9a304c87486cb0dae1b4409f803529fe0a140058395073a0a0c0b8872d0e560ddc9f9807f1f2e1c443798b5d094a0754012978702f1060e36586d70da21e749f98183030a0cfc2514185843a033412d41839092064c9e782eb03090176a47805c82ff0754402803080bb565c02e4179a2de49849339263098639d202ec13f012e05c4b4c82af21d200d4a7f83d9050a002c0bc84ad25565bd494d917b25064a3493491d31762233c01e86970d6601720bcc1710e561cb415790e90d961b4404b800b02f21c54379928902fe3db403c8f7882ff1c5437986f10cfa3844045813f2e9a025cb4c80e701d2020c01a800b018e027c3cf82e70b8a1294a9a835b06ba03aa0bcc1710e5604fc04b82af00161fec090801321d212a4b7a929b00f249a20b8c0350245021e4248086827f03bca47803501f9043e1cd851309f6427a03cc8cf17620ecc1e0807881fb002c0cc407981fa386c2a38e22806b01e401a88c9297e0a9c390823d2e1e043a07cc14503c503ae2d686311a0101fe1d480f9103a20b49d34079806a1bd4b1c823d050a002c36886cb0e5a1cac11080ef03da07dc153948f01d602ecb10917b2526428c94d92a9254637dc9418501053900d601a94bf054a00d4a5f80dd00f252f4368807f054e02c413986d7047a2194b87884909460b2c20082212e1e258c005839504ba011c1bf876d0e8a18d4b0084f71a0101fe01a80dd297e01e4a5e9398806b04fcb1584032c7a00d4157836501764a2436b828514960bb403f416fa2f205ac940413f962e00d207ed66901fa2ef45e34035806a0dc49c8939881fb0bd4b33403582de588407e86d1273202ec11e8285001658f4b52962b01d2068c33e840104ca0dfc01a917b250615fc09f416f81fa1b5c14282b101764a24844807f80164a4c21692a720864a348bd84ff005e01fa07ed48f01de094408940f985ca0ea2010c2e52a590046229823300220064010905d061d03862d883050c61016e169831d0d76038201dc1ed063d00de36886cb104a0b0c04e844080630ee4220400b801600dc018803b08a6037491894bf0e42016c34c82c528ba03bc078832d02e20874220405b80764154005803700b61b3c536939880b7002c01d94bf0d7600dcbc086da8077002c01b803100761a6407787f714da00b4b10805b0da603e41118f99099a087c64f40f9806e002c077802d14da5d6c203821f27f2327a02dc00b007600dc127872d0062016cb8f823680b700dc005803b0d3229b4acb816f001603bc03887f7049e1a6401b8031047a101426686f50212083411482e505d22dccc138cc106ea07040e3403b801600c401d939906ca523c1b881f32a5d00ee01d884f0da61b34005803700b502b6a47939880b703bc3978a6d2eb6561c6c4403b801600dc01d971f0cda002c0778293291e079a01dc08f001600dc07787f713161cbca4783d9103a03e41d5837511d5002e005803b07c202b201dc037001602b401880fd0076016c06e951b0545016e07e8699006e065c00580ad075e00c4209982700b6032c0ea81cf0392033432b817f029a330436480952f5a3904420934d2cfa2f240e383eb0f0a1eb44cf89a112e6256c4888309122637141918cd480b700dcc1380fd11921cac396819700160584056943f006205e440088050e6a50e4a88836702fe130436480952a360914103826303ee012c02d8bc921f237d4876833d07220b5c207875b247105fe07e8037051a00c20bcc0fd11921a6401b8197015a00c4220835102fe1b241db817882ff113c07e872d006e08dc01840fd8016088c056803101fa114c06e94ff04120bcc424886481fb002c05683e9006e023c0228cc1032e002c01880fd019607540e781c9019a044c123800b006e065c06580cd029a00c40e481cf03aa088ca1f96df193e07f4b62818281fb00dc07e820a82f30a5c20840fd8e6a02b40188367006e065c0058223016209bc525817e8017002c9188453015a00dc01894ff297e) (ReplayFast.packedGroup 6 0x45ea02ad17322ea087c8bb403da91a14ac05a402f80aa08f4056963d016252fcb1595890176067c00484c1005e144427f90531b4a47aa017c23d015a58f405894bf2c5656240cf8009098200f417c94bf2b12262cb158029001607fc5258da5005e1a448e591c900f6263a01ec009015a52fcac4898b047a58f4058962b033e1304014943f001640ec12081ff149600f4b72807b8802247c1d688b31af201ec1f683671c55067e4c58009015a00a4005803f01d2039c04a80850056067c04f822503cd015601480ad287e008c01480ad287e002c8bc80ad005250fc00494bf2c5602ecb5286dd2512075c00582650982002c82081f1051601543a8928083e3002c8e841d7816208f426080bf001600fc07480e72e2a02148bc928123a24a2c11c8265005608c4b72869108ee1acc200810b122a19a492d873f253106f611494e082cb13ec055c6eb015503d62208351097102ae055852b10be5232079c05f013e05dcbc640698a56148cb724009815a00a4a1f8123048e00a433680ad287e002c05896a52d861c84a5f86bb294e026c345869b0d3a00240b280f5203e45cc0eb852900d203ca0b2c865109206f401480ad01621c84a5f86bb01365c3c1348257056602fc005927b250e411495682ff080207c4465925d06ce23a439c8de9221e5ac46fc40f58052091c056866d2d4a5b0ca5f94a70d361a74004800b01ea03cc034852903ae4a0a079c029048e02b433696a52d8652fca53869b0d3a002406e80b10e421aec04d80f3041a219442481bd2e1e09a441c896300165bd4a53869d0cda233c27a846304ca243c7458e8d1d1231644b9816481eb00a412380ad0cda5a94b6194bf294e1a6c34e800901ba02c439086bb01365364b8781bd287e002c81d9047048200f4a29840103e2245481a836707da03d421890148013219442481bd005202b40588721297e1aec04d970f04d2095ca1f800b22f249dc94092a1208210040f8925b06ce1ce48848de9001237e2123c247025700a409580ac84a30194bc6418580160612123c0290cda02b400580b12d4a5b0c39094bf0d76529c34e809b1b550906005901f208a0be481c4239801645e493b82f9253d026e01f809a8333096470c40d5829a00ac06a818082d708f436386d302d612dc3c8801e810706640418c3d083a315a02bc05700aa478a119c84306dd06ce228822105ca06ccb0a421f8a56075a109cccd19de339c71e8ca0815b02b4077420b977649a2104ccb319de339c65080e519d507f684495bc83f711440ae836127e507de42b945506ca5c920c2c185250d07ce0058de283cf26a41f69268838f17142d641c582ba1e7426941c18d6e1e7a0d1c223027246720c7c0b905a60b440cf872101c5020e20a8423188900a636b8028806b34f4714841d1cbd00a60d18a4b0bb6081c0c7839d00520704352803528aa08e40419699038e1c5437886f3038a4a2412941c7831e0704b4c80290346081c2ed8239010600d4424871102e611b4b6182ab0d960b0c06384a7048a2d743a5876b04260f120e0c035010600a411c9455031e068c52585db0dae3a8404381c50d96081c8cd839d03822d720e2c08b02b210320e0cf7b0e3e129a0d1c2ad005106662108427083638c20c7c029055a03ba0b7c277009105ae16782cd0cea2fea045c08b1ca61074713413590922022045c423082a38da041c0350077002c93c40298116020c01d803528aa0a1400586d70d960a94a5f81352d3223242ed8207038604fc0b8816b1af608740698dc32cfa05bc8a9901f22ba45d48bb917300aa14ac014416f80160b7c907920b241a40a4817846882d704d4041803b0dae5a640058daa827f002c93b9171239240e40999270826b022c15294bf0dae1b44041803b006a5154001828500163004ac480bb2c56176c525872f05e2212409a815927ae04fa0acc269068a08740668263035d04fe04582a5297e00d40058c0101760994142803b01061b5c09a85db05e2002c1aa83571bee37a40b7813f203e13248b9413f80160be40b59286826b49dc8e4927b207249d402a84ff012e5b7c938409789921d42045c083007600d4a2a8003050a002c15886d10dae1b2c12b8f4d01165a64396872b0002176c52588c90386025c09a827506ee012403f83a90de60b1c5ae826909020de40e88024826b0414b2f8b5d1af5025e525872d00021cacb4c8003001649dc8b8903924e2132404b837700fe1bcc22d9274812f04141fa408b80761b2c36b86d10562020c01a9455050a002c60080b106321cbc424808b012e09d4138834901760334025928904d242245ae40978016022c60080b106321cbc4249455020a09a49eb8096820b176c12b8f4d043a5c3c0e240978bb62d74844965f251215049fe9492811749dc8b8927b20724f5c93884c90a2239d2041c0ef00771b5401d407982b204d201dc03b01ce03a404580830126025c01a945500060a1400586d10d960abc15394bf027e2324b4c807908a208bc25680a129ea12cc95581f9038604140b881791886565c5d883c1119d041693b917124e249d493984c308b501e609f803b054e52fc46482af0da2020c04b8035050a04140b8817902fe565c03c417f80163d4416f8f2c80f3515404986d10106025c00180a100f105e6005916f05be481a0b8c00b22f20b7c9084105ad32))) (q (ReplayFast.packedGroup 6 0x2ac5258207015a073c01b8715281e4d34084867d034e1e7a056c0090052014c053806f0156176c1038a4b0676536406d88c90446056c34c80371c2200c40d140ab8d320254336871480df029c02980090e561cb434c8029001602b406580cd043a07240ea80370e2a3844a078f2508be1bcc33683832512130408b802b01ee042c10380c700de0e143ce84bf068206741b480b301564a4c27e92a4815745e48209345254222dc92d406f8052002c1ba83ed015640dc8b7926724d6471c9e48ec100dd042e02980ad0196029c0048e11019a087401486990e2a19b408b802b0982503c0e4845f07061bcc79281cf03aa02fc395872d01ce588403d810b015604461a0815481fb00a4005827d06ea0fb481b916f24ce498409991c6815b002402980a7015a176c220844f0e5a1a64014800b006e1c54a078f25046e00c420882c50706130419f835d06ea40dc8b791c71c2649ba059c1d7253502b6004803f29ea00a4396872b00f658840748441089e1a6414b8037281e3c94a1c8237024e12cc01180c72a32104426083a306ba0444acb80ab038e18d2053c43b087e029a037c06f24c1029e02980a729fe002440282970ff61c44395872d0d3200a458194392a2202b45258207046e06e406380490982091417487490bd2597494484bf0156088c259804b09b102ae014800b07da0dd4903926b24ce471c932926309fa02aa056c053014e002414b8b030e6a50e4a7f8805017e1cb4014800b01d2039cb10830b004a02b4a8d836d046e33c49d28f6c815b5884402830b004a1fec38880bf0e561cb434c978d0eca1b2412280ad06ce0fb415f8048815b06cc7b682c0814f002401480a7119210dc18094bf28724172029c053012f03f400486991e4901ee26a851680a7002412780ef0e5a00a43fd82370372025421d80fd001200a4127872b0e5a002c11e804903cd008e0e78022801b399c006403d83f200c406580cd00790146134819b011500f6112814d07d9008e1ad84aa801300a4056943f0012213c36990550046014c38f95891d020642011c03d005202b4a1f800b22fa5bd4056802301661bdc0294023807a002482a8029015a50fc00580532b1245d48bb915d004613fc02a84c70986407cb108184807b02b401e80b300a61c7c37b403d80121b4c05696df00a2025c944971500124154014848b007a002c132807a80a746ac00440518012415404b928902561b4c7bd800f19b61b1c25b971500a600f43668029015a50fc00591ab0e3630e48228051099212640c2412b8da63dec00c884f2b0e05aa04bc03d00a6025c09580090da6213c01480ad287e0642095d6f500121b34369884f005202b400583d52c42485c947928723aa1cbc261816502d24a5a04bc00920aa1b4c01480ad0162101a029c03d00164a7a01ec00920aa02b4014803d012e213c9e78052812f002482a8097015a02cc01486d30255025e01e800920aa02b40149289033e014e3698f7b0032014c0078cdb0d8e12dcb8a848b05c61b34427943f00161cbc203902902ae1c6c61c91bf00a20a2c24c80972415067e00486d31ef6006482a80ad005204aea1f8407004500f6171803d00121b4c4278029015a50fc39790552b12064201ed6f500121b34369884f005202b4a1f800b007e0f54b10872f20aa562420591bf02ae008c0c284c3007a05a4907407ba50e41148ea806f8d2e0a2c8b640558a56153c4978e2e805f088c72084b28013002c95380090d9e1b24014802f0476015426a848b085e50cca7f88652e1e3a842ed884900de104c041840d05960d2c110406f805e00a402a848b10ca212406e80092a36135452585db03fe3a84b8780ad0e425b6c4b194ff286610bc9e486cf0d92002c03787050462099412e85410dfa524c023834b081a0ea41b48de9289a31cc5f28e6f1d8e1efc762406f805e00a402a848b10ca212400484d51496176c0ff8ea12e1e02b44b194ff085e4f2436786c9001601bc85d86fd29260d2c20683a906d20d9c3a9965b00cd01be017802900aa122c43288490012135452581ff2e1e02b439096db12c601bc21793c90d924a2425f800b04ba14d40238067071a49e2033c5b11bd24e749524055805e00243648029015a07cc004805509ae02b4025802f016207c202ad6f5222e00bc05680b106321cbc424812b005250fc00591791316095c7a6823b00121b242608055203e03a407383d900ce067c03d8483010508c636480ad0052002c058911704ca0e0c02584d704b904ae01780090d9200a4056812b03e753fc1c1412b805e07cc095421f867653820f9c0ad0162002426b80ad009607c636480290246033a095c009005e0be403d84d882475c3c1c14069a07e40f4034903a80f702b405883191316095c7a6823b00121b24014800b01d2039c1ec8067033e07fc24196c30326110493c402f815a00a403d8029005e02b4025943f05c6048c09581578016008c600851509fe485490781d529e904ae0568123005252fca1f800b017610b427f9292824700a4056943f024600240178029279204aca5f84c1001602ec0ab81d7a3a64a3401e929282af13040058da523a104ae004802f00524f2426b80ad297e1304a1f812a816b055c05a412b801640940f99041207a02ec01e903e805f00bc09540b5844a0702017c02f015a00a403dd43f0016) (q (ReplayFast.packedGroup 6 0x408382850da604443668a6d002604146b583f6820b04b40824013843a044400080130216207a088cbb52dea0944069410b909e0264862872f0f661232083c3bd07622e22019c00117363664699803304ae0964a5f8d1c81fb2e3c06d8b910a9a434a07cc33f19ad03de60d84251b3903ae15e813500260492050c0a11735036e5cf860b1721032eb7a8d4c818f60146cd40b5908620fc6ce40ad99922d7a04fc0ab29ca242c4478465108a4cc404f95ce81572e7c2128b5e814308644228b97170e02845c740a39ad2109460640a1829e2e4a04fc147036e305204bcd671a92344469382331ac1020e7a6808305220a24768408b9c5a355c1d88d3481073d3476b828b1e6101e603c8d57077a2e7203cc3bf07862e32037d72b26f6302a033c54d1ae901966428b710766320202ecd49190e34446b2813b1a4d015e6a48d671846349a02acbdf20225d6c37b40519a925cbc6b2403b807601445b4807704da324a002c465000a2e6c0a28d3280a3013c2328b9b00ee324a027cb8d00ee321201dc03b173603e4699403b88ca3f7c02780f91a5900de6cd8b9b1b3236142bc8c18806b2e446a580a31ae900be6aa8d57171a3564c038d4e80534fa4bd7400b9aaa35446ab83c91719001623280048013146487187af2652369c8dc400583c62e6a000c0290012059c0048029000a000ca2a805d006a1c44389805100165a6401d872b0002081c03488c90d761ae40b896f516ba59f401b400b80a2002401a8711109201740029455000600a400584c10bb6292c103839d00aa1cac36986c9056e00041228049070623240f68ecd035601bc0b881612a36052c01797ad016e37dc25f80b500ce33c46c88187013d015602882070982002401a884900ba00140018029001645c481c872b0da61b240008097048a0e0c0f691c900ae49f4145869510f1014600480350e261c44424805d000a51540018029001601e4a7f80512d3201540bf81710e560f6403296f52cfa00dc03486b708ba582c01288cf082a06d471d854b1c7101a603e94b2806f002c05a8e4900d2105401b8e3305ca5f2a02ac0a100a301e401a8849000a515400180090052025401d817f0e561b4c364804900dd00d602e800528aa000c00480510bb6292c01a96990002232402a808316ba022c0ac81068107002402e800500a200044648055006a081c2ed94550d72370c0e1821d010500063968699297e1aec0004055800a002c028903900ba002401a969924e249dc2649171005253fc90480ab2dea49ccb3e805524e902ae81c9277091604cc8e44035801201441038a4b0bb61cb434c805d000a5154001802909821b4c36480011192070c01d81710106087406580cd024606ec38a803500561bcc05680b52b4200bc098806f0156165c08840b5801602d416f917322ea45dc0b29152816b482c27d920e815b00243968051040e1a6402e800528aa176c36480011192070c01d80830e2a1bcc52581bb019a000c065802b043a034c01a802902461b4c00593c9097e009408c81d1269a03f204bd3c9091604fa037c9a907da05e2028c029000a000ca2a805d016a028403c817f00a20194b7a94ff07b20024395872d0d32002ca07871529661bc412681d302921e44acb809680a3039c074806f00a2092a050c07929fe0f6402e80092c3e00140058f7124e249dc03296f524e659f426180ac80cb002434c805d000a000cb8a8065014102d603c94ff07b20174004961f01ce03a401f872b0e5a1a6400294550016130404286d30d921354a8b967d015a05fc00196a90e2a1bc4126970b01060b9c117879e815b48249389277239249cc0b2927480f3017407480050012232403c94be80bb017401dc005007502ae001816303b5029e06580cd00bd027e0058ca1197e0ad4109406f844609a40458347035d017e22882250056027c08a83ac80474664011907880ab13ec02a402fab42012c017405380a63ac475385fd18cd014e23c83c6806f33740cc8dcc80474664739400580a61b4c004800501de5a641038a4b0bb61b1c395872d0d3200a40058037073a074c06381490f2243a4a1184bd16ba082a00fc2bb003d0016002806f01d2014c36980092d3202fc363872b0e5a1a64014800b052e00dc38a8f2500be074c16286f31f322144096928900465c1c15f81530292025c94d88cf014e337c05584fb22e6472c1449260815745dc8e7828924c9029e6e68cdd1c7e386204bc09704124a6c2a6854719ed025e1139268812345e48e8828924cd001603780e900a61b4c00496990d3200a4388829700be0244004871100a61b4cb4c80bf0d8e1cac34c81cf057e001403e409196060aec3bc405f807e02fcbad978d019e017c0e782be80df025c004824f00a61b1c395869900161c440ee807c80a7014c28d806e80a701bcbf9805280d3473c8e68055237d019e034901e80a7014c00480a700de02ac5258229089a12cc023804b0d321c5433e803702121cb40148237281e176c7f2967d2e4a1cac00583cd06d21e7c32d80910c62009403340ab845211340048699007e039c05580cb039200dc38a8e11013e042433e80b4815700243968fe52cfa08a4b92844d0052588401f80090e561cb434c800b052e00dc11b84b3019e04241cf826b2b2e1714048836906ce03aa037c0a700a6002434c802900de) (ReplayFast.packedGroup 6 0xa4a888123024d00b60188ea1008a07fc36486cf050a0024077943f1496176c0298005000200b4a7f94bf2e1e010c01a803d2512099426c94cb0a6a468414a814120b100f685d9727292500d6000805300620114004802d2e1e03bc3678127008e53fc9188ea103fe01e436480050826046c220802f067e0da416582210ea606c42d8402d8d92002452580ef000a11442ed839d050a50fc01640318d92002452580ef000a11442ed839d050a50fc00b802d84fe00a640a8dce801300241ec806304760a140299621000a000400b898b00f200a4bad866d294e574cbc6804107b20374078821d2dda1fdc34d94ff05a6005c75081ff12c6000442e8211081a104c017944d0b6216b49448bdf0a6a15446b58d751ae62e4463b8d6e80531cbc41c898b01ba258ca7f807108a2000404684d5045e56f4b7a8127144e445c6208d7517224f546b740178d320402005cd751ae6352c68983271d8500260058045050a0024a478001002e03a408880ca802f002c022898b03fe0a1402980090cda5d6cb10800500021fdcb7683ab08fe0eb41aa9709002e5bd427a8bdf0085005e0058045050a07fc00280530fee11fcb7683ab075a0d54b84835700020024336975b291e588401692ab2e2a37a494484f70a6a56941ed80291b09002e1428053001219b42224009a91e588400284c10d92021404684d52b7a002c4c5872f10723a840ff800100a6565c11383f9297e01c4002800901d2039c00b8003014e017c05880af038600d48f49195050e49e200bc053050a52fc002847f02260a5c01e80170061002602980012b2e089c1fc81ff297e00143fb96ed08fe0eb4269835706aa0024b848d4b172235bc01a8baa80170014a47822707f20f343968005291e089c1fc808d010a1b3c00580e901ce11447088715045e09341cf84b280175bb402980012b2e001426a95bd291e089c1fc872d07e6023404286c90d9e52fcb10807108a2384438a80bd0de61bd43bf815f0016104c01a9709025e098c1174035944e027a005c035021e0f2c07a800a808735d46b98d4b1aee0344607403780de5cac0f28b8d1ab2352c6a4804f0a9a5f6a017c0e1005e00a401b400d803a5d6c0218225001a4c5204fcba91886042c098809e82172e346ac81df1aa103d6b9596fc81c300bcb958036817b1fdcb76941509a60eb41108bbf06821bcc05e405380a605cc002879308a2014c0c986c70d9a07bc03e408f9a9635dcbec8c0e80b7089c1fc4053909e0a1400280130d8e219402d80ef07060014009884f0e5e000404c93cf00a5016e0008285000a004c427872f013221949e78dfb00a7565c366828514da1b4c002800107a635ac04840138d9a1e4c427845109190016acb828500b6014c0098005000204cc42b94552e4a0c4c1b2947d102a0004142805b00a6001409983130452515421d80e1022201c4047947d10ae5c941b283f281c336645cd8d331b36431c68e408f828e152c5c78d670656349a029d5970026016c002800101ea515421d8001000a016c00980f500a608a414286c9022e0a043678a6d1029014e000800500b6004c07a88572e4a5154142836708720da41148117011e262c22686cf14da1b2426b808d005a0a1414087151c225aa4379824d0382038431a83db034200a40298c51183103d65c68d251aae3554b78828f0655004eacb8013050a215cb92831b28aa10ec7f2813b28fa0d9407a8001020f35ac9a240f58276016c00082850026515421d8fe506360d8c07a81070872104c1ba8071028e152c08581151a52301c69b8d230c16357c0ec850d0285051e6bf8b93065634aa09fcb9f171607345af413b80260a1442b972506365154a3e836706d20d946e784c10002135c08fcde922f62df49414013850a016c1ba800500022e3469283ed1aae047c6a48133009e08ac81b92670222004a08fc28500021b3c536916f023e0cac14596f082670a145c68d251a92355c6aa804f065504560f08b9d302a3672085cd21107a042a07acd671a4e35746888d6901ea34ea083cd991a66366c6be8d1d1a8603d63c3883b01ae09643e288d680b70a14000803b0d9a1b4c536805b04520444acb80cb9ad60fca02dc2850d9a29b4369803b297e00140008d0f1a4a352412c804f23a60a14000959707e6409c6aa802d0a96032a002c001020e0a1422a80f507da001402d8849218a29b4099811480b70a1422a80f507da000402d40f5800a00040838285007604544248033010e1fec00182bc80671ecc0b9829e800b565c0024013ac425c5493084c324c5001614280050026000401980f5026252fc82e812d026b50e40774131864e11541428130826704b48258295230d04c66568d1f01a2301207ac4550002001414283ed00b7041c9344033800a004c00080c700650016acb8285007600140008107022900ee427823b28fa53fc3909055058a4e9c00f805a800b0a1422a86d30026000408394bf0d9a29b4002832708de32b2002c7b7020e115414292a923a645ec145805d20865d6c1fd80050156031c422846526621fac0db8c1c800b410c3db845524f200141b380f50bde00ecb1085b082574a247a093ce824b344c71f8d2882330a1442e94a680270a1422a801307da00040838105022b0a1442e8a6d07f1004eacb8012821734746858b871a2201dc45c4013843a)))) (q (q (ReplayFast.packedGroup 6 0x355c6058d4d1a7211240a2860d1082398a018c845037e5cbc4b780311886266c20b97b3180d00d65c680ad2e5d00c64b7899b1a8a5ecc691402f893a0ce2016cc7f143228745b88c81192e324c6458c89190e112c0a2883d0c72085c49380d70e32039430597db09c225ac4b68c8f067201cc03a893b10d624e426284a110e655cc0c480fb1922136c05484df10ce216c4318877005a06a40c695350fba320a016c195018a586429387890e06227a014cb8d173602ac07e401d9a4a355cad88d54801f30346b48d652fb23522005cd551b3234cc006838e8013001400083ed0012540c7f28c8a801300040028b71190205142258c9507da1e1c1b195032fe6320c64b8bed0f8a20ec107818d03590016142800504460024014801d0106002c35d800f1f1a00ac19780ec80570294111821e801700240148285000a0074874800b00023704bae808a80530024002828500521aec387801b84ae3d3411185db043d00661118dfd2a35003e11d8005050a417400780190036080a014c005044600241428029287e0dac71a4029801200a2012cd1d1a3e30ac685400d818e3552005c009000a0a1400586c7014a0034a11401da87e511c580801c80170004002800d0d9a1b4cacb82230012034c1428a6d00150076026919c8013001414280810012212400e823b2c36392c35d905d00430124397401d800a020404a82850446007401a9597291e0004065401da97e00240028095000201647cc801d10623d34006802d0ee252a468b8fc50912009200ec0051f320164acb94bf012a01c41428001005e1b1c36680051f3201640048001001a007403e81370e2207fa004c005006e054401882850012586c11d80890102088c01094ff01ba0cec05c80d480430a14004800504460204044961b006e0544018818104765464335867500420434131802b06da056cb7640378012001404a8037006243a4000808b023100de14280091c96586c00280890102213c36383d920ba0294a7f833b03a61bec0c74031800a00240bb83d1050a586c002808901020a0413d867529fe063c19d4009800a02541428001297e0024b10948f28c60cd4018882d013210ac121869b006e43a4a8e8ebf005900de000817b1d7e047a018c285000a0254004866d0062111402240318062523c02d4031800a146c0028009006e0f440184037800a02541428223010200d40bb80ff0baa52cc0ff40318002001404a82850446020401a8f7b291e5884a5f80971d7e0fcc018854b303500d619a80df25125bd45da92ab292e207441184ba801352fc002809500e20a14000959700b23e64004802f813210acb108ebf00b9002e6b5800a805b349c6888e3f1a9100960928d4a803b030c5218e3f149900361f480048013001404a884f0e5e0024b4c80bf291e1b34acb8001088a04ac6b586f1001605ec15f814880170fdc17080908013213c3978005044603c43fb824f109e0224708844504c609343d98266800b00240b98285000a014c0048849001603bc9d3943f0059001600580ef001200140b9884908a21cbc36480490242000a005d597001205cc006803f00122124029800508a20a14000872f274e5884a47807b0e225bd498e802f2eb636d400e95d3004635ac07180cf05ca0ae4a2a8621046a0ebc0058025006200d426e91f5050e469a01acd53064e346a018cd4d064e3452017c28500122124029807b2dea1cbca47800508a200043648049047629745378a570a920fca006c00d00122124b9283cd0009008e42482370e5d0036000805300f20a140028009001a0074bad884908a2525c0b9872f274e5884a47866d294e0b946b584f5297e08d40058023004a0a1c8f690870a3a47ea006c08d0fee0034a2a945d08b200bc416871b0e3a37ec1d6823f04c60d3401a402f90921144000872f2c421b240248711100a02dc2858a56801b212422881730e5e0034364868500910036424845100021cbc9d384d50d920124388982d305e602cb7a8197149a297452b854906a50026acb800d0062002438f800101321c8438e8285005e06f40fb8106805f0034077805300620004004871d050a00bc01b86bf02462d746b38d691aca35240688c0c806f00340188009000202640778285287e1c7c083400d800a0024c2e95970002014c004872100620a14bad9587000a20b46fd800d0e3e026438d8451006e00fc07480e72f1a4c54079806106ae0d543959621263a35ac0e58265253e45e48848039254100de004872100620a140028053105a37ec038871f00021fdcb7680c9075a11fc1aa97090e5658841428d6b00aa010a018c0090e4200c40778a4b0e3a001414283830e3a1c6c41683ad282a08fc01ac6cf044100c60048085000a00c40ae81030fee1c841428dfb09821c7c00080990e364c74395962104ca02ca018c0090e420a146fd882d000a50541d6823f0d9e090a017c28524021a74016d4a7005100260298285005a19b4222898b050a014c016866d088a1cbc41c8045001203bcb6f943f000a00c4a5f970f294e049c34d8047005e104c1cb402f8002014c03c80ef017e00bc85f8a27050a00dc6aa8b9b1aca306423080772a7e243c0f294f280630a1400480ef1496001422885db073a50fca888028805b0024002803126ce00b2018c6c9149603bc00284510bb60e74142943f0096) (q (ReplayFast.packedGroup 6 0x322464982a90c1608741c3948719061e1400e400b8002001c8748017001a258ca5f812d003e52f4b87800a803f00344b1800721d2001400086d72e1e0aa200ec1fb191d006e5c780411ac9005e00689630e4248c400390e9000a0004427801b0daa005c36686c7190a2dc464b8c8919264f3c1d98c8b19021e4c015401b801a1b4c42789630e4253fc918800721d2001400086d50d9a321464b80210832320c165801e8033422435c84ad096d004e96c92ab209603bc26496df25950036acb800c801f3decb8a952a801b000400390e90026003400e800f0032010c00d401d80662e6a00dc01d042e006c6a48d571ab2343c6a58d4d17e600da00dc217016a0f0400d81fd095900765c68b871722036c5c9803f016a0864017400f8002001c874801300860034016801908a24a24b7a80bb0d7200946e18a4b01de176c106821d017e0e7458184bd095a4fcc24583310da204ac41c881b0e5a060c0e1801d001e00ce6cc83c11aa9003e329896b11ea003c6ac8c0b2bf234e2007c3c11b3a03dc60d95c11abe3512006c00725b2010c1ca801908a2001c87480011ad65bd40128a4b01de176c02580d3073a08ec2458f97043a1b44007812b10361cb40c1848f001a1534047402587b212b4955401980321aec019401980860004009800721d234240228001000e43a400980430052342494480bb009601c401a926723ba488400c8303004900d601a8049008d012eb7a86b90e3e010c00390e9000a000407780d3094e087415882a880930dec1958d54808f34cc694854d1a4d01166b592d880670f640828135050500a66848b9b006600a2021c013000e43a400280010d921b5c50d8c8516e2325c64a8c891926182c1e083872e56521c64184130efe1e1c12481e9190101066b383d71a4d00fe5c695bd014100b60198035078235540168d48806b359c0338d9880672e3c5cd854d172100b62a68d4a803b2e345cd80ab027d006e6b38d1f1b3235fc0a78d8e803300745c64013800e213c00c86d50d7651f436687930026006cb0a402b83a602741838c830666324200dc23b0e5e0d0c1214019800e43a4002800100321b543668c8516e2006c50d884f0e5e02641219267076632041a1817480371b54000800516e2001c8748c850032004c64083b325b1006636a8001000a1b4c64381eb0023000400280348013212412b8f4d047605ba003c009054a002400880070446008c12b8f4d0d761c3c82e9511003200ac00d83dd29fe1c84b7680af0cda026cb614011801208a4008802384ae3d3403185db00d5001e00482a5001208ec00280010046324c0038c97005a1aec0b98014804708ac4b18200800f00040028023190e32145b8800904ae3d3411d83af2fb22fb410e811119165d4c20c8c83033601ac35d870f040a092400340238012008c114811700230a941149455001208eca8883fd29fe1c8406e83110021008e00482a50012565c011823b006600b2011c009054a002436982571e9a08ec1d7800500020fb4154821d022e008c06e970f011a08ba011d5110013002428d8022807b4a245da80d300da53da011c02310920024a5f83af000a00041e883e907ca021c0b98c8118fe321464a8787108632240188c87292e52cc64586b70e32151c0da8c171906324cb0581a50bde362c6484031800a000464487110d32286c04a814b2f5a0adc1038c931916042410c854905d2062c64740238012146c0118009075e001400083d107ca320464b8c85192a00c464381eb00731e1c60b80358a9a3222018c223000a000404a814b1496324c10c97612cca3232011c3e90011008600080051926325c644812b1ad60e0200ac45110920082004d4bf075e002401182af05560f3c1f395970bb6021c38880ef2d4a304436b838b0d96540c0008015173634cc6cc8d551aca0e3c01f8b08802b176c043871101de5a94608820714960e7436b838b0d96540c0b98001006a085c00a803d007e2c0c01c8030807f081c10e821a807b1b5c000854d1ad6295c01cd6f50586097a00ad5030002352402b8015187e01b46b54035971e2e442a680288047540c01683d30002001450d8033190e19b4a319503190a3254421845118fe05cc4248087292e4e9c011824519160b9407c8c8908ba06e438c8c830a8e582c3e88039192500ce228817310921b24010402d8002001450d884907da0af40194009875e00241e983cd079e00d4acb8001000a321c5b88c85042a325c64a883b297e31fc64982a9043a04446459753029e00b201ad5970002001400483cf16e20f346428215192e0f4c64a83af19260aa410e900d191632242a488c1031600b620c8035191d00a65c48b8d18562e7200ac02d1ac90026a5f800907ce1b5c1ef82ab055e0ebc01e959700020f9c1ef83af0017289c01f80290016023c2a680151a4a5de46ab4015816a5cbc0df829b082625dc00a8911180e5e6c69b403f971e359c6938d4901460e3a01ed59701de1b4436b80cd092e081c365821d1b86000401e8b5d1ac900f607780010dae08740698d6b0da2033424b82070d96370c5ae802d971e359c6938051042e2104209801480130ebc002800118fe325c00483e30da6565c6428c8719265f645f6821d0222322c2a5802c80731aa464840378c160ce40a796d8806b07146414031806a00c46928d0f1a96) (ReplayFast.packedGroup 4 0x1b5464280032b2e324c10c88450da6321c1118c8b001e053c0a98c8e8007001c87480050002002c00680031a1236b43658173002a272453a83c11499000e009800d0032002c424800721d2000400b86cb0e56002400a84ad0006272453a8c13149a2994209884300e22eaa009c00b1092001c0008013002f007c3974013ab2e003400c86d7000e43a40008029003a006c022872b00321b5c365800b000e5bd401e801303ea005a00dc001000e43a400680190dae00a40058d671ab6349c00d8d650f0e35aca43806d0c1a303200ec003148629d45268413071d00660028001003a32040068c95000e43a4642884316e2002c4248021190e525c00c8c8b0b7e56ba010c0050002007464080071436002c3648015003f0264934401d800200145b8800d192a001c8748c85042a002c0a2837b004e308c038899f132e104c44888e702da20d408e833106fa0de43bd943f191a111ca9b8bec802f1c4c4248245045a3b32006c00b000e43a400280010daa286c15e800d00ca05cc239400dab2e002c00390e9000a000436a86d30d9a1b1c50d8c851912324c643854d01825cbc04c841301d61c447d2806880170034a5f800721d200140008017001634241388dac8017005c00694bf01ba258ca7f800721d20014000800b04e232145b88c97192a))) (q (ReplayFast.packedGroup 3 0x4e9c1bb4009800a000400390e9190a003464083b5192a213c01d86cd297e002c0048c7e801b001c006800f8006024c609822301b1003600788490002001c8748005190a00340018223007a322c00881eb190e325410c854b24ce5ddc8628787294e0fc46404011801e00140068001192a001c8748c85000600c4043400f800a00040f58001000a003c6438c97001a325400390e9190a0864008818b2e5e00e4647841919025fec641400f800a00040038a1b0006088c094400d8002001436a86d3190e000cacb8c930d9a213c11180070016322c007854b02a65d04969400b8006088c01e812a8013000400390e9000a) (q (ReplayFast.packedGroup 2 0x11444248a1b002a00349d386bb07e1002e000800503d60004002800721d23214004800b192a000c0a884511436088c006866d00fe0d0419f8c83092a323409e817d011209bc131815b052500360018223000e5c7c04a81172956056c09c400b800600040028a1b0446213c02c94e300465444390827910ca) (ReplayFast.packedGroup 0 0x3800f000a00040058c97000e00240b9800302a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40501 : (runProg 6 (evenMask 217) (s40501,get4 s40501 0) p40501).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h44 h72 h86 h88 h90 h102 h104 h108 h116 h120
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s40501 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3221,(R (R Z6682 u44 44) u108 108),(R u1 Z4 1)⟩,⟨(R u79 Z751 79),Z4146,Z7387,(R u79 Z751 79)⟩,⟨Z1478,Z5071,Z1478,Z1478⟩,⟨Z2357,Z5504,Z2357,Z2357⟩⟩,⟨⟨(R u72 Z172 72),Z3412,(R (R Z6912 u44 44) u108 108),(R u72 Z172 72)⟩,⟨Z967,Z4322,(R (R Z7524 u88 88) u104 104),Z967⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5195 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2536 113),Z5752,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3598,Z7071,(R u1 Z421 1)⟩,⟨Z1129,Z4546,(R (R Z7725 u44 44) u108 108),Z1129⟩,⟨Z1928,Z5297,Z1928,Z1928⟩,⟨Z2753,Z6094,Z2753,Z2753⟩⟩,⟨⟨(R Z614 u108 108),Z3810,(R (R Z7222 u44 44) u108 108),(R Z614 u108 108)⟩,⟨(R u90 Z1339 90),Z4933,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2141,(R Z5396 u86 86),Z2141,Z2141⟩,⟨(R u63 Z3019 63),(R Z6386 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 Z3251 127),Z6753,(R u65 Z28 65)⟩,⟨(R u79 Z788 79),Z4194,(R Z7427 u104 104),(R u79 Z788 79)⟩,⟨Z1514,Z5090,Z1514,Z1514⟩,⟨Z2384,(R Z5623 u102 102),Z2384,Z2384⟩⟩,⟨⟨(R u1 Z200 1),Z3462,(R (R Z6952 u88 88) u104 104),(R u1 Z200 1)⟩,⟨(R u116 Z1000 116),Z4354,(R (R Z7551 u88 88) u104 104),(R u116 Z1000 116)⟩,⟨Z1771,(R Z5213 u102 102),Z1771,Z1771⟩,⟨(R u113 Z2572 113),(R Z5794 u102 102),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z472,Z3642,(R (R Z7123 u44 44) u108 108),Z472⟩,⟨(R Z1180 u88 88),(R Z4608 u102 102),(R (R Z7754 u44 44) u108 108),(R Z1180 u88 88)⟩,⟨Z1944,(R Z5326 u86 86),Z1944,Z1944⟩,⟨(R u127 (R u120 Z2841 120) 127),(R (R Z6152 u44 44) u108 108),(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R u79 Z657 79),Z3864,Z7253,(R u79 Z657 79)⟩,⟨Z1382,Z4953,Z1382,Z1382⟩,⟨Z2180,Z5432,Z2180,Z2180⟩,⟨Z3071,Z6462,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u63 Z3270 63),(R (R Z6799 u88 88) u104 104),(R u65 Z63 65)⟩,⟨Z864,(R Z4256 u86 86),(R (R Z7463 u44 44) u108 108),Z864⟩,⟨(R Z1550 u86 86),Z5134,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5685,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨Z265,Z3519,(R (R Z6996 u44 44) u108 108),Z265⟩,⟨Z1044,Z4464,Z7635,Z1044⟩,⟨Z1818,Z5250,Z1818,Z1818⟩,⟨(R u113 Z2634 113),Z5843,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z507,Z3684,(R Z7156 u104 104),Z507⟩,⟨(R u90 Z1264 90),Z4676,(R (R (R Z7798 u44 44) u104 104) u108 108),(R u90 Z1264 90)⟩,⟨(R Z2027 u104 104),(R Z5357 u86 86),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2940 113),Z6230,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z695,Z3915,Z7296,Z695⟩,⟨Z1413,Z4990,Z1413,Z1413⟩,⟨Z2215,Z5457,Z2215,Z2215⟩,⟨(R u63 Z3126 63),Z6526,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3322,Z6861,(R u65 Z116 65)⟩,⟨Z934,(R Z4286 u86 86),(R Z7502 u88 88),Z934⟩,⟨Z1629,(R Z5158 u102 102),Z1629,Z1629⟩,⟨(R u49 Z2511 49),Z5725,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3559,(R (R Z7027 u44 44) u108 108),(R u79 Z340 79)⟩,⟨Z1082,Z4508,(R (R Z7680 u44 44) u108 108),Z1082⟩,⟨Z1879,Z5270,Z1879,Z1879⟩,⟨(R u49 Z2707 49),Z6030,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z565,Z3737,Z7191,Z565⟩,⟨(R u90 Z1323 90),Z4906,(R (R (R Z7826 u44 44) u104 104) u108 108),(R u90 Z1323 90)⟩,⟨Z2104,(R Z5376 u86 86),Z2104,Z2104⟩,⟨(R Z2989 u26 26),Z6326,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z727 15),Z4098,Z7342,(R u15 Z727 15)⟩,⟨(R u90 Z1432 90),(R Z5028 u102 102),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2326,(R Z5479 u102 102),Z2326,Z2326⟩,⟨Z3177,Z6624,Z3177,Z3177⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3225,(R (R Z6688 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u79 Z755 79),Z4160,(R Z7400 u88 88),(R u79 Z755 79)⟩,⟨Z1494,(R Z5076 u86 86),Z1494,Z1494⟩,⟨Z2361,Z5591,Z2361,Z2361⟩⟩,⟨⟨(R u72 Z178 72),Z3427,(R Z6932 u88 88),(R u72 Z178 72)⟩,⟨Z972,Z4330,(R Z7530 u88 88),Z972⟩,⟨Z1723,(R (R Z5199 u86 86) u102 102),Z1723,Z1723⟩,⟨(R u113 Z2540 113),(R Z5757 u102 102),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3615,(R (R Z7088 u88 88) u104 104),(R u65 Z434 65)⟩,⟨Z1136,(R Z4554 u102 102),Z7737,Z1136⟩,⟨Z1932,Z5312,Z1932,Z1932⟩,⟨(R Z2776 u56 56),Z6104,(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨Z618,Z3823,Z7236,Z618⟩,⟨Z1349,(R Z4939 u86 86),Z1349,Z1349⟩,⟨Z2145,(R Z5402 u86 86),Z2145,Z2145⟩,⟨(R u63 Z3031 63),Z6408,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3255 127),(R Z6779 u88 88),(R u65 Z32 65)⟩,⟨(R u79 (R u72 Z792 72) 79),Z4208,Z7436,(R u79 (R u72 Z792 72) 79)⟩,⟨(R Z1522 u26 26),Z5095,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨Z2393,(R Z5654 u102 102),Z2393,Z2393⟩⟩,⟨⟨(R u1 Z212 1),Z3488,(R (R Z6977 u44 44) u108 108),(R u1 Z212 1)⟩,⟨Z1010,Z4364,(R (R (R Z7560 u44 44) u88 88) u108 108),Z1010⟩,⟨Z1775,Z5218,Z1775,Z1775⟩,⟨(R u113 Z2577 113),(R Z5801 u102 102),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z486,Z3654,(R (R Z7132 u44 44) u108 108),Z486⟩,⟨Z1193,(R Z4620 u102 102),(R (R Z7761 u44 44) u108 108),Z1193⟩,⟨Z1977,(R (R Z5343 u86 86) u102 102),Z1977,Z1977⟩,⟨(R u127 Z2852 127),Z6172,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z671,Z3874,(R (R Z7267 u44 44) u108 108),Z671⟩,⟨Z1390,(R Z4957 u102 102),Z1390,Z1390⟩,⟨(R Z2184 u108 108),Z5441,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3094 u44 44),Z6472,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u127 (R u120 Z3292 120) 127),Z6818,(R u65 Z67 65)⟩,⟨(R Z886 u26 26),(R Z4268 u86 86),(R Z7470 u104 104),(R Z886 u26 26)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5139 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2454,(R Z5708 u102 102),Z2454,Z2454⟩⟩,⟨⟨Z272,Z3528,(R (R Z7004 u44 44) u108 108),Z272⟩,⟨Z1063,Z4472,Z7641,Z1063⟩,⟨Z1831,Z5256,Z1831,Z1831⟩,⟨(R u120 (R u116 Z2679 116) 120),Z5853,(R u120 (R u116 Z2679 116) 120),(R u120 (R u116 Z2679 116) 120)⟩⟩,⟨⟨(R u15 Z531 15),Z3697,(R (R Z7163 u44 44) u108 108),(R u15 Z531 15)⟩,⟨Z1273,Z4696,Z7804,Z1273⟩,⟨Z2032,(R Z5363 u86 86),Z2032,Z2032⟩,⟨(R u113 Z2952 113),Z6264,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z705,(R Z4058 u86 86),(R Z7309 u88 88),Z705⟩,⟨(R Z1418 u26 26),Z5004,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R Z2237 u108 108),Z5462,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3138 63),Z6562,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3326,Z6873,(R u65 Z127 65)⟩,⟨Z938,(R Z4294 u86 86),(R (R (R Z7507 u44 44) u88 88) u108 108),Z938⟩,⟨Z1645,(R Z5163 u102 102),Z1645,Z1645⟩,⟨(R u49 Z2524 49),Z5733,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z390 72),Z3575,Z7036,(R u72 Z390 72)⟩,⟨Z1086,Z4516,(R (R Z7692 u44 44) u108 108),Z1086⟩,⟨Z1894,(R Z5278 u102 102),Z1894,Z1894⟩,⟨(R u49 Z2718 49),Z6050,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z586,Z3756,(R Z7195 u104 104),Z586⟩,⟨(R u90 Z1327 90),Z4916,(R (R Z7833 u44 44) u108 108),(R u90 Z1327 90)⟩,⟨Z2110,(R Z5381 u86 86),Z2110,Z2110⟩,⟨Z2997,Z6344,Z2997,Z2997⟩⟩,⟨⟨(R u15 Z735 15),Z4116,(R (R Z7348 u44 44) u108 108),(R u15 Z735 15)⟩,⟨(R u90 Z1436 90),Z5050,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2344,Z5484,Z2344,Z2344⟩,⟨Z3195,(R (R (R Z6634 u44 44) u104 104) u108 108),Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3234 63),(R Z6724 u104 104),(R u65 Z20 65)⟩,⟨(R u15 Z761 15),Z4176,(R (R Z7404 u88 88) u104 104),(R u15 Z761 15)⟩,⟨Z1499,(R Z5080 u86 86),Z1499,Z1499⟩,⟨Z2365,Z5601,Z2365,Z2365⟩⟩,⟨⟨Z182,Z3437,(R Z6939 u104 104),Z182⟩,⟨Z978,Z4338,(R (R Z7539 u88 88) u104 104),Z978⟩,⟨Z1735,(R Z5203 u86 86),Z1735,Z1735⟩,⟨(R u49 Z2548 49),Z5766,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3619,(R Z7094 u88 88),(R u65 Z446 65)⟩,⟨Z1153,Z4568,Z7744,Z1153⟩,⟨Z1936,(R Z5317 u86 86),Z1936,Z1936⟩,⟨(R u120 Z2781 120),Z6118,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u15 Z631 15),Z3848,Z7240,(R u15 Z631 15)⟩,⟨Z1364,(R (R Z4943 u86 86) u102 102),Z1364,Z1364⟩,⟨Z2155,(R Z5407 u86 86),Z2155,Z2155⟩,⟨(R u127 Z3050 127),(R Z6424 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3259 127),(R Z6786 u104 104),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4224,(R Z7446 u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1530,Z5101,Z1530,Z1530⟩,⟨(R Z2398 u102 102),Z5662,(R Z2398 u102 102),(R Z2398 u102 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3495,Z6984,(R u65 Z226 65)⟩,⟨(R Z1017 u88 88),Z4428,(R (R Z7573 u44 44) u108 108),(R Z1017 u88 88)⟩,⟨Z1789,Z5237,Z1789,Z1789⟩,⟨(R u49 Z2609 49),(R Z5807 u102 102),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z492,Z3665,Z7139,Z492⟩,⟨Z1235,Z4636,Z7768,Z1235⟩,⟨Z1989,(R Z5347 u86 86),Z1989,Z1989⟩,⟨Z2912,Z6186,Z2912,Z2912⟩⟩,⟨⟨Z685,Z3879,(R Z7276 u104 104),Z685⟩,⟨Z1399,Z4962,Z1399,Z1399⟩,⟨(R Z2188 u108 108),Z5446,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u116 Z3099 116),Z6478,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u127 Z3296 127),Z6837,(R u65 Z71 65)⟩,⟨(R u90 Z904 90),(R Z4272 u86 86),(R (R Z7481 u44 44) u108 108),(R u90 Z904 90)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5143,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2478,Z5715,Z2478,Z2478⟩⟩,⟨⟨Z300,Z3538,Z7012,Z300⟩,⟨(R Z1072 u86 86),Z4482,Z7651,(R Z1072 u86 86)⟩,⟨(R u116 Z1847 116),Z5261,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u120 (R u116 Z2686 116) 120),Z5962,(R u120 (R u116 Z2686 116) 120),(R u120 (R u116 Z2686 116) 120)⟩⟩,⟨⟨(R u79 Z544 79),Z3706,Z7173,(R u79 Z544 79)⟩,⟨(R u90 Z1315 90),Z4714,(R (R Z7811 u44 44) u108 108),(R u90 Z1315 90)⟩,⟨Z2083,(R Z5367 u86 86),Z2083,Z2083⟩,⟨(R u113 Z2958 113),(R Z6294 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z715,Z4072,(R (R Z7313 u88 88) u104 104),Z715⟩,⟨(R u90 Z1423 90),(R Z5012 u102 102),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2295,Z5466,Z2295,Z2295⟩,⟨(R u127 Z3153 127),(R (R Z6584 u44 44) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨Z141,Z3352,Z6902,Z141⟩,⟨Z948,(R Z4299 u86 86),(R Z7512 u88 88),Z948⟩,⟨(R Z1656 u88 88),Z5176,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2528 113),Z5738,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u88 88) u104 104),Z3585,(R (R Z7048 u44 44) u108 108),(R (R (R u72 Z403 72) u88 88) u104 104)⟩,⟨Z1090,Z4524,(R Z7705 u104 104),Z1090⟩,⟨(R Z1918 u102 102),(R Z5283 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2731 113),Z6062,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z590 u44 44),Z3761,(R Z7204 u88 88),(R Z590 u44 44)⟩,⟨(R u90 Z1331 90),(R Z4921 u86 86),Z7839,(R u90 Z1331 90)⟩,⟨Z2121,(R (R Z5385 u86 86) u102 102),Z2121,Z2121⟩,⟨Z3003,(R Z6358 u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z743 79),Z4124,(R (R Z7357 u44 44) u108 108),(R u79 Z743 79)⟩,⟨Z1452,Z5060,Z1452,Z1452⟩,⟨Z2349,Z5490,Z2349,Z2349⟩,⟨Z3199,(R (R Z6654 u44 44) u108 108),Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3247 63),Z6742,(R u65 Z24 65)⟩,⟨(R u15 Z768 15),(R Z4189 u86 86),Z7412,(R u15 Z768 15)⟩,⟨Z1504,(R Z5084 u86 86),Z1504,Z1504⟩,⟨Z2377,(R Z5608 u102 102),Z2377,Z2377⟩⟩,⟨⟨Z187,Z3454,(R Z6947 u88 88),Z187⟩,⟨Z987,Z4346,(R (R Z7546 u88 88) u104 104),Z987⟩,⟨Z1762,Z5209,Z1762,Z1762⟩,⟨(R u116 (R u113 Z2568 113) 116),Z5772,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨(R u65 Z452 65),Z3635,Z7108,(R u65 Z452 65)⟩,⟨Z1168,(R Z4592 u102 102),(R (R (R Z7749 u44 44) u104 104) u108 108),Z1168⟩,⟨Z1940,(R Z5321 u86 86),Z1940,Z1940⟩,⟨(R u63 Z2826 63),Z6138,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z646 79),Z3859,Z7249,(R u79 Z646 79)⟩,⟨Z1371,(R Z4947 u86 86),Z1371,Z1371⟩,⟨Z2168,(R Z5413 u86 86),Z2168,Z2168⟩,⟨(R u127 Z3061 127),Z6442,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3264,(R Z6795 u88 88),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4248,Z7452,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u90 Z1538 90),Z5125,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5672 u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3505,Z6988,(R u65 Z237 65)⟩,⟨Z1027,Z4444,Z7595,Z1027⟩,⟨Z1813,Z5246,Z1813,Z1813⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z5813 u102 102),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u90 Z499 90),Z3672,Z7148,(R u90 Z499 90)⟩,⟨(R Z1257 u26 26),Z4656,Z7783,(R Z1257 u26 26)⟩,⟨Z2002,(R Z5352 u86 86),Z2002,Z2002⟩,⟨(R u49 Z2921 49),Z6212,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z691,Z3883,(R (R Z7285 u44 44) u108 108),Z691⟩,⟨Z1403,Z4980,Z1403,Z1403⟩,⟨(R Z2210 u44 44),Z5453,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u116 Z3115 116),Z6510,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u127 Z3300 127),(R (R Z6843 u44 44) u108 108),(R u1 Z100 1)⟩,⟨Z922,(R (R Z4279 u86 86) u102 102),(R Z7490 u88 88),Z922⟩,⟨Z1623,(R Z5148 u102 102),Z1623,Z1623⟩,⟨(R Z2504 u104 104),(R Z5720 u102 102),(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z3547,(R (R (R Z7017 u44 44) u104 104) u108 108),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1078,Z4494,(R (R (R Z7668 u44 44) u104 104) u108 108),Z1078⟩,⟨(R (R Z1866 u104 104) u108 108),Z5266,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u116 Z2693 116),Z5986,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u79 Z555 79),Z3719,(R Z7181 u104 104),(R u79 Z555 79)⟩,⟨(R u90 Z1319 90),Z4730,(R Z7819 u104 104),(R u90 Z1319 90)⟩,⟨Z2089,(R Z5372 u86 86),Z2089,Z2089⟩,⟨Z2977,Z6306,Z2977,Z2977⟩⟩,⟨⟨Z719,(R Z4086 u102 102),Z7321,Z719⟩,⟨Z1428,(R Z5021 u102 102),Z1428,Z1428⟩,⟨Z2317,(R Z5473 u102 102),Z2317,Z2317⟩,⟨(R u127 Z3164 127),Z6608,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3375,Z6907,(R Z162 u8 8)⟩,⟨Z961,(R Z4310 u86 86),(R (R (R Z7517 u44 44) u88 88) u108 108),Z961⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5183,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2532 113),Z5745,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3593,Z7058,(R u1 Z408 1)⟩,⟨Z1094,Z4534,(R (R (R Z7713 u44 44) u104 104) u108 108),Z1094⟩,⟨Z1923,Z5290,Z1923,Z1923⟩,⟨(R u113 Z2739 113),Z6080,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z602,Z3765,(R (R Z7208 u88 88) u104 104),Z602⟩,⟨(R u90 Z1335 90),Z4926,Z7851,(R u90 Z1335 90)⟩,⟨Z2131,(R Z5390 u86 86),Z2131,Z2131⟩,⟨(R u90 Z3009 90),(R (R Z6374 u88 88) u104 104),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z747 79),Z4132,(R (R (R Z7378 u44 44) u104 104) u108 108),(R u79 Z747 79)⟩,⟨Z1464,(R Z5064 u102 102),Z1464,Z1464⟩,⟨Z2353,Z5495,Z2353,Z2353⟩,⟨Z3211,Z6668,Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3222,(R (R Z6684 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u79 Z752 79),Z4148,(R (R Z7388 u44 44) u108 108),(R u79 Z752 79)⟩,⟨Z1481,Z5072,Z1481,Z1481⟩,⟨Z2358,Z5505,Z2358,Z2358⟩⟩,⟨⟨(R u72 Z173 72),Z3417,Z6913,(R u72 Z173 72)⟩,⟨Z969,Z4324,(R (R (R Z7526 u44 44) u88 88) u108 108),Z969⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5196 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2537 113),(R Z5753 u102 102),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3602,(R (R Z7077 u44 44) u108 108),(R u1 Z423 1)⟩,⟨Z1130,Z4548,(R (R Z7726 u44 44) u108 108),Z1130⟩,⟨Z1929,Z5306,Z1929,Z1929⟩,⟨Z2770,Z6096,Z2770,Z2770⟩⟩,⟨⟨(R Z615 u108 108),Z3813,Z7227,(R Z615 u108 108)⟩,⟨(R u90 Z1340 90),Z4935,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2142,(R Z5397 u86 86),Z2142,Z2142⟩,⟨(R u63 Z3023 63),(R Z6394 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 Z3252 127),(R (R Z6759 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R u79 (R u72 Z789 72) 79),Z4196,(R (R Z7429 u44 44) u108 108),(R u79 (R u72 Z789 72) 79)⟩,⟨Z1515,Z5091,Z1515,Z1515⟩,⟨Z2386,Z5630,Z2386,Z2386⟩⟩,⟨⟨(R u1 Z201 1),Z3463,(R (R (R Z6954 u44 44) u88 88) u108 108),(R u1 Z201 1)⟩,⟨Z1004,Z4355,(R (R (R Z7552 u44 44) u88 88) u108 108),Z1004⟩,⟨Z1772,Z5214,Z1772,Z1772⟩,⟨(R u113 Z2573 113),(R Z5795 u102 102),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R Z480 u26 26),Z3644,Z7124,(R Z480 u26 26)⟩,⟨Z1183,(R Z4614 u102 102),Z7755,Z1183⟩,⟨Z1946,(R Z5340 u86 86),Z1946,Z1946⟩,⟨(R u127 Z2846 127),Z6154,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z658 79),Z3866,Z7255,(R u79 Z658 79)⟩,⟨Z1383,Z4954,Z1383,Z1383⟩,⟨Z2181,(R Z5434 u102 102),Z2181,Z2181⟩,⟨Z3075,Z6464,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u63 Z3271 63),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u65 Z64 65)⟩,⟨Z876,(R Z4262 u86 86),Z7464,Z876⟩,⟨Z1553,Z5136,Z1553,Z1553⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5691,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨Z267,Z3521,Z6997,Z267⟩,⟨Z1045,Z4466,(R Z7636 u104 104),Z1045⟩,⟨Z1819,Z5251,Z1819,Z1819⟩,⟨(R u113 Z2635 113),Z5846,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z512,Z3690,(R (R Z7158 u44 44) u108 108),Z512⟩,⟨(R u90 Z1265 90),Z4680,(R Z7799 u104 104),(R u90 Z1265 90)⟩,⟨(R Z2028 u104 104),(R Z5359 u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2943 113),Z6232,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z696,Z3930,(R (R Z7302 u44 44) u108 108),Z696⟩,⟨Z1414,Z4991,Z1414,Z1414⟩,⟨Z2230,Z5458,Z2230,Z2230⟩,⟨(R u63 Z3127 63),Z6530,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3323,(R (R (R Z6864 u44 44) u104 104) u108 108),(R u65 Z117 65)⟩,⟨Z935,(R Z4288 u86 86),(R Z7503 u88 88),Z935⟩,⟨Z1630,(R Z5159 u102 102),Z1630,Z1630⟩,⟨(R u49 Z2514 49),Z5728,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3560,(R (R Z7029 u44 44) u108 108),(R u79 Z343 79)⟩,⟨Z1083,Z4510,(R (R Z7681 u44 44) u108 108),Z1083⟩,⟨Z1891,Z5273,Z1891,Z1891⟩,⟨(R u49 Z2712 49),Z6042,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z568,Z3738,Z7192,Z568⟩,⟨(R u90 Z1324 90),Z4908,(R Z7828 u104 104),(R u90 Z1324 90)⟩,⟨Z2107,(R Z5377 u86 86),Z2107,Z2107⟩,⟨(R Z2990 u26 26),Z6328,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z728 15),Z4100,Z7344,(R u15 Z728 15)⟩,⟨(R u90 Z1433 90),Z5032,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2338,(R Z5480 u102 102),Z2338,Z2338⟩,⟨Z3182,Z6628,Z3182,Z3182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3226,Z6698,(R u1 Z12 1)⟩,⟨(R u79 Z757 79),Z4164,(R Z7401 u88 88),(R u79 Z757 79)⟩,⟨Z1495,(R Z5077 u86 86),Z1495,Z1495⟩,⟨Z2362,Z5597,Z2362,Z2362⟩⟩,⟨⟨(R u72 Z179 72),Z3432,Z6935,(R u72 Z179 72)⟩,⟨Z973,Z4332,(R (R Z7532 u88 88) u104 104),Z973⟩,⟨Z1725,(R Z5200 u86 86),Z1725,Z1725⟩,⟨Z2541,(R Z5759 u102 102),Z2541,Z2541⟩⟩,⟨⟨(R u65 Z437 65),Z3616,(R (R (R Z7090 u44 44) u88 88) u108 108),(R u65 Z437 65)⟩,⟨Z1141,(R Z4556 u102 102),Z7740,Z1141⟩,⟨Z1933,(R Z5314 u86 86),Z1933,Z1933⟩,⟨(R Z2777 u56 56),Z6110,(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R u15 Z619 15),Z3830,Z7237,(R u15 Z619 15)⟩,⟨Z1355,(R Z4940 u86 86),Z1355,Z1355⟩,⟨Z2146,(R Z5403 u86 86),Z2146,Z2146⟩,⟨(R u63 Z3037 63),Z6416,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3256 127),Z6781,(R u65 Z34 65)⟩,⟨(R u79 (R u72 Z793 72) 79),Z4210,(R Z7437 u104 104),(R u79 (R u72 Z793 72) 79)⟩,⟨(R Z1525 u26 26),Z5097,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R Z2395 u102 102),Z5656,(R Z2395 u102 102),(R Z2395 u102 102)⟩⟩,⟨⟨(R u1 Z213 1),Z3489,Z6980,(R u1 Z213 1)⟩,⟨(R u116 Z1011 116),Z4366,(R Z7563 u88 88),(R u116 Z1011 116)⟩,⟨Z1782,Z5220,Z1782,Z1782⟩,⟨(R u49 Z2606 49),(R Z5802 u102 102),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u90 Z488 90),Z3656,Z7133,(R u90 Z488 90)⟩,⟨(R Z1204 u56 56),Z4624,(R (R Z7762 u44 44) u108 108),(R Z1204 u56 56)⟩,⟨Z1978,(R Z5344 u86 86),Z1978,Z1978⟩,⟨(R u120 (R u116 Z2886 116) 120),Z6176,(R u120 (R u116 Z2886 116) 120),(R u120 (R u116 Z2886 116) 120)⟩⟩,⟨⟨Z676,Z3875,Z7268,Z676⟩,⟨Z1392,Z4958,Z1392,Z1392⟩,⟨(R Z2185 u108 108),Z5442,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3095 u44 44) u52 52),(R (R Z6473 u44 44) u108 108),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u127 Z3293 127),(R (R Z6824 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z887,(R Z4269 u86 86),(R Z7472 u104 104),Z887⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5140,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2475 u44 44),Z5709,(R Z2475 u44 44),(R Z2475 u44 44)⟩⟩,⟨⟨(R u72 Z275 72),Z3530,Z7008,(R u72 Z275 72)⟩,⟨Z1064,Z4476,(R (R Z7647 u44 44) u108 108),Z1064⟩,⟨(R (R Z1842 u44 44) u52 52),Z5258,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u120 (R u116 Z2680 116) 120),Z5864,(R u120 (R u116 Z2680 116) 120),(R u120 (R u116 Z2680 116) 120)⟩⟩,⟨⟨Z536,Z3701,(R (R Z7165 u44 44) u108 108),Z536⟩,⟨Z1274,Z4704,Z7807,Z1274⟩,⟨Z2035,(R (R Z5364 u86 86) u102 102),Z2035,Z2035⟩,⟨(R u113 Z2953 113),Z6272,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z706,(R Z4060 u86 86),(R Z7310 u88 88),Z706⟩,⟨(R Z1420 u26 26),Z5008,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R Z2238 u108 108),Z5463,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3140 63),Z6566,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3327,(R (R Z6876 u44 44) u108 108),(R u65 Z128 65)⟩,⟨Z939,(R Z4296 u86 86),(R Z7508 u88 88),Z939⟩,⟨(R Z1653 u88 88),(R Z5164 u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2525 113),Z5734,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z3578,Z7041,(R (R u72 Z400 72) u88 88)⟩,⟨Z1087,(R Z4518 u102 102),Z7695,Z1087⟩,⟨Z1896,(R Z5279 u102 102),Z1896,Z1896⟩,⟨(R u49 Z2719 49),Z6052,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z587 u44 44),Z3758,(R (R Z7197 u44 44) u108 108),(R Z587 u44 44)⟩,⟨(R u90 Z1328 90),Z4917,(R (R Z7835 u44 44) u108 108),(R u90 Z1328 90)⟩,⟨Z2112,(R (R Z5382 u86 86) u102 102),Z2112,Z2112⟩,⟨(R u90 Z2998 90),Z6346,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z738 15),Z4118,Z7354,(R u15 Z738 15)⟩,⟨Z1439,Z5053,Z1439,Z1439⟩,⟨Z2345,Z5486,Z2345,Z2345⟩,⟨Z3196,(R (R (R Z6636 u44 44) u104 104) u108 108),Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3237 63),Z6729,(R u65 Z21 65)⟩,⟨(R u15 Z762 15),Z4184,(R (R (R Z7406 u44 44) u88 88) u108 108),(R u15 Z762 15)⟩,⟨Z1500,(R Z5081 u86 86),Z1500,Z1500⟩,⟨Z2366,Z5603,Z2366,Z2366⟩⟩,⟨⟨(R u72 Z184 72),Z3446,(R (R Z6941 u44 44) u108 108),(R u72 Z184 72)⟩,⟨Z981,Z4340,(R (R (R Z7541 u44 44) u88 88) u108 108),Z981⟩,⟨Z1736,(R Z5204 u86 86),Z1736,Z1736⟩,⟨(R u49 Z2549 49),Z5767,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3620,(R (R Z7102 u44 44) u108 108),(R u65 Z447 65)⟩,⟨Z1154,Z4572,Z7746,Z1154⟩,⟨Z1937,(R (R Z5318 u86 86) u102 102),Z1937,Z1937⟩,⟨(R u120 Z2790 120),Z6122,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u15 Z634 15),Z3849,(R Z7241 u104 104),(R u15 Z634 15)⟩,⟨Z1366,(R Z4944 u86 86),Z1366,Z1366⟩,⟨Z2156,(R Z5408 u86 86),Z2156,Z2156⟩,⟨(R u127 Z3051 127),(R (R Z6430 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3260 127),Z6791,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4228,(R (R Z7448 u44 44) u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u90 Z1532 90),Z5115,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2399 u102 102),(R Z5663 u102 102),(R Z2399 u102 102),(R Z2399 u102 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3496,(R Z6985 u104 104),(R u65 Z227 65)⟩,⟨Z1023,Z4432,(R (R Z7583 u44 44) u108 108),Z1023⟩,⟨Z1791,(R Z5238 u102 102),Z1791,Z1791⟩,⟨(R u49 Z2610 49),(R Z5809 u102 102),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z496,Z3666,(R (R Z7140 u44 44) u108 108),Z496⟩,⟨Z1247,Z4644,(R (R Z7771 u44 44) u108 108),Z1247⟩,⟨Z1990,(R Z5348 u86 86),Z1990,Z1990⟩,⟨(R u49 Z2914 49),Z6194,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z688,Z3880,(R (R Z7278 u44 44) u108 108),Z688⟩,⟨Z1400,Z4964,Z1400,Z1400⟩,⟨Z2189,Z5447,Z2189,Z2189⟩,⟨(R u116 Z3106 116),Z6486,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩⟩,⟨⟨⟨Z88,(R u127 Z3297 127),Z6840,Z88⟩,⟨(R u90 Z905 90),(R Z4274 u86 86),(R (R Z7482 u44 44) u108 108),(R u90 Z905 90)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5144,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2479 u44 44),Z5716,(R Z2479 u44 44),(R Z2479 u44 44)⟩⟩,⟨⟨(R u15 Z315 15),Z3539,Z7014,(R u15 Z315 15)⟩,⟨(R Z1074 u86 86),Z4484,(R Z7653 u104 104),(R Z1074 u86 86)⟩,⟨Z1848,Z5262,Z1848,Z1848⟩,⟨(R u120 (R u116 Z2690 116) 120),Z5970,(R u120 (R u116 Z2690 116) 120),(R u120 (R u116 Z2690 116) 120)⟩⟩,⟨⟨(R u79 Z545 79),Z3710,(R Z7174 u88 88),(R u79 Z545 79)⟩,⟨(R u90 Z1316 90),Z4716,Z7813,(R u90 Z1316 90)⟩,⟨Z2084,(R Z5368 u86 86),Z2084,Z2084⟩,⟨Z2961,Z6298,Z2961,Z2961⟩⟩,⟨⟨Z716,Z4076,(R (R (R Z7315 u44 44) u88 88) u108 108),Z716⟩,⟨(R u90 Z1424 90),Z5013,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2300,Z5469,Z2300,Z2300⟩,⟨(R u127 Z3154 127),(R Z6602 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨Z150,Z3357,(R Z6903 u88 88),Z150⟩,⟨Z950,(R Z4300 u86 86),(R Z7513 u88 88),Z950⟩,⟨(R Z1657 u88 88),Z5177,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2529 113),Z5741,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u88 88) u104 104),Z3587,Z7049,(R (R (R u72 Z404 72) u88 88) u104 104)⟩,⟨Z1091,Z4526,Z7706,Z1091⟩,⟨(R Z1919 u102 102),(R Z5284 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2732 113),Z6070,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z591 u44 44),Z3762,(R Z7205 u88 88),(R Z591 u44 44)⟩,⟨(R u90 Z1332 90),Z4922,(R (R Z7844 u44 44) u108 108),(R u90 Z1332 90)⟩,⟨Z2122,(R (R Z5386 u86 86) u102 102),Z2122,Z2122⟩,⟨(R u90 Z3004 90),(R Z6359 u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4126 u86 86),Z7361,(R u79 Z744 79)⟩,⟨Z1453,Z5061,Z1453,Z1453⟩,⟨Z2350,Z5492,Z2350,Z2350⟩,⟨Z3200,(R (R Z6656 u44 44) u108 108),Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3248 127),Z6747,(R u65 Z25 65)⟩,⟨(R u79 Z785 79),(R Z4190 u86 86),Z7423,(R u79 Z785 79)⟩,⟨Z1508,(R Z5086 u86 86),Z1508,Z1508⟩,⟨Z2378,Z5615,Z2378,Z2378⟩⟩,⟨⟨Z191,Z3456,(R Z6948 u88 88),Z191⟩,⟨(R Z994 u52 52),Z4348,(R (R (R (R Z7547 u44 44) u88 88) u104 104) u108 108),(R Z994 u52 52)⟩,⟨(R Z1763 u102 102),Z5210,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z5785,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨Z455,Z3637,(R (R Z7113 u44 44) u108 108),Z455⟩,⟨(R Z1176 u88 88),(R Z4596 u102 102),(R Z7750 u104 104),(R Z1176 u88 88)⟩,⟨Z1941,(R Z5322 u86 86),Z1941,Z1941⟩,⟨(R u127 (R u120 Z2834 120) 127),(R Z6142 u104 104),(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨(R u79 Z647 79),Z3860,(R Z7250 u104 104),(R u79 Z647 79)⟩,⟨Z1375,(R Z4948 u86 86),Z1375,Z1375⟩,⟨Z2169,(R Z5414 u86 86),Z2169,Z2169⟩,⟨(R u127 Z3062 127),Z6444,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u63 Z3265 63),(R Z6796 u88 88),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4250,(R Z7454 u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u90 Z1539 90),Z5126,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5676 u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3506,Z6990,(R u65 Z239 65)⟩,⟨Z1031,Z4448,(R (R Z7623 u44 44) u108 108),Z1031⟩,⟨Z1814,Z5247,Z1814,Z1814⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z5816 u102 102),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨Z500,Z3680,Z7151,Z500⟩,⟨(R Z1259 u26 26),Z4660,(R (R Z7787 u44 44) u108 108),(R Z1259 u26 26)⟩,⟨Z2003,(R Z5353 u86 86),Z2003,Z2003⟩,⟨(R u49 Z2927 49),(R (R Z6214 u44 44) u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z692,Z3885,(R (R Z7286 u44 44) u108 108),Z692⟩,⟨Z1404,Z4981,Z1404,Z1404⟩,⟨(R Z2211 u44 44),Z5454,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3120 u108 108),Z6512,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3317,Z6847,(R u1 Z102 1)⟩,⟨Z923,(R (R Z4280 u86 86) u102 102),(R (R Z7494 u88 88) u104 104),Z923⟩,⟨Z1624,Z5150,Z1624,Z1624⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z5721 u102 102),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z3553,(R Z7020 u104 104),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1079,Z4496,(R Z7671 u104 104),Z1079⟩,⟨Z1871,Z5267,Z1871,Z1871⟩,⟨(R u116 Z2697 116),Z6006,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u79 Z556 79),Z3722,(R (R Z7183 u44 44) u108 108),(R u79 Z556 79)⟩,⟨(R u90 Z1320 90),Z4732,(R Z7822 u104 104),(R u90 Z1320 90)⟩,⟨Z2090,(R (R Z5373 u86 86) u102 102),Z2090,Z2090⟩,⟨Z2979,Z6310,Z2979,Z2979⟩⟩,⟨⟨Z720,(R Z4088 u102 102),Z7332,Z720⟩,⟨Z1429,(R Z5024 u102 102),Z1429,Z1429⟩,⟨Z2318,(R Z5474 u102 102),Z2318,Z2318⟩,⟨(R u127 Z3165 127),(R (R Z6610 u44 44) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3376,Z6908,(R Z163 u8 8)⟩,⟨Z964,(R Z4312 u86 86),(R Z7520 u88 88),Z964⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5186,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2533 113),Z5746,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3594,Z7062,(R u1 Z411 1)⟩,⟨Z1095,Z4536,(R Z7716 u104 104),Z1095⟩,⟨Z1925,Z5291,Z1925,Z1925⟩,⟨(R u113 Z2744 113),(R (R Z6082 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z605,Z3773,(R (R (R Z7210 u44 44) u88 88) u108 108),Z605⟩,⟨(R u90 Z1336 90),Z4927,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2134,(R Z5391 u86 86),Z2134,Z2134⟩,⟨(R u90 Z3010 90),(R Z6378 u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z748 79),Z4140,(R Z7379 u104 104),(R u79 Z748 79)⟩,⟨Z1465,Z5066,Z1465,Z1465⟩,⟨Z2354,Z5499,Z2354,Z2354⟩,⟨Z3212,Z6670,Z3212,Z3212⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3223,(R (R Z6685 u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R u79 Z753 79),(R Z4154 u102 102),(R (R Z7391 u44 44) u108 108),(R u79 Z753 79)⟩,⟨Z1482,(R Z5073 u86 86),Z1482,Z1482⟩,⟨Z2359,Z5508,Z2359,Z2359⟩⟩,⟨⟨(R u72 Z174 72),Z3418,Z6915,(R u72 Z174 72)⟩,⟨Z970,Z4326,(R Z7527 u88 88),Z970⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5197 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2538 113),(R Z5754 u102 102),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3613,Z7078,(R u1 Z424 1)⟩,⟨Z1133,Z4550,Z7728,Z1133⟩,⟨Z1930,Z5308,Z1930,Z1930⟩,⟨Z2773,Z6098,Z2773,Z2773⟩⟩,⟨⟨(R Z616 u108 108),Z3816,(R Z7231 u104 104),(R Z616 u108 108)⟩,⟨Z1341,Z4936,Z1341,Z1341⟩,⟨Z2143,(R Z5399 u86 86),Z2143,Z2143⟩,⟨(R u63 Z3024 63),(R Z6398 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3253 127),(R Z6765 u88 88),(R u65 Z30 65)⟩,⟨(R u79 Z790 79),Z4204,Z7432,(R u79 Z790 79)⟩,⟨Z1516,(R Z5093 u102 102),Z1516,Z1516⟩,⟨Z2387,Z5652,Z2387,Z2387⟩⟩,⟨⟨(R u1 Z206 1),Z3465,(R Z6957 u88 88),(R u1 Z206 1)⟩,⟨(R u116 Z1005 116),Z4356,(R (R (R Z7557 u44 44) u88 88) u108 108),(R u116 Z1005 116)⟩,⟨Z1773,Z5215,Z1773,Z1773⟩,⟨(R u113 Z2574 113),(R Z5797 u102 102),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3645,Z7127,(R Z483 u26 26)⟩,⟨Z1184,(R Z4616 u102 102),Z7758,Z1184⟩,⟨Z1948,(R Z5341 u86 86),Z1948,Z1948⟩,⟨(R u127 Z2847 127),Z6162,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z659 79),Z3868,(R (R Z7260 u44 44) u108 108),(R u79 Z659 79)⟩,⟨Z1388,Z4955,Z1388,Z1388⟩,⟨Z2182,Z5436,Z2182,Z2182⟩,⟨Z3084,(R Z6466 u104 104),Z3084,Z3084⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u63 Z3274 63),(R Z6804 u88 88),(R u65 Z65 65)⟩,⟨Z877,(R Z4264 u86 86),Z7466,Z877⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5137,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5703,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R Z268 u8 8),Z3522,Z6999,(R Z268 u8 8)⟩,⟨Z1046,Z4468,Z7637,Z1046⟩,⟨Z1822,Z5253,Z1822,Z1822⟩,⟨(R u113 Z2636 113),Z5849,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3691,Z7159,(R u15 Z518 15)⟩,⟨(R u90 Z1267 90),Z4688,(R Z7801 u104 104),(R u90 Z1267 90)⟩,⟨Z2029,(R Z5361 u86 86),Z2029,Z2029⟩,⟨(R u113 Z2946 113),Z6236,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z697,Z4052,(R Z7307 u88 88),Z697⟩,⟨(R Z1415 u26 26),Z5002,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2231,Z5459,Z2231,Z2231⟩,⟨(R u63 Z3128 63),(R (R Z6550 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3324,(R Z6867 u104 104),(R u65 Z118 65)⟩,⟨Z936,(R Z4290 u86 86),(R Z7504 u88 88),Z936⟩,⟨Z1631,(R Z5160 u102 102),Z1631,Z1631⟩,⟨(R u49 Z2515 49),Z5730,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3561,(R (R Z7030 u44 44) u108 108),(R u79 Z346 79)⟩,⟨Z1084,Z4512,Z7684,Z1084⟩,⟨Z1892,Z5276,Z1892,Z1892⟩,⟨(R u49 Z2713 49),Z6044,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z577,Z3739,Z7193,Z577⟩,⟨(R u90 Z1325 90),Z4910,(R Z7829 u104 104),(R u90 Z1325 90)⟩,⟨Z2108,(R Z5378 u86 86),Z2108,Z2108⟩,⟨(R Z2991 u26 26),(R (R Z6330 u44 44) u108 108),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z731 15),Z4104,Z7345,(R u15 Z731 15)⟩,⟨(R u90 Z1434 90),Z5041,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2342,Z5481,Z2342,Z2342⟩,⟨Z3188,(R Z6630 u104 104),Z3188,Z3188⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3227,Z6710,(R u1 Z18 1)⟩,⟨Z758,Z4168,(R Z7402 u88 88),Z758⟩,⟨Z1496,(R Z5078 u86 86),Z1496,Z1496⟩,⟨Z2363,Z5598,Z2363,Z2363⟩⟩,⟨⟨(R u72 Z180 72),Z3433,Z6936,(R u72 Z180 72)⟩,⟨Z975,(R Z4334 u102 102),(R (R (R Z7534 u44 44) u88 88) u108 108),Z975⟩,⟨Z1733,(R Z5201 u86 86),Z1733,Z1733⟩,⟨(R u49 Z2546 49),(R Z5760 u102 102),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3617,(R Z7091 u88 88),(R u65 Z440 65)⟩,⟨Z1142,Z4560,(R Z7741 u104 104),Z1142⟩,⟨Z1934,(R Z5315 u86 86),Z1934,Z1934⟩,⟨Z2778,(R Z6114 u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u15 Z621 15),Z3842,Z7238,(R u15 Z621 15)⟩,⟨Z1356,(R Z4941 u86 86),Z1356,Z1356⟩,⟨Z2153,(R Z5404 u86 86),Z2153,Z2153⟩,⟨(R u127 Z3045 127),Z6418,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3257 127),Z6782,Z35⟩,⟨(R u79 Z794 79),Z4212,(R (R Z7439 u44 44) u108 108),(R u79 Z794 79)⟩,⟨(R u90 Z1527 90),Z5098,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R Z2396 u102 102),Z5659,(R Z2396 u102 102),(R Z2396 u102 102)⟩⟩,⟨⟨(R u65 Z221 65),Z3491,Z6982,(R u65 Z221 65)⟩,⟨(R u116 Z1012 116),Z4368,(R Z7566 u88 88),(R u116 Z1012 116)⟩,⟨Z1783,Z5221,Z1783,Z1783⟩,⟨(R u49 Z2607 49),(R Z5803 u102 102),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨Z489,Z3661,Z7135,Z489⟩,⟨(R (R Z1205 u8 8) u56 56),Z4628,Z7764,(R (R Z1205 u8 8) u56 56)⟩,⟨Z1983,(R Z5345 u86 86),Z1983,Z1983⟩,⟨(R u120 (R u116 Z2896 116) 120),(R Z6178 u88 88),(R u120 (R u116 Z2896 116) 120),(R u120 (R u116 Z2896 116) 120)⟩⟩,⟨⟨Z677,Z3876,Z7270,Z677⟩,⟨Z1393,Z4959,Z1393,Z1393⟩,⟨(R Z2186 u108 108),Z5443,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3096 u44 44) u52 52),(R (R Z6474 u44 44) u108 108),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u127 Z3294 127),Z6827,(R u65 Z69 65)⟩,⟨(R Z888 u26 26),(R Z4270 u86 86),(R (R Z7474 u44 44) u108 108),(R Z888 u26 26)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5141,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2476 u44 44),Z5710,(R Z2476 u44 44),(R Z2476 u44 44)⟩⟩,⟨⟨(R u72 Z284 72),Z3531,(R Z7009 u104 104),(R u72 Z284 72)⟩,⟨(R Z1070 u86 86),(R Z4478 u102 102),Z7648,(R Z1070 u86 86)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5259 u102 102),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u120 (R u116 Z2684 116) 120),(R Z5899 u88 88),(R u120 (R u116 Z2684 116) 120),(R u120 (R u116 Z2684 116) 120)⟩⟩,⟨⟨(R u79 Z539 79),Z3703,(R (R Z7166 u44 44) u108 108),(R u79 Z539 79)⟩,⟨Z1277,Z4706,(R (R Z7808 u44 44) u108 108),Z1277⟩,⟨Z2041,(R Z5365 u86 86),Z2041,Z2041⟩,⟨(R u113 Z2955 113),(R (R Z6274 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z712,Z4062,(R Z7311 u88 88),Z712⟩,⟨(R u90 Z1421 90),Z5010,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2240 u108 108),(R Z5464 u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3151 127),Z6580,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3328,(R (R Z6896 u44 44) u108 108),(R u65 Z129 65)⟩,⟨Z940,(R Z4297 u86 86),(R Z7510 u88 88),Z940⟩,⟨(R Z1654 u88 88),Z5173,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2526 113),Z5736,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),Z3579,Z7043,(R (R u72 Z401 72) u104 104)⟩,⟨Z1088,(R Z4520 u102 102),(R (R Z7700 u44 44) u108 108),Z1088⟩,⟨Z1897,(R Z5280 u102 102),Z1897,Z1897⟩,⟨Z2724,Z6054,Z2724,Z2724⟩⟩,⟨⟨(R Z588 u44 44),Z3759,Z7200,(R Z588 u44 44)⟩,⟨(R u90 Z1329 90),Z4919,(R (R Z7836 u44 44) u108 108),(R u90 Z1329 90)⟩,⟨Z2113,(R (R Z5383 u86 86) u102 102),Z2113,Z2113⟩,⟨(R u90 Z3001 90),(R Z6354 u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u15 Z741 15),Z4120,(R Z7355 u104 104),(R u15 Z741 15)⟩,⟨Z1445,(R Z5057 u86 86),Z1445,Z1445⟩,⟨Z2347,Z5487,Z2347,Z2347⟩,⟨Z3197,(R Z6648 u104 104),Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3238 63),(R Z6734 u88 88),(R u65 Z22 65)⟩,⟨(R u15 Z764 15),Z4186,(R Z7407 u88 88),(R u15 Z764 15)⟩,⟨Z1502,(R Z5082 u86 86),Z1502,Z1502⟩,⟨Z2367,Z5606,Z2367,Z2367⟩⟩,⟨⟨(R u72 Z185 72),Z3451,Z6942,(R u72 Z185 72)⟩,⟨Z982,Z4342,(R Z7542 u88 88),Z982⟩,⟨Z1737,(R Z5206 u86 86),Z1737,Z1737⟩,⟨(R u49 Z2550 49),Z5769,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3632,Z7103,(R u65 Z449 65)⟩,⟨Z1155,Z4576,Z7747,Z1155⟩,⟨Z1938,(R Z5319 u86 86),Z1938,Z1938⟩,⟨(R (R Z2804 u86 86) u102 102),Z6126,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z643,Z3854,(R (R Z7243 u44 44) u108 108),Z643⟩,⟨Z1367,(R Z4945 u86 86),Z1367,Z1367⟩,⟨(R Z2158 u44 44),(R Z5410 u86 86),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u127 Z3056 127),(R (R Z6432 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3261 127),(R Z6793 u88 88),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4232,Z7449,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u90 Z1533 90),Z5116,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2400 u102 102),Z5670,(R Z2400 u102 102),(R Z2400 u102 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3498,Z6986,(R u65 Z232 65)⟩,⟨Z1025,(R Z4436 u102 102),(R Z7590 u104 104),Z1025⟩,⟨Z1796,Z5243,Z1796,Z1796⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z5810 u102 102),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R u90 Z497 90),Z3668,Z7146,(R u90 Z497 90)⟩,⟨Z1248,Z4648,(R (R (R Z7777 u44 44) u104 104) u108 108),Z1248⟩,⟨Z1998,(R Z5350 u86 86),Z1998,Z1998⟩,⟨(R u49 Z2917 49),Z6200,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z689,Z3881,Z7279,Z689⟩,⟨Z1401,Z4965,Z1401,Z1401⟩,⟨Z2203,Z5450,Z2203,Z2203⟩,⟨(R u116 Z3108 116),Z6490,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u127 (R u120 Z3298 120) 127),(R Z6841 u104 104),(R u1 Z91 1)⟩,⟨(R Z913 u86 86),(R Z4276 u86 86),Z7484,(R Z913 u86 86)⟩,⟨Z1606,Z5146,Z1606,Z1606⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z5717 u102 102),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩⟩,⟨⟨(R u15 Z318 15),Z3540,Z7015,(R u15 Z318 15)⟩,⟨Z1075,Z4486,(R (R Z7655 u44 44) u108 108),Z1075⟩,⟨(R u116 Z1854 116),Z5263,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u120 (R u116 Z2691 116) 120),(R Z5974 u88 88),(R u120 (R u116 Z2691 116) 120),(R u120 (R u116 Z2691 116) 120)⟩⟩,⟨⟨(R u79 Z550 79),Z3716,Z7177,(R u79 Z550 79)⟩,⟨(R u90 Z1317 90),Z4718,Z7814,(R u90 Z1317 90)⟩,⟨Z2086,(R Z5369 u86 86),Z2086,Z2086⟩,⟨Z2965,Z6300,Z2965,Z2965⟩⟩,⟨⟨Z717,Z4080,(R Z7318 u88 88),Z717⟩,⟨Z1425,Z5014,Z1425,Z1425⟩,⟨Z2304,Z5471,Z2304,Z2304⟩,⟨(R u127 Z3162 127),(R Z6604 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨Z156,Z3359,Z6905,Z156⟩,⟨Z951,(R Z4306 u86 86),(R Z7514 u88 88),Z951⟩,⟨Z1659,Z5178,Z1659,Z1659⟩,⟨(R u113 Z2530 113),Z5742,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u88 88) u104 104),Z3589,(R Z7054 u88 88),(R (R (R u72 Z405 72) u88 88) u104 104)⟩,⟨Z1092,Z4528,(R (R Z7707 u44 44) u108 108),Z1092⟩,⟨(R Z1920 u102 102),Z5285,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2733 113),Z6072,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z593,Z3763,(R Z7206 u88 88),Z593⟩,⟨(R u90 Z1333 90),Z4924,(R (R Z7845 u44 44) u108 108),(R u90 Z1333 90)⟩,⟨Z2128,(R (R Z5388 u86 86) u102 102),Z2128,Z2128⟩,⟨(R u90 Z3007 90),(R Z6362 u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4128 u86 86),(R Z7370 u104 104),(R u79 Z745 79)⟩,⟨Z1454,Z5062,Z1454,Z1454⟩,⟨Z2351,Z5493,Z2351,Z2351⟩,⟨Z3201,Z6658,Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z3249 127),Z6749,(R u65 Z26 65)⟩,⟨(R u79 (R u72 Z786 72) 79),(R Z4191 u86 86),Z7424,(R u79 (R u72 Z786 72) 79)⟩,⟨Z1509,(R Z5087 u86 86),Z1509,Z1509⟩,⟨Z2380,(R Z5620 u102 102),Z2380,Z2380⟩⟩,⟨⟨Z194,Z3458,(R Z6949 u88 88),Z194⟩,⟨(R Z995 u52 52),Z4350,(R (R Z7548 u88 88) u104 104),(R Z995 u52 52)⟩,⟨Z1765,Z5211,Z1765,Z1765⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z5791 u102 102),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨Z459,Z3639,Z7114,Z459⟩,⟨(R Z1177 u88 88),(R Z4600 u102 102),(R Z7752 u104 104),(R Z1177 u88 88)⟩,⟨Z1942,(R Z5323 u86 86),Z1942,Z1942⟩,⟨(R u127 (R u120 Z2837 120) 127),Z6146,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R u79 Z648 79),Z3861,Z7251,(R u79 Z648 79)⟩,⟨Z1376,(R Z4950 u86 86),Z1376,Z1376⟩,⟨Z2172,(R Z5417 u86 86),Z2172,Z2172⟩,⟨(R u127 Z3063 127),Z6450,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u63 Z3267 63),(R Z6797 u88 88),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4252,Z7459,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1542,Z5127,Z1542,Z1542⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5678 u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨Z244,Z3510,Z6993,Z244⟩,⟨Z1032,Z4452,(R (R Z7625 u44 44) u108 108),Z1032⟩,⟨Z1815,Z5248,Z1815,Z1815⟩,⟨(R u113 Z2632 113),Z5833,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u90 Z501 90),Z3682,(R Z7152 u104 104),(R u90 Z501 90)⟩,⟨(R Z1260 u26 26),Z4668,(R (R Z7789 u44 44) u108 108),(R Z1260 u26 26)⟩,⟨(R Z2024 u104 104),(R (R Z5354 u86 86) u102 102),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2930 49),(R (R Z6216 u44 44) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z693,Z3886,Z7288,Z693⟩,⟨Z1411,(R Z4982 u102 102),Z1411,Z1411⟩,⟨(R Z2212 u44 44),(R Z5455 u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3124,(R (R Z6514 u44 44) u108 108),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3318,(R (R Z6851 u44 44) u108 108),(R u1 Z104 1)⟩,⟨Z925,(R Z4282 u86 86),(R Z7499 u88 88),Z925⟩,⟨Z1627,Z5156,Z1627,Z1627⟩,⟨(R u49 Z2509 49),(R Z5723 u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z3555,(R Z7021 u104 104),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1080,Z4498,(R (R Z7673 u44 44) u108 108),Z1080⟩,⟨Z1873,(R Z5268 u102 102),Z1873,Z1873⟩,⟨Z2700,(R (R Z6010 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z557 79),Z3733,(R Z7188 u88 88),(R u79 Z557 79)⟩,⟨(R u90 Z1321 90),Z4904,(R (R (R Z7823 u44 44) u104 104) u108 108),(R u90 Z1321 90)⟩,⟨Z2093,(R Z5374 u86 86),Z2093,Z2093⟩,⟨Z2982,Z6318,Z2982,Z2982⟩⟩,⟨⟨Z721,Z4092,(R Z7336 u104 104),Z721⟩,⟨Z1430,(R Z5025 u102 102),Z1430,Z1430⟩,⟨Z2319,(R Z5476 u102 102),Z2319,Z2319⟩,⟨(R u127 Z3166 127),(R (R Z6612 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3378,Z6909,(R Z164 u8 8)⟩,⟨Z965,Z4318,(R Z7521 u88 88),Z965⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5189,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2534 113),Z5748,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3595,(R (R Z7063 u44 44) u108 108),(R u1 Z414 1)⟩,⟨Z1096,Z4538,(R (R Z7718 u44 44) u108 108),Z1096⟩,⟨Z1926,Z5293,Z1926,Z1926⟩,⟨(R u113 Z2745 113),(R (R Z6084 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z612,Z3774,(R Z7213 u88 88),Z612⟩,⟨(R u90 Z1337 90),(R Z4928 u102 102),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2135,(R Z5393 u86 86),Z2135,Z2135⟩,⟨Z3012,(R (R (R Z6382 u44 44) u88 88) u108 108),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z749 79),Z4142,(R Z7381 u104 104),(R u79 Z749 79)⟩,⟨Z1470,Z5067,Z1470,Z1470⟩,⟨Z2355,Z5501,Z2355,Z2355⟩,⟨Z3217,(R (R Z6674 u44 44) u108 108),Z3217,Z3217⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3224,(R (R Z6686 u44 44) u108 108),(R u1 Z8 1)⟩,⟨(R u79 Z754 79),(R Z4156 u102 102),(R Z7399 u88 88),(R u79 Z754 79)⟩,⟨Z1490,(R Z5075 u86 86),Z1490,Z1490⟩,⟨Z2360,Z5587,Z2360,Z2360⟩⟩,⟨⟨Z175,Z3420,(R Z6925 u104 104),Z175⟩,⟨Z971,Z4328,(R Z7529 u88 88),Z971⟩,⟨Z1712,(R Z5198 u86 86),Z1712,Z1712⟩,⟨(R u113 Z2539 113),(R Z5756 u102 102),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3614,(R Z7085 u88 88),(R u1 Z426 1)⟩,⟨Z1135,Z4552,(R (R Z7736 u44 44) u108 108),Z1135⟩,⟨Z1931,Z5309,Z1931,Z1931⟩,⟨(R Z2775 u56 56),Z6100,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R Z617 u108 108),Z3817,(R (R Z7233 u44 44) u108 108),(R Z617 u108 108)⟩,⟨Z1343,(R Z4937 u86 86),Z1343,Z1343⟩,⟨Z2144,(R Z5401 u86 86),Z2144,Z2144⟩,⟨(R u63 Z3025 63),Z6402,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3254 127),(R (R Z6774 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u79 Z791 79),Z4206,Z7434,(R u79 Z791 79)⟩,⟨Z1520,Z5094,Z1520,Z1520⟩,⟨Z2390,Z5653,Z2390,Z2390⟩⟩,⟨⟨(R u1 Z207 1),Z3467,Z6971,(R u1 Z207 1)⟩,⟨(R u116 Z1006 116),Z4362,(R (R (R Z7559 u44 44) u88 88) u108 108),(R u116 Z1006 116)⟩,⟨Z1774,Z5216,Z1774,Z1774⟩,⟨(R u113 Z2575 113),(R Z5798 u102 102),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3649,Z7131,(R Z484 u26 26)⟩,⟨Z1187,(R Z4618 u102 102),(R (R Z7759 u44 44) u108 108),Z1187⟩,⟨Z1950,(R Z5342 u86 86),Z1950,Z1950⟩,⟨(R u127 Z2850 127),Z6164,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z660 79),Z3873,(R Z7265 u104 104),(R u79 Z660 79)⟩,⟨Z1389,Z4956,Z1389,Z1389⟩,⟨(R Z2183 u108 108),Z5439,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3092 u44 44) u52 52),Z6470,(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 Z3291 127),(R Z6805 u88 88),(R u65 Z66 65)⟩,⟨(R Z885 u26 26),(R Z4266 u86 86),(R (R (R Z7469 u44 44) u104 104) u108 108),(R Z885 u26 26)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5138,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5704,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R Z270 u8 8),Z3527,Z7000,(R Z270 u8 8)⟩,⟨Z1048,Z4470,(R (R Z7638 u44 44) u108 108),Z1048⟩,⟨Z1825,Z5254,Z1825,Z1825⟩,⟨(R u120 (R u116 Z2678 116) 120),Z5852,(R u120 (R u116 Z2678 116) 120),(R u120 (R u116 Z2678 116) 120)⟩⟩,⟨⟨(R u15 Z519 15),Z3696,Z7162,(R u15 Z519 15)⟩,⟨(R u90 Z1268 90),Z4692,(R (R Z7803 u44 44) u108 108),(R u90 Z1268 90)⟩,⟨Z2031,(R Z5362 u86 86),Z2031,Z2031⟩,⟨(R u113 Z2947 113),Z6260,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z702,Z4056,(R Z7308 u88 88),Z702⟩,⟨(R Z1416 u26 26),(R Z5003 u102 102),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R Z2236 u108 108),Z5460,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3136 63),(R (R Z6552 u44 44) u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3325,Z6870,(R u65 Z126 65)⟩,⟨Z937,(R Z4292 u86 86),(R (R Z7505 u88 88) u104 104),Z937⟩,⟨Z1644,(R Z5161 u102 102),Z1644,Z1644⟩,⟨(R u49 Z2518 49),Z5731,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u72 Z380 72),Z3572,Z7032,(R u72 Z380 72)⟩,⟨Z1085,Z4514,Z7689,Z1085⟩,⟨Z1893,(R Z5277 u102 102),Z1893,Z1893⟩,⟨(R u49 Z2717 49),(R Z6046 u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z579,Z3741,Z7194,Z579⟩,⟨(R u90 Z1326 90),(R Z4912 u102 102),(R Z7832 u104 104),(R u90 Z1326 90)⟩,⟨Z2109,(R Z5380 u86 86),Z2109,Z2109⟩,⟨Z2994,Z6342,Z2994,Z2994⟩⟩,⟨⟨(R u15 Z732 15),Z4108,(R Z7346 u104 104),(R u15 Z732 15)⟩,⟨(R u90 Z1435 90),Z5047,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2343,Z5483,Z2343,Z2343⟩,⟨Z3194,(R (R (R Z6633 u44 44) u104 104) u108 108),Z3194,Z3194⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3233 63),Z6712,(R u65 Z19 65)⟩,⟨(R u15 Z759 15),Z4172,(R Z7403 u88 88),(R u15 Z759 15)⟩,⟨Z1497,(R (R Z5079 u86 86) u102 102),Z1497,Z1497⟩,⟨Z2364,(R Z5599 u102 102),Z2364,Z2364⟩⟩,⟨⟨Z181,Z3434,Z6937,Z181⟩,⟨Z976,(R Z4336 u102 102),(R Z7537 u88 88),Z976⟩,⟨Z1734,(R Z5202 u86 86),Z1734,Z1734⟩,⟨(R u49 Z2547 49),Z5761,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3618,(R Z7093 u88 88),(R u65 Z441 65)⟩,⟨Z1145,Z4564,(R (R Z7743 u44 44) u108 108),Z1145⟩,⟨Z1935,(R Z5316 u86 86),Z1935,Z1935⟩,⟨(R Z2779 u56 56),(R Z6116 u88 88),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R u15 Z622 15),Z3847,Z7239,(R u15 Z622 15)⟩,⟨Z1363,(R Z4942 u86 86),Z1363,Z1363⟩,⟨Z2154,(R Z5406 u86 86),Z2154,Z2154⟩,⟨(R u127 Z3049 127),Z6420,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3258 127),Z6783,(R u1 Z38 1)⟩,⟨Z811,Z4216,Z7442,Z811⟩,⟨Z1529,Z5100,Z1529,Z1529⟩,⟨Z2397,Z5661,Z2397,Z2397⟩⟩,⟨⟨(R u65 Z225 65),Z3493,Z6983,(R u65 Z225 65)⟩,⟨(R u116 Z1016 116),Z4424,Z7567,(R u116 Z1016 116)⟩,⟨Z1788,Z5236,Z1788,Z1788⟩,⟨(R u49 Z2608 49),(R Z5806 u102 102),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u90 Z491 90),Z3663,Z7136,(R u90 Z491 90)⟩,⟨(R (R Z1206 u8 8) u56 56),Z4632,Z7765,(R (R Z1206 u8 8) u56 56)⟩,⟨Z1987,(R Z5346 u86 86),Z1987,Z1987⟩,⟨(R u120 (R (R Z2909 u88 88) u104 104) 120),Z6184,(R u120 (R (R Z2909 u88 88) u104 104) 120),(R u120 (R (R Z2909 u88 88) u104 104) 120)⟩⟩,⟨⟨Z682,Z3878,(R (R (R Z7273 u44 44) u104 104) u108 108),Z682⟩,⟨Z1394,Z4960,Z1394,Z1394⟩,⟨Z2187,(R Z5445 u102 102),Z2187,Z2187⟩,⟨(R (R Z3097 u44 44) u52 52),(R (R Z6476 u44 44) u108 108),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u127 (R u120 Z3295 120) 127),(R (R Z6834 u44 44) u108 108),(R u65 Z70 65)⟩,⟨(R Z889 u26 26),(R Z4271 u86 86),(R (R Z7479 u44 44) u108 108),(R Z889 u26 26)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5142,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2477 u44 44),Z5713,(R Z2477 u44 44),(R Z2477 u44 44)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3536,(R (R Z7011 u44 44) u108 108),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1071 u86 86),(R Z4480 u102 102),Z7650,(R Z1071 u86 86)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5260,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u120 (R u116 Z2685 116) 120),(R (R Z5935 u44 44) u108 108),(R u120 (R u116 Z2685 116) 120),(R u120 (R u116 Z2685 116) 120)⟩⟩,⟨⟨(R u79 Z543 79),Z3704,Z7169,(R u79 Z543 79)⟩,⟨Z1287,Z4708,(R (R Z7810 u44 44) u108 108),Z1287⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5366 u86 86),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u113 Z2956 113),(R (R Z6276 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z714,Z4064,(R Z7312 u88 88),Z714⟩,⟨(R u90 Z1422 90),Z5011,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2241,Z5465,Z2241,Z2241⟩,⟨(R u127 Z3152 127),(R (R Z6582 u44 44) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3351,Z6899,(R u65 Z130 65)⟩,⟨Z941,(R Z4298 u86 86),(R Z7511 u88 88),Z941⟩,⟨Z1655,Z5174,Z1655,Z1655⟩,⟨(R u113 Z2527 113),Z5737,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z3581,Z7047,(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1089,Z4522,Z7703,Z1089⟩,⟨Z1917,(R Z5281 u102 102),Z1917,Z1917⟩,⟨(R u113 Z2727 113),Z6058,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z589 u44 44),Z3760,(R Z7203 u88 88),(R Z589 u44 44)⟩,⟨(R u90 Z1330 90),Z4920,Z7838,(R u90 Z1330 90)⟩,⟨Z2115,(R (R Z5384 u86 86) u102 102),Z2115,Z2115⟩,⟨Z3002,(R Z6356 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z742 79),Z4122,Z7356,(R u79 Z742 79)⟩,⟨Z1447,Z5058,Z1447,Z1447⟩,⟨Z2348,Z5489,Z2348,Z2348⟩,⟨Z3198,(R Z6650 u104 104),Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3241 63),Z6738,(R u65 Z23 65)⟩,⟨(R u15 Z765 15),Z4188,(R Z7409 u88 88),(R u15 Z765 15)⟩,⟨Z1503,(R Z5083 u86 86),Z1503,Z1503⟩,⟨Z2368,Z5607,Z2368,Z2368⟩⟩,⟨⟨(R u72 Z186 72),Z3452,Z6944,(R u72 Z186 72)⟩,⟨Z984,Z4344,(R Z7544 u88 88),Z984⟩,⟨(R Z1761 u102 102),(R Z5207 u86 86),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2551 49),Z5770,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3633,Z7107,(R u65 Z450 65)⟩,⟨Z1167,Z4582,(R Z7748 u104 104),Z1167⟩,⟨Z1939,(R Z5320 u86 86),Z1939,Z1939⟩,⟨Z2806,Z6136,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z645 79),Z3858,Z7246,(R u79 Z645 79)⟩,⟨Z1369,(R Z4946 u86 86),Z1369,Z1369⟩,⟨Z2167,(R Z5411 u86 86),Z2167,Z2167⟩,⟨(R u127 Z3057 127),Z6434,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3263 127),(R Z6794 u88 88),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4240,Z7451,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1536,(R Z5118 u102 102),Z1536,Z1536⟩,⟨Z2401,Z5671,Z2401,Z2401⟩⟩,⟨⟨(R u65 Z233 65),Z3500,(R (R Z6987 u44 44) u108 108),(R u65 Z233 65)⟩,⟨Z1026,Z4440,(R (R Z7592 u44 44) u108 108),Z1026⟩,⟨Z1812,Z5245,Z1812,Z1812⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z5812 u102 102),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨Z498,Z3670,(R (R Z7147 u44 44) u108 108),Z498⟩,⟨(R Z1256 u26 26),Z4652,(R (R Z7782 u44 44) u108 108),(R Z1256 u26 26)⟩,⟨Z2001,(R Z5351 u86 86),Z2001,Z2001⟩,⟨(R u49 Z2920 49),Z6204,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z690,Z3882,(R (R Z7283 u44 44) u108 108),Z690⟩,⟨Z1402,Z4979,Z1402,Z1402⟩,⟨Z2204,Z5452,Z2204,Z2204⟩,⟨(R u116 Z3112 116),Z6494,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u127 (R u120 Z3299 120) 127),Z6842,(R u1 Z92 1)⟩,⟨Z917,(R (R Z4278 u86 86) u102 102),Z7485,Z917⟩,⟨Z1617,Z5147,Z1617,Z1617⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z5718 u102 102),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩⟩,⟨⟨(R u15 Z320 15),Z3543,(R Z7016 u104 104),(R u15 Z320 15)⟩,⟨Z1077,Z4488,(R (R Z7662 u44 44) u108 108),Z1077⟩,⟨(R u116 Z1860 116),Z5264,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u120 (R u116 Z2692 116) 120),Z5982,(R u120 (R u116 Z2692 116) 120),(R u120 (R u116 Z2692 116) 120)⟩⟩,⟨⟨(R u79 Z551 79),Z3718,Z7178,(R u79 Z551 79)⟩,⟨(R u90 Z1318 90),Z4720,(R (R (R Z7818 u44 44) u104 104) u108 108),(R u90 Z1318 90)⟩,⟨Z2087,(R Z5371 u86 86),Z2087,Z2087⟩,⟨Z2976,Z6302,Z2976,Z2976⟩⟩,⟨⟨Z718,Z4084,(R Z7319 u88 88),Z718⟩,⟨Z1427,Z5017,Z1427,Z1427⟩,⟨Z2312,Z5472,Z2312,Z2312⟩,⟨(R u127 Z3163 127),Z6606,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨Z161,Z3372,Z6906,Z161⟩,⟨Z952,(R Z4308 u86 86),(R (R Z7515 u88 88) u104 104),Z952⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5179,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2531 113),Z5743,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z406,Z3591,Z7056,Z406⟩,⟨Z1093,Z4532,Z7710,Z1093⟩,⟨(R Z1922 u102 102),Z5288,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2738 113),Z6078,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z599,Z3764,(R Z7207 u88 88),Z599⟩,⟨(R u90 Z1334 90),Z4925,(R (R Z7848 u44 44) u108 108),(R u90 Z1334 90)⟩,⟨Z2130,(R (R Z5389 u86 86) u102 102),Z2130,Z2130⟩,⟨Z3008,(R Z6368 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z746 79),Z4130,Z7375,(R u79 Z746 79)⟩,⟨Z1456,Z5063,Z1456,Z1456⟩,⟨Z2352,Z5494,Z2352,Z2352⟩,⟨Z3203,Z6666,Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 Z3250 127),(R Z6750 u88 88),(R u65 Z27 65)⟩,⟨(R u79 Z787 79),(R Z4192 u86 86),Z7426,(R u79 Z787 79)⟩,⟨Z1510,Z5089,Z1510,Z1510⟩,⟨Z2381,(R Z5621 u102 102),Z2381,Z2381⟩⟩,⟨⟨(R u1 Z195 1),Z3460,(R Z6951 u88 88),(R u1 Z195 1)⟩,⟨Z999,Z4352,(R (R Z7550 u88 88) u104 104),Z999⟩,⟨Z1770,Z5212,Z1770,Z1770⟩,⟨(R u116 (R u113 Z2571 113) 116),(R Z5792 u102 102),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨Z470,Z3641,Z7117,Z470⟩,⟨(R Z1179 u88 88),(R Z4604 u102 102),(R Z7753 u104 104),(R Z1179 u88 88)⟩,⟨Z1943,(R Z5325 u86 86),Z1943,Z1943⟩,⟨(R u127 (R u120 Z2840 120) 127),(R (R Z6150 u44 44) u108 108),(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨(R u79 Z656 79),Z3863,(R (R Z7252 u44 44) u108 108),(R u79 Z656 79)⟩,⟨Z1377,(R Z4951 u86 86),Z1377,Z1377⟩,⟨Z2179,Z5431,Z2179,Z2179⟩,⟨Z3068,Z6454,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u63 Z3268 63),(R Z6798 u88 88),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4254 u86 86),(R Z7461 u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u90 Z1545 90),Z5128,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5679 u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨Z247,Z3517,(R Z6994 u104 104),Z247⟩,⟨Z1037,Z4456,Z7633,Z1037⟩,⟨Z1817,(R Z5249 u102 102),Z1817,Z1817⟩,⟨(R u113 Z2633 113),Z5834,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u90 Z504 90),Z3683,(R (R (R Z7153 u44 44) u104 104) u108 108),(R u90 Z504 90)⟩,⟨(R u90 Z1262 90),Z4672,(R (R Z7790 u44 44) u108 108),(R u90 Z1262 90)⟩,⟨(R Z2025 u104 104),(R Z5356 u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2932 49),Z6228,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z694,Z3898,(R Z7293 u88 88),Z694⟩,⟨Z1412,Z4989,Z1412,Z1412⟩,⟨(R Z2214 u44 44),Z5456,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3125 63),(R (R Z6516 u44 44) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3320,(R Z6856 u104 104),(R u65 Z115 65)⟩,⟨Z926,(R Z4284 u86 86),(R Z7501 u88 88),Z926⟩,⟨Z1628,(R Z5157 u102 102),Z1628,Z1628⟩,⟨(R u49 Z2510 49),(R Z5724 u102 102),(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z3557,(R (R Z7022 u44 44) u108 108),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1081,Z4500,(R (R Z7678 u44 44) u108 108),Z1081⟩,⟨Z1874,Z5269,Z1874,Z1874⟩,⟨(R u49 Z2706 49),Z6026,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z562,Z3735,Z7190,Z562⟩,⟨(R u90 Z1322 90),(R Z4905 u86 86),(R (R (R Z7825 u44 44) u104 104) u108 108),(R u90 Z1322 90)⟩,⟨Z2096,(R Z5375 u86 86),Z2096,Z2096⟩,⟨(R Z2987 u26 26),(R Z6322 u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z726 15),Z4096,(R (R Z7338 u44 44) u108 108),(R u15 Z726 15)⟩,⟨(R u90 Z1431 90),(R Z5027 u102 102),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2321,(R Z5477 u102 102),Z2321,Z2321⟩,⟨Z3175,Z6622,Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z165,Z3380,(R Z6910 u104 104),Z165⟩,⟨Z966,Z4320,(R Z7523 u88 88),Z966⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5193 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2535 113),Z5749,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3596,Z7067,(R u1 Z415 1)⟩,⟨Z1100,Z4540,(R (R Z7723 u44 44) u108 108),Z1100⟩,⟨Z1927,Z5294,Z1927,Z1927⟩,⟨Z2750,Z6086,Z2750,Z2750⟩⟩,⟨⟨(R Z613 u108 108),Z3803,(R Z7214 u88 88),(R Z613 u108 108)⟩,⟨(R u90 Z1338 90),Z4929,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2136,(R Z5395 u86 86),Z2136,Z2136⟩,⟨Z3018,(R (R (R Z6384 u44 44) u88 88) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z750 79),Z4144,(R (R Z7383 u44 44) u108 108),(R u79 Z750 79)⟩,⟨Z1471,Z5069,Z1471,Z1471⟩,⟨Z2356,Z5502,Z2356,Z2356⟩,⟨Z3220,(R (R Z6676 u44 44) u108 108),Z3220,Z3220⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40501 ok40501)
