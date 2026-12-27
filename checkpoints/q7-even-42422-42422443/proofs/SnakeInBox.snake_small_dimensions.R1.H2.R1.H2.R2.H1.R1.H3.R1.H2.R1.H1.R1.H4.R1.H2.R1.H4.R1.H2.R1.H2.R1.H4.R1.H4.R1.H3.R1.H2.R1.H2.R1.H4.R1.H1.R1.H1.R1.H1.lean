import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s39034 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440993) (lf 90117) (lf 90117)) (node (lf 10805813401) (lf 7084252365015470014480) (lf 10805813401) (lf 10805813401)) (node (lf 14832672909) (lf 8265006128515753967656) (lf 14832672909) (lf 14832672909)) (node (lf 132507057823917) (lf 8117306064141126238228) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9731907717) (lf 927848735286345744) (lf 9731907717) (lf 9731907717)) (node (lf 128104447402149) (lf 9150539902853831098384) (lf 128104447402149) (lf 128104447402149)) (node (lf 134704470319253) (lf 8855401020266358947884) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104933028053) (lf 9003056033251550101540) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 88520417976457) (lf 981891932425502760) (lf 88520417976457) (lf 88520417976457)) (node (lf 11289920815357227327522) (lf 9150422813661565763608) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 15101304989) (lf 9298276005921082507318) (lf 15101304989) (lf 15101304989)) (node (lf 139104664527069) (lf 129756465823826) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 84122774184073) (lf 954868685058244672) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581121) (lf 8855256896282189807644) (lf 1581121) (lf 1581121)) (node (lf 15638257831) (lf 9150666041026793046100) (lf 15638257831) (lf 15638257831)) (lf 3440927))) (node (node (node (lf 1597579) (lf 3260781) (lf 1597579) (lf 1597579)) (node (lf 1368227) (lf 8855193839290336739344) (lf 1368227) (lf 1368227)) (node (lf 113813011087502) (lf 8265123222106065813544) (lf 113813011087502) (lf 113813011087502)) (node (lf 16175194287) (lf 8117450179329202356244) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476787339) (lf 878301993096364056) (lf 11476787339) (lf 11476787339)) (node (lf 129204361732267) (lf 6862891440528599253016) (lf 129204361732267) (lf 129204361732267)) (node (lf 135804116164807) (lf 7084387489496965791790) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130803) (lf 8707773021182350671910) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161207443) (lf 954870334929666092) (lf 14161207443) (lf 14161207443)) (node (lf 16443138213) (lf 8265096191712208519192) (lf 16443138213) (lf 16443138213)) (node (lf 876647) (lf 9298167921729048674362) (lf 876647) (lf 876647)) (node (lf 2056431) (lf 134152364916786) (lf 2056431) (lf 2056431))) (node (node (lf 12550627475) (lf 1008919577168183374) (lf 12550627475) (lf 12550627475)) (node (lf 1459221260487139394) (lf 9298023790048298139676) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 136905372803303) (lf 93467615510536) (lf 136905372803303) (lf 136905372803303)) (lf 3359023))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 30239724216359) (lf 6862972500923845558288) (lf 30239724216359) (lf 30239724216359)) (node (lf 133605092925651) (lf 9297942734051098345516) (lf 133605092925651) (lf 133605092925651)) (node (lf 132507124990184) (lf 9002758795676143108132) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 11610988683) (lf 1135014318682636312) (lf 11610988683) (lf 11610988683)) (node (lf 3020251149) (lf 8855193843688383250456) (lf 3020251149) (lf 3020251149)) (node (lf 138003542139091) (lf 8855392014166615818286) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410315284712) (lf 8117450191423830261802) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10537312403) (lf 1008913530592428078) (lf 10537312403) (lf 10537312403)) (node (lf 135252212596886) (lf 6715371533333206204444) (lf 135252212596886) (lf 135252212596886)) (node (lf 1990819) (lf 9298113881832055013440) (lf 1990819) (lf 1990819)) (node (lf 17249050817) (lf 115462009143366) (lf 17249050817) (lf 17249050817))) (node (node (lf 121506840682645) (lf 1008926176385433690) (lf 121506840682645) (lf 121506840682645)) (node (lf 14430036103) (lf 9298275991627431346204) (lf 14430036103) (lf 14430036103)) (node (lf 1925227) (lf 6051198665889813790732) (lf 1925227) (lf 1925227)) (lf 3293509))) (node (node (node (lf 11208302727) (lf 123158389325859) (lf 11208302727) (lf 11208302727)) (node (lf 8486322024707362447522) (lf 8264979093723850162192) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 51132995624981) (lf 7822284272944942678060) (lf 51132995624981) (lf 51132995624981)) (node (lf 16309182643) (lf 129753378816036) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956875) (lf 1008895937198424092) (lf 9731956875) (lf 9731956875)) (node (lf 129753983254668) (lf 8264925054926368129048) (lf 129753983254668) (lf 129753983254668)) (node (lf 68725718605853) (lf 8043645207327418089526) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315707) (lf 1605700) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838659591) (lf 1135007172595253302) (lf 5838659591) (lf 5838659591)) (node (lf 138001260044443) (lf 7895981168451274506268) (lf 138001260044443) (lf 138001260044443)) (node (lf 15638241445) (lf 8855392031758801862734) (lf 15638241445) (lf 15638241445)) (node (lf 3178765) (lf 127558113624156) (lf 3178765) (lf 3178765))) (node (node (lf 1319055) (lf 6420151563962208682000) (lf 1319055) (lf 1319055)) (node (lf 12175328519691862294538) (lf 7084369471799921393704) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1941613) (lf 8707628891700623392780) (lf 1941613) (lf 1941613)) (lf 3391829)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805780625) (lf 8855139796094808195088) (lf 10805780625) (lf 10805780625)) (node (lf 120959836651660) (lf 7822347321140702724136) (lf 120959836651660) (lf 120959836651660)) (node (lf 16980484325) (lf 8117333085738890510356) (lf 16980484325) (lf 16980484325))) (node (node (lf 92919001391241) (lf 1008895936393117712) (lf 92919001391241) (lf 92919001391241)) (node (lf 127554691580068) (lf 8265123208911926280208) (lf 127554691580068) (lf 127554691580068)) (node (lf 1098999269653364932) (lf 8855446056262632734764) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712114389) (lf 107763280150566) (lf 16712114389) (lf 16712114389))) (node (node (lf 87970662170764) (lf 1116999921246863400) (lf 87970662170764) (lf 87970662170764)) (node (lf 12550856883) (lf 7896071238244798824472) (lf 12550856883) (lf 12550856883)) (node (lf 16980353181) (lf 8043645209526441345082) (lf 16980353181) (lf 16980353181)) (node (lf 1153060609606910172) (lf 1933420) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 87971199107220) (lf 981891934036115520) (lf 87971199107220) (lf 87971199107220)) (node (lf 17181450400) (lf 7822257242551085383708) (lf 17181450400) (lf 17181450400)) (node (lf 16577781927) (lf 8855446081551400173658) (lf 16577781927) (lf 16577781927)) (lf 3178789))) (node (node (node (lf 1089541) (lf 3457393) (lf 1089541) (lf 1089541)) (node (lf 10773096719422698307588) (lf 6715389541134645952528) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7584096335) (lf 9150593959243499175976) (lf 7584096335) (lf 7584096335)) (node (lf 16040911023) (lf 7748542319452104507412) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624500363) (lf 927848735823216664) (lf 13624500363) (lf 13624500363)) (node (lf 102816082649227) (lf 8264843990133075312664) (lf 102816082649227) (lf 102816082649227)) (node (lf 118211594469526) (lf 9150422825756193669166) (lf 118211594469526) (lf 118211594469526)) (node (lf 16577880279) (lf 8707908129171172032550) (lf 16577880279) (lf 16577880279))) (node (node (lf 7748434236364146507923) (lf 1008900885470511148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16376021156) (lf 8855401009271242670104) (lf 16376021156) (lf 16376021156)) (node (lf 1925349) (lf 7822347334334842257472) (lf 1925349) (lf 1925349)) (node (lf 8658067577) (lf 111063828348996) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698373275) (lf 1117005970372755534) (lf 14698373275) (lf 14698373275)) (node (lf 11953940565910645915652) (lf 8043735265026314502172) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136904835915945) (lf 108860778528776) (lf 136904835915945) (lf 136904835915945)) (lf 3162419))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 88858040197222780681601030) (lf 8855220860888101011472) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 133604958691475) (lf 8264961094718503436332) (lf 133604958691475) (lf 133604958691475)) (node (lf 1990771) (lf 93469494558756) (lf 1990771) (lf 1990771))) (node (node (lf 10537279629) (lf 783715955829489692) (lf 10537279629) (lf 10537279629)) (node (lf 7315234853) (lf 6715389545532692463640) (lf 7315234853) (lf 7315234853)) (node (lf 120410684874907) (lf 9150593962542034059310) (lf 120410684874907) (lf 120410684874907)) (node (lf 140754200461544) (lf 134151828045866) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 117108525703317) (lf 864791194952532022) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362526745) (lf 7822176177757792567324) (lf 4362526745) (lf 4362526745)) (node (lf 7852597349) (lf 9298122889031309770816) (lf 7852597349) (lf 7852597349)) (node (lf 17248952545) (lf 129755660517446) (lf 17248952545) (lf 17248952545))) (node (node (lf 8117288054694580748428) (lf 1080987068958376032) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13356277897) (lf 7600833269868454576168) (lf 13356277897) (lf 13356277897)) (node (lf 8255266891) (lf 6272631652368769122316) (lf 8255266891) (lf 8255266891)) (lf 3227975))) (node (node (node (lf 11208417415) (lf 878287698908119056) (lf 11208417415) (lf 11208417415)) (node (lf 1384489) (lf 7896071233846752313360) (lf 1384489) (lf 1384489)) (node (lf 64327672045637) (lf 8855301941074556616748) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306045013) (lf 8560172045895129923620) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 11745222795) (lf 1116999920441557020) (lf 11745222795) (lf 11745222795)) (node (lf 1360147563759878158) (lf 6863008534118911098904) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 68725718556701) (lf 9298023804341949300790) (lf 68725718556701) (lf 68725718556701)) (node (lf 9298289549712696230074) (lf 134153572876356) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282175639) (lf 927843788759089210) (lf 12282175639) (lf 12282175639)) (node (lf 137451504222362) (lf 9150359765465805717532) (lf 137451504222362) (lf 137451504222362)) (node (lf 16443547845) (lf 9150593980134220103758) (lf 16443547845) (lf 16443547845)) (node (lf 3178773) (lf 134155988795496) (lf 3178773) (lf 3178773))) (node (node (lf 87971266216078) (lf 7600743184681767469072) (lf 87971266216078) (lf 87971266216078)) (node (lf 15772377291) (lf 8855256902879259574312) (lf 15772377291) (lf 15772377291)) (node (lf 13429734148749317144620) (lf 120955675049996) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3178857) (lf 1335429) (lf 1335429)) (node (lf 15100813457) (lf 6420223621556246741008) (lf 15100813457) (lf 15100813457)) (node (lf 129757137633420) (lf 9298086847040151207976) (lf 129757137633420) (lf 129757137633420)) (node (lf 9298240007368016167084) (lf 1212436) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 6198790635083801870468) (lf 1116982327450206224) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127554691563656) (lf 9298167898639304491024) (lf 127554691563656) (lf 127554691563656)) (node (lf 1098999269653250196) (lf 9298239971626505338924) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16443547861) (lf 120957419880486) (lf 16443547861) (lf 16443547861))) (node (node (lf 3422724115) (lf 819749701120606252) (lf 3422724115) (lf 3422724115)) (node (lf 16308986035) (lf 9150449835259330035736) (lf 16308986035) (lf 16308986035)) (node (lf 17181712604) (lf 9298023806540972556346) (lf 17181712604) (lf 17181712604)) (node (lf 1056887) (lf 134155183489116) (lf 1056887) (lf 1056887))) (node (node (lf 1269787) (lf 1080971125838446656) (lf 1269787) (lf 1269787)) (node (lf 581699) (lf 9297996768450533867548) (lf 581699) (lf 581699)) (node (lf 66528037642343) (lf 9298240000213807661152) (lf 66528037642343) (lf 66528037642343)) (lf 3309861))) (node (node (node (lf 4630585349) (lf 3228021) (lf 4630585349) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 7822194185559232315408) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 184725470445646) (lf 9298275998224501112872) (lf 184725470445646) (lf 184725470445646)) (node (lf 62129856946281) (lf 8117513229723985657876) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 24740957921293) (lf 981891931351760920) (lf 24740957921293) (lf 24740957921293)) (node (lf 8633913991695816810658) (lf 6346436649659320827928) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1794139) (lf 7896071250339426730030) (lf 1794139) (lf 1794139)) (node (lf 16577650871) (lf 111062083518506) (lf 16577650871) (lf 16577650871))) (node (node (lf 46730922074117) (lf 1116999921515298860) (lf 46730922074117) (lf 46730922074117)) (node (lf 16375906452) (lf 8855446045267516456984) (lf 16375906452) (lf 16375906452)) (node (lf 1925351) (lf 8855365002464456196160) (lf 1925351) (lf 1925351)) (node (lf 8658034785) (lf 9002956971651933814852) (lf 8658034785) (lf 8658034785))) (node (node (lf 51129237020685) (lf 1008922877850550356) (lf 51129237020685) (lf 51129237020685)) (node (lf 15369674949) (lf 9298113862040845713436) (lf 15369674949) (lf 15369674949)) (node (lf 16712016101) (lf 127552476479496) (lf 16712016101) (lf 16712016101)) (lf 3309875))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (node (lf 127005338443943) (lf 7084369458605781860368) (lf 127005338443943) (lf 127005338443943)) (node (lf 8929206034056162730178) (lf 7084387488397454164012) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577896691) (lf 97867541135396) (lf 16577896691) (lf 16577896691))) (node (node (lf 11610988677) (lf 837759151358033948) (lf 11610988677) (lf 11610988677)) (node (lf 130303739125925) (lf 7822194189957278826520) (lf 130303739125925) (lf 130303739125925)) (node (lf 1126020867820175514) (lf 9298276001523035996206) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 8255332443) (lf 1458226) (lf 8255332443) (lf 8255332443))) (node (node (lf 10537312389) (lf 963877534855512118) (lf 10537312389) (lf 10537312389)) (node (lf 8120623129) (lf 8855193845887406506012) (lf 8120623129) (lf 8120623129)) (node (lf 7315693637) (lf 9298140903429819285568) (lf 7315693637) (lf 7315693637)) (node (lf 3162371) (lf 8117513259410799607882) (lf 3162371) (lf 3162371))) (node (node (lf 990879889489035404) (lf 1117024659922944112) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13289160840) (lf 8855211866882985787432) (lf 13289160840) (lf 13289160840)) (node (lf 15906726091) (lf 90169349013516) (lf 15906726091) (lf 15906726091)) (lf 3244363))) (node (node (node (lf 1122313) (lf 878301992559493136) (lf 1122313) (lf 1122313)) (node (lf 2751782921) (lf 9150449830861283524624) (lf 2751782921) (lf 2751782921)) (node (lf 12544308438262509879364) (lf 8265069181109560524844) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13724936103172250566740) (lf 8707809048879858073636) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 13892968591) (lf 878296496611885096) (lf 13892968591) (lf 13892968591)) (node (lf 131403384971431) (lf 8043600154838469885976) (lf 131403384971431) (lf 131403384971431)) (node (lf 139103053766869) (lf 8265096208204882935862) (lf 139103053766869) (lf 139103053766869)) (node (lf 8389501021) (lf 134153707094086) (lf 8389501021) (lf 8389501021))) (node (node (lf 12282159239) (lf 981891933633462330) (lf 12282159239) (lf 12282159239)) (node (lf 8389140539) (lf 7084333436405832597532) (lf 8389140539) (lf 8389140539)) (node (lf 1892455) (lf 8265105231896812109908) (lf 1892455) (lf 1892455)) (lf 3375385)) (node (node (lf 4362346525) (lf 8264825971336519286800) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478159274122) (lf 8264979106917989695528) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104396091627) (lf 107761535320076) (lf 139104396091627) (lf 139104396091627)) (lf 3391835)))) (node (node (node (node (lf 1335431) (lf 3342697) (lf 1335431) (lf 1335431)) (node (lf 319523) (lf 7600815242275805528080) (lf 319523) (lf 319523)) (node (lf 12322920480632667160590) (lf 9298113868637915480104) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7449731119) (lf 134150351650836) (lf 7449731119) (lf 7449731119))) (node (node (lf 9597722763) (lf 878294296514854936) (lf 9597722763) (lf 9597722763)) (node (lf 90068884478223274941366282) (lf 6198808653873847435288) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1540295949585891398) (lf 8264961095818015064110) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 8121147495) (lf 107763280150566) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 864785697394393132) (lf 10403094675) (lf 10403094675)) (node (lf 133602945163411) (lf 8265069170114444247064) (lf 133602945163411) (lf 133602945163411)) (node (lf 17181712544) (lf 8855392020763685584954) (lf 17181712544) (lf 17181712544)) (node (lf 2105595) (lf 107764085456946) (lf 2105595) (lf 2105595))) (node (node (lf 10537361555) (lf 1135014321366990912) (lf 10537361555) (lf 10537361555)) (node (lf 1630403) (lf 8043645193033766928412) (lf 1630403) (lf 1630403)) (node (lf 13282160193960349040680) (lf 81372987424776) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3309863))) (node (node (node (lf 2483200005) (lf 3375481) (lf 2483200005) (lf 2483200005)) (node (lf 11611185285) (lf 8855211853688846254096) (lf 11611185285) (lf 11611185285)) (node (lf 63227757764691) (lf 7822203208151649861676) (lf 63227757764691) (lf 63227757764691)) (node (lf 132507192107241) (lf 91270471270436) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 95117487743115) (lf 1080971123154092056) (lf 95117487743115) (lf 95117487743115)) (node (lf 1417261) (lf 7600815246673852039192) (lf 1417261) (lf 1417261)) (node (lf 12765561280206010400794) (lf 9150449847353957941294) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 13872528070710259515496) (lf 127554758180906) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10182981046451145187332) (lf 864786796906020910) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 100617327796375) (lf 9298239960631389061144) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990891) (lf 8043735284817523802176) (lf 1990891) (lf 1990891)) (node (lf 8657838145) (lf 134153572876356) (lf 8657838145) (lf 8657838145))) (node (node (lf 86322065875085) (lf 981902379597906006) (lf 86322065875085) (lf 86322065875085)) (node (lf 14430101703) (lf 9150593952646429409308) (lf 14430101703) (lf 14430101703)) (node (lf 136905372803241) (lf 8117513223126915891208) (lf 136905372803241) (lf 136905372803241)) (lf 3178821))) (node (node (node (lf 4764803079) (lf 3506559) (lf 4764803079) (lf 4764803079)) (node (lf 127005875364007) (lf 8264961079325340647440) (lf 127005875364007) (lf 127005875364007)) (node (lf 8929206034056095482002) (lf 8855274919476792344620) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880275) (lf 115459727441956) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154255887) (lf 927848736091652124) (lf 3154255887) (lf 3154255887)) (node (lf 129753983303844) (lf 9297933715856727310360) (lf 129753983303844) (lf 129753983303844)) (node (lf 68725987057755) (lf 9150422830154240180278) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599019) (lf 134152364916786) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237015) (lf 1080963977066709046) (lf 1237015) (lf 1237015)) (node (lf 8120508441) (lf 6862963500321660567580) (lf 8120508441) (lf 8120508441)) (node (lf 6778560549) (lf 9150666030031676768320) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 120960372670546) (lf 3318163) (lf 3318163))) (node (node (lf 188431) (lf 1135043458626453624) (lf 188431) (lf 188431)) (node (lf 15570862216) (lf 8264925063722461151272) (lf 15570862216) (lf 15570862216)) (node (lf 16846250187) (lf 93467883945996) (lf 16846250187) (lf 16846250187)) (lf 3293521))) (node (node (node (lf 9731907719) (lf 864780748316999696) (lf 9731907719) (lf 9731907719)) (node (lf 7046766629) (lf 9298086833846011674640) (lf 7046766629) (lf 7046766629)) (node (lf 134705007206611) (lf 8855392013067104190508) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664576213) (lf 134151425392676) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1140973577) (lf 878307491728326696) (lf 1140973577) (lf 1140973577)) (node (lf 130853629149326) (lf 9297978751853001097240) (lf 130853629149326) (lf 130853629149326)) (node (lf 15101305045) (lf 8265105215404137693238) (lf 15101305045) (lf 15101305045)) (node (lf 139105067180253) (lf 134153975529546) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1253401) (lf 1135009371618508858) (lf 1253401) (lf 1253401)) (node (lf 4362444829) (lf 9150368772665060474908) (lf 4362444829) (lf 4362444829)) (node (lf 6912794663) (lf 9298140914424935563348) (lf 6912794663) (lf 6912794663)) (lf 3391773)) (node (node (lf 6509830169) (lf 6198808649475800924176) (lf 6509830169) (lf 6509830169)) (node (lf 15906611403) (lf 7600923341861002149928) (lf 15906611403) (lf 15906611403)) (node (lf 139104127639725) (lf 134149814779916) (lf 139104127639725) (lf 139104127639725)) (lf 3539291))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 155653) (lf 155653)) (node (lf 10805813393) (lf 7600761199080276983824) (lf 10805813393) (lf 10805813393)) (node (lf 15906414733) (lf 8855301938875533361192) (lf 15906414733) (lf 15906414733)) (node (lf 16980517101) (lf 91269397528596) (lf 16980517101) (lf 16980517101))) (node (node (lf 92919001325701) (lf 954870333050617872) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104447402121) (lf 9298113855443775946768) (lf 128104447402121) (lf 128104447402121)) (node (lf 134705007206597) (lf 8265123224305089069100) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980582645) (lf 93469628776486) (lf 16980582645) (lf 16980582645))) (node (node (lf 720655664502898824) (lf 1008913530189774888) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11289920813158002606098) (lf 9297996766251510611992) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 139103322218653) (lf 7600923351756606799930) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513900345131228) (lf 134154512400466) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88520954912905) (lf 954870336271843392) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581216) (lf 9150404801462079504412) (lf 1581216) (lf 1581216)) (node (lf 16040911047) (lf 9298239993616737894484) (lf 16040911047) (lf 16040911047)) (lf 3473695))) (node (node (node (lf 1335443) (lf 3309933) (lf 1335443) (lf 1335443)) (node (lf 1400995) (lf 9150341744470226436112) (lf 1400995) (lf 1400995)) (node (lf 130855776895118) (lf 8855419032465845207080) (lf 130855776895118) (lf 130855776895118)) (node (lf 16040943823) (lf 8560172037099036901396) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624270987) (lf 878304192119652376) (lf 13624270987) (lf 13624270987)) (node (lf 102815948431499) (lf 7084252369413516525592) (lf 102815948431499) (lf 102815948431499)) (node (lf 118211661586583) (lf 7822257252446690033710) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130791) (lf 127554489745446) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 963877534184423468) (lf 12013756563) (lf 12013756563)) (node (lf 16443138197) (lf 8855392002071987912728) (lf 16443138197) (lf 16443138197)) (node (lf 942183) (lf 9150666026733141884986) (lf 942183) (lf 942183)) (node (lf 2023663) (lf 7748524331441874059332) (lf 2023663) (lf 2023663))) (node (node (lf 14698111123) (lf 1008919579315667022) (lf 14698111123) (lf 14698111123)) (node (lf 1459212463387459588) (lf 7822347314543632957468) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16175145191) (lf 7231889363602151653384) (lf 16175145191) (lf 16175145191)) (lf 3408175))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 56628003282983) (lf 7084333429808762830864) (lf 56628003282983) (lf 56628003282983)) (node (lf 118211795902611) (lf 7084369473998944649260) (lf 118211795902611) (lf 118211795902611)) (node (lf 140753663541484) (lf 93469494558756) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 95117487743109) (lf 756694358065217564) (lf 95117487743109) (lf 95117487743109)) (node (lf 7315234859) (lf 9150341748868272947224) (lf 7315234859) (lf 7315234859)) (node (lf 121510733439131) (lf 9150539919346505515054) (lf 121510733439131) (lf 121510733439131)) (node (lf 140754200477940) (lf 8117513241818613563434) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14295408787) (lf 1080971124630487086) (lf 14295408787) (lf 14295408787)) (node (lf 135252212498582) (lf 6862945485923151052828) (lf 135252212498582) (lf 135252212498582)) (node (lf 1597603) (lf 8265105220901695832128) (lf 1597603) (lf 1597603)) (node (lf 17249018097) (lf 8117513257211776352326) (lf 17249018097) (lf 17249018097))) (node (node (lf 121506840682637) (lf 1080983770423492698) (lf 121506840682637) (lf 121506840682637)) (node (lf 15503777927) (lf 6715389554328785485864) (lf 15503777927) (lf 15503777927)) (node (lf 8255283307) (lf 81373255860236) (lf 8255283307) (lf 8255283307)) (lf 3342661))) (node (node (node (lf 13355786375) (lf 734170311808974864) (lf 13355786375) (lf 13355786375)) (node (lf 8486285992611741450374) (lf 9297996761853464100880) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 64327135158341) (lf 7896071249239915102252) (lf 64327135158341) (lf 64327135158341)) (node (lf 9224480056519836713138) (lf 134151425392676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956871) (lf 1008913529384468508) (lf 9731956871) (lf 9731956871)) (node (lf 1433647) (lf 8855220865286147522584) (lf 1433647) (lf 1433647)) (node (lf 68725987057749) (lf 8265006136212335362102) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846250203) (lf 120959433146436) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838921751) (lf 1135014320695902262) (lf 5838921751) (lf 5838921751)) (node (lf 102816283967642) (lf 8043555121041219354652) (lf 102816283967642) (lf 102816283967642)) (node (lf 16443613413) (lf 9150539936938691559502) (lf 16443613413) (lf 16443613413)) (node (lf 3326221) (lf 129757136912476) (lf 3326221) (lf 3326221))) (node (node (lf 1269911) (lf 6715299469142098378768) (lf 1269911) (lf 1269911)) (node (lf 14698537163) (lf 7600878305864728363048) (lf 14698537163) (lf 14698537163)) (node (lf 68727060930667) (lf 9002776796880513089548) (lf 68727060930667) (lf 68727060930667)) (lf 3424597)))) (node (node (node (node (lf 1106053) (lf 3228003) (lf 1106053) (lf 1106053)) (node (lf 12953329817) (lf 9150287701274697891856) (lf 12953329817) (lf 12953329817)) (node (lf 129755929673868) (lf 8265069178910537269288) (lf 129755929673868) (lf 129755929673868)) (node (lf 139104127590573) (lf 97866467393556) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10268844169) (lf 1008913528579162128) (lf 10268844169) (lf 10268844169)) (node (lf 1044928033423917192) (lf 9150566924451595370512) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 990909030104334484) (lf 9150593961442522431532) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104664461525) (lf 108862791794726) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 87970662170760) (lf 1134999476013858856) (lf 87970662170760) (lf 87970662170760)) (node (lf 12282388627) (lf 8043645190834743672856) (lf 12282388627) (lf 12282388627)) (node (lf 9298167940976811344028) (lf 8265006138411358617658) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1139548161054703836) (lf 1998964) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 84122707067016) (lf 1008911880586788928) (lf 84122707067016) (lf 84122707067016)) (node (lf 17181450400) (lf 8264979100320919928860) (lf 17181450400) (lf 17181450400)) (node (lf 15503777959) (lf 9298167939321234718810) (lf 15503777959) (lf 15503777959)) (lf 3195173))) (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (node (lf 10773348923201055662114) (lf 6862963493724590800912) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 6510206993) (lf 9298167911833444024360) (lf 6510206993) (lf 6510206993)) (node (lf 16040714415) (lf 111060607123476) (lf 16040714415) (lf 16040714415))) (node (node (lf 7453250302387237781643) (lf 954870333587488792) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 129205167055019) (lf 8855139800492854706200) (lf 129205167055019) (lf 129205167055019)) (node (lf 135254360342678) (lf 9297996778346138517550) (lf 135254360342678) (lf 135254360342678)) (node (lf 16577880247) (lf 9003056034351061729318) (lf 16577880247) (lf 16577880247))) (node (node (lf 1220629) (lf 1008900880973979692) (lf 1220629) (lf 1220629)) (node (lf 16376021140) (lf 8265123213309972791320) (lf 16376021140) (lf 16376021140)) (node (lf 1990885) (lf 7896134310629814681664) (lf 1990885) (lf 1990885)) (node (lf 8658067569) (lf 9002920942854914785348) (lf 8658067569) (lf 8658067569))) (node (node (lf 8043618171440365453450) (lf 1135020368882270286) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1745093) (lf 8265096193911231774748) (lf 1745093) (lf 1745093)) (node (lf 15638257833) (lf 111059801817096) (lf 15638257833) (lf 15638257833)) (lf 3195187))) (node (node (node (lf 13221601413) (lf 3441021) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 9150368766067990708240) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 133605361377491) (lf 8855256905078282829868) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852679251) (lf 8117333094534983532580) (lf 7852679251) (lf 7852679251))) (node (node (lf 11611021453) (lf 878297595318222876) (lf 11611021453) (lf 11611021453)) (node (lf 59926403915789) (lf 6862963498122637312024) (lf 59926403915789) (lf 59926403915789)) (node (lf 1126020867820241098) (lf 9298167915131978907694) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2056315) (lf 8707854088174666743850) (lf 2056315) (lf 2056315))) (node (node (lf 10268876933) (lf 878307492667850806) (lf 10268876933) (lf 10268876933)) (node (lf 8120705079) (lf 7895963154052764991516) (lf 8120705079) (lf 8120705079)) (node (lf 7047258181) (lf 8265123235300205346880) (lf 7047258181) (lf 7047258181)) (node (lf 17248952513) (lf 134153707094086) (lf 17248952513) (lf 17248952513))) (node (node (lf 990879889489084564) (lf 1117015863829921888) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15637995657) (lf 7822194198753371848744) (lf 15637995657) (lf 15637995657)) (node (lf 7181262891) (lf 90169349013516) (lf 7181262891) (lf 7181262891)) (lf 3293511))) (node (node (node (lf 13355901063) (lf 878294295977984016) (lf 13355901063) (lf 13355901063)) (node (lf 2751782949) (lf 8043645186436697161744) (lf 2751782949) (lf 2751782949)) (node (lf 51132995510293) (lf 9150449846254446313516) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936103172250681428) (lf 8707745998485074772004) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 13892706443) (lf 1134996726765027356) (lf 13892706443) (lf 13892706443)) (node (lf 1360147563759845390) (lf 7084369463003828371480) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 15101305051) (lf 8855364996966898057270) (lf 15101305051) (lf 15101305051)) (node (lf 2072701) (lf 1622086) (lf 2072701) (lf 2072701))) (node (node (lf 14429659287) (lf 927848738104918074) (lf 14429659287) (lf 14429659287)) (node (lf 1126002723126591642) (lf 9297933718055750565916) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16443547813) (lf 9298167932724164952142) (lf 16443547813) (lf 16443547813)) (node (lf 3277077) (lf 134156257230956) (lf 3277077) (lf 3277077))) (node (node (lf 1318945) (lf 7822104113566684741648) (lf 1318945) (lf 1318945)) (node (lf 14698504331) (lf 9150404808059149271080) (lf 14698504331) (lf 14698504331)) (node (lf 13429788193594314407980) (lf 127552744914956) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3490135)))) (node (node (node (node (lf 1597573) (lf 3211625) (lf 1597573) (lf 1597573)) (node (lf 15101075617) (lf 6715371526736136437776) (lf 15101075617) (lf 15101075617)) (node (lf 1695823) (lf 8265096200508301541416) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 120956211920916) (lf 1957999) (lf 1957999))) (node (node (lf 2885787659) (lf 1116999919636250640) (lf 2885787659) (lf 2885787659)) (node (lf 1400875) (lf 9150666003643397701648) (lf 1400875) (lf 1400875)) (node (lf 1761367) (lf 9298276000423524368428) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618513108) (lf 127554489745446) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5570207763) (lf 878301994438541356) (lf 5570207763) (lf 5570207763)) (node (lf 16308920467) (lf 9298023787849274884120) (lf 16308920467) (lf 16308920467)) (node (lf 15101296800) (lf 8265069188806141919290) (lf 15101296800) (lf 15101296800)) (node (lf 1007735) (lf 129757942218856) (lf 1007735) (lf 1007735))) (node (node (lf 3959660571) (lf 1116998271643877440) (lf 3959660571) (lf 3959660571)) (node (lf 614467) (lf 7600923335263932383260) (lf 614467) (lf 614467)) (node (lf 66528037642341) (lf 9298276029010826690656) (lf 66528037642341) (lf 66528037642341)) (lf 3326245))) (node (node (node (lf 1409392645) (lf 3277173) (lf 1409392645) (lf 1409392645)) (node (lf 11611218085) (lf 7895981161854204739600) (lf 11611218085) (lf 11611218085)) (node (lf 184725470298128) (lf 6715398563727063498796) (lf 184725470298128) (lf 184725470298128)) (node (lf 7584211053) (lf 120956211920916) (lf 7584211053) (lf 7584211053))) (node (node (lf 9887652990688889487364) (lf 1008895936929988632) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8633859947400709554314) (lf 6715371531134182948888) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 51133398278219) (lf 8043645202929371578414) (lf 51133398278219) (lf 51133398278219)) (node (lf 9150697582724241866934) (lf 115460130095146) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182981046451145187346) (lf 1135001675037114412) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1499191) (lf 9150593950447406153752) (lf 1499191) (lf 1499191)) (node (lf 1990887) (lf 9150512907644345892928) (lf 1990887) (lf 1990887)) (node (lf 8658034753) (lf 120959433146436) (lf 8658034753) (lf 8658034753))) (node (node (lf 6241361941) (lf 1080980471888609364) (lf 6241361941) (lf 6241361941)) (node (lf 14295801989) (lf 8265123215508996046876) (lf 14295801989) (lf 14295801989)) (node (lf 136904835899561) (lf 129751499767816) (lf 136904835899561) (lf 136904835899561)) (lf 3326259))) (node (node (node (lf 7231862348606289805445) (lf 3408255) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100616656707719) (lf 7600878292670588829712) (lf 100616656707719) (lf 100616656707719)) (node (lf 8043744303020015894674) (lf 7600896322462261133356) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846332147) (lf 107763145932836) (lf 16846332147) (lf 16846332147))) (node (node (lf 11611119757) (lf 878304192388087836) (lf 11611119757) (lf 11611119757)) (node (lf 130303739125901) (lf 8264916047727113371672) (lf 130303739125901) (lf 130303739125901)) (node (lf 1126020317460381850) (lf 7084387493895012302902) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8255266907) (lf 120958225186866) (lf 8255266907) (lf 8255266907))) (node (node (lf 14295474325) (lf 981891933365026870) (lf 14295474325) (lf 14295474325)) (node (lf 4362412057) (lf 9150341751067296202780) (lf 4362412057) (lf 4362412057)) (node (lf 7315693605) (lf 8855446067257749012544) (lf 7315693605) (lf 7315693605)) (node (lf 3187075) (lf 127556905664586) (lf 3187075) (lf 3187075))) (node (node (lf 270359) (lf 1117024662070427760) (lf 270359) (lf 270359)) (node (lf 127556637982856) (lf 9150359772062875484200) (lf 127556637982856) (lf 127556637982856)) (node (lf 15906726059) (lf 8117306059743079727116) (lf 15906726059) (lf 15906726059)) (lf 3293515))) (node (node (node (lf 22541666230281) (lf 837759150552727568) (lf 22541666230281) (lf 22541666230281)) (node (lf 7046766631) (lf 9298023783451228373008) (lf 7046766631) (lf 7046766631)) (node (lf 12544308438262509879316) (lf 8855364991469339918380) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104933028083) (lf 120957285662756) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7600842263877932630150) (lf 878301994170105896) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131403384971407) (lf 8264961083723387158552) (lf 131403384971407) (lf 131403384971407)) (node (lf 16980353243) (lf 8855392018564662329398) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672658419804) (lf 1654858) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14429642887) (lf 1008913531397734458) (lf 14429642887) (lf 14429642887)) (node (lf 3959791645) (lf 7822203199355556839452) (lf 3959791645) (lf 3959791645)) (node (lf 7986815079) (lf 8855401042256591503444) (lf 7986815079) (lf 7986815079)) (lf 3424537)) (node (node (lf 6509830173) (lf 8855121781696298680336) (lf 6509830173) (lf 6509830173)) (node (lf 14832722117) (lf 8855274917277769089064) (lf 14832722117) (lf 14832722117)) (node (lf 16175177963) (lf 115458116829196) (lf 16175177963) (lf 16175177963)) (lf 3440987)))) (node (node (node (node (lf 1597575) (lf 3178861) (lf 1597575) (lf 1597575)) (node (lf 352291) (lf 7895963147455695224848) (lf 352291) (lf 352291)) (node (lf 131405532717255) (lf 8265105207707556298792) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194347) (lf 8117369114535909539860) (lf 16175194347) (lf 16175194347))) (node (node (lf 10403029131) (lf 774708756306296856) (lf 10403029131) (lf 10403029131)) (node (lf 90068884532266470469812234) (lf 6346382606463792283672) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1540278906820018198) (lf 8855256906177794457646) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 8121147479) (lf 8560172046994641551398) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 878307491996762156) (lf 12013707411) (lf 12013707411)) (node (lf 133603213598867) (lf 8855364980474223640600) (lf 133603213598867) (lf 133603213598867)) (node (lf 843877) (lf 9298113878533520130106) (lf 843877) (lf 843877)) (node (lf 2105591) (lf 7748524321546269409330) (lf 2105591) (lf 2105591))) (node (node (lf 10537361547) (lf 954876383787122766) (lf 10537361547) (lf 10537361547)) (node (lf 1663171) (lf 8265006121918684200988) (lf 1663171) (lf 1663171)) (node (lf 13282196222757368004648) (lf 90169080578056) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3162411))) (node (node (node (lf 4630683653) (lf 3424633) (lf 4630683653) (lf 4630683653)) (node (lf 15369347237) (lf 9150359758868735950864) (lf 15369347237) (lf 15369347237)) (node (lf 63228026216531) (lf 8264925065921484406828) (lf 63228026216531) (lf 63228026216531)) (node (lf 141303419347177) (lf 7231871364596804927524) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9731940491) (lf 1116982327987077144) (lf 9731940491) (lf 9731940491)) (node (lf 3020251173) (lf 7822176175558769311768) (lf 3020251173) (lf 3020251173)) (node (lf 12765696388745191374874) (lf 9298023799943902789678) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 136905775554793) (lf 129753781469226) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 86321931657363) (lf 878307492130979886) (lf 86321931657363) (lf 86321931657363)) (node (lf 135801968418983) (lf 9298275989428408090648) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925315) (lf 8265096213702441074752) (lf 1925315) (lf 1925315)) (node (lf 17249050873) (lf 9003002007648207601732) (lf 17249050873) (lf 17249050873))) (node (node (lf 121506572230805) (lf 1008923977362178134) (lf 121506572230805) (lf 121506572230805)) (node (lf 15503843527) (lf 9298167905236374257692) (lf 15503843527) (lf 15503843527)) (node (lf 16175145129) (lf 120955406614536) (lf 16175145129) (lf 16175145129)) (lf 3195205))) (node (node (node (lf 4765048839) (lf 3539327) (lf 4765048839) (lf 4765048839)) (node (lf 127005338427527) (lf 8855256889685120040976) (lf 127005338427527) (lf 127005338427527)) (node (lf 1744981) (lf 9150422824656682041388) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 1343524) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301739535) (lf 954870333855924252) (lf 5301739535) (lf 5301739535)) (node (lf 1062944631225090188) (lf 6715398552731947221016) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332555816989) (lf 7600923349557583544374) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599003) (lf 108864805060676) (lf 16980599003) (lf 16980599003))) (node (node (lf 3691192343) (lf 1080971125167358006) (lf 3691192343) (lf 3691192343)) (node (lf 1531963) (lf 7084324429206577840156) (lf 1531963) (lf 1531963)) (node (lf 15906709733) (lf 9298239982621621616704) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 127557442535506) (lf 3211529) (lf 3211529))) (node (node (lf 1288047087359016974) (lf 5756068777307456864272) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 1663051) (lf 8855220874082240544808) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 7231889365801174908940) (lf 16846250155) (lf 16846250155)) (lf 3227987))) (node (node (node (lf 92919001325703) (lf 864770297789153296) (lf 92919001325703) (lf 92919001325703)) (node (lf 57727112224777) (lf 8043735258429244735504) (lf 57727112224777) (lf 57727112224777)) (node (lf 121510330785941) (lf 9150539918246993887276) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549875) (lf 8560280132286187012132) (lf 16980549875) (lf 16980549875))) (node (node (lf 1140957193) (lf 927848736896958504) (lf 1140957193) (lf 1140957193)) (node (lf 130853629116558) (lf 7084387477402337886232) (lf 130853629116558) (lf 130853629116558)) (node (lf 139103322218709) (lf 8855446061760190873654) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224719085) (lf 1720402) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1677910037) (lf 1135014320964337722) (lf 1677910037) (lf 1677910037)) (node (lf 8389140525) (lf 7084369465202851627036) (lf 8389140525) (lf 8389140525)) (node (lf 16040927463) (lf 8855446078252865290324) (lf 16040927463) (lf 16040927463)) (lf 3522845)) (node (node (lf 4362346513) (lf 6346382602065745772560) (lf 4362346513) (lf 4362346513)) (node (lf 14832722061) (lf 7822284270745919422504) (lf 14832722061) (lf 14832722061)) (node (lf 15906726061) (lf 90169885884436) (lf 15906726061) (lf 15906726061)) (lf 3318163))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 548869) (lf 548869)) (node (lf 12953329821) (lf 7822122127965194256400) (lf 12953329821) (lf 12953329821)) (node (lf 15906611341) (lf 9150449844055423057960) (lf 15906611341) (lf 15906611341)) (node (lf 139104396091565) (lf 93468420816916) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10268778629) (lf 963877532305375248) (lf 10268778629) (lf 10268778629)) (node (lf 128104447385737) (lf 8265105194513416765456) (lf 128104447385737) (lf 128104447385737)) (node (lf 134705007206549) (lf 8855419034664868462636) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905641205973) (lf 8707628905994274553894) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 720655664502898824) (lf 1080971124227833896) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11289920815357025861650) (lf 7600923333064909127704) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16980353237) (lf 7822284280641524072506) (lf 16980353237) (lf 16980353237)) (node (lf 1153060609606975724) (lf 1802332) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 720660063086346376) (lf 963877535526600768) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 2097345) (lf 7084387479601361141788) (lf 2097345) (lf 2097345)) (node (lf 16040911015) (lf 9298276022413756923988) (lf 16040911015) (lf 16040911015)) (lf 3490079))) (node (node (node (lf 1597587) (lf 3342701) (lf 1597587) (lf 1597587)) (node (lf 1466531) (lf 9297915697060171284496) (lf 1466531) (lf 1466531)) (node (lf 130855776862350) (lf 9298140890235679752232) (lf 130855776862350) (lf 130855776862350)) (node (lf 16040943791) (lf 7748524305053594992660) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476885643) (lf 864780748853870616) (lf 11476885643) (lf 11476885643)) (node (lf 129205167038635) (lf 7822122132363240767512) (lf 129205167038635) (lf 129205167038635)) (node (lf 135804116066455) (lf 8264979110216524578862) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130775) (lf 8560280133385698639910) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161240211) (lf 981891932693938220) (lf 14161240211) (lf 14161240211)) (node (lf 16443023509) (lf 9150539907251877609496) (lf 16443023509) (lf 16443023509)) (node (lf 106994141370981130044981282) (lf 9298239979323086733370) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140754267586798) (lf 108864805060676) (lf 140754267586798) (lf 140754267586798))) (node (node (lf 12550627467) (lf 1080977171206242382) (lf 12550627467) (lf 12550627467)) (node (lf 1459221259480481796) (lf 8265069172313467502620) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 132506789404841) (lf 97865662087176) (lf 132506789404841) (lf 132506789404841)) (lf 3457327))) (node (node (node (lf 13221568645) (lf 3375485) (lf 13221568645) (lf 13221568645)) (node (lf 30239724199943) (lf 7822203192758487072784) (lf 30239724199943) (lf 30239724199943)) (node (lf 133605361361107) (lf 7600878308063751618604) (lf 133605361361107) (lf 133605361361107)) (node (lf 140753663541480) (lf 7231889378995314442276) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9731940485) (lf 878294296783290396) (lf 9731940485) (lf 9731940485)) (node (lf 59926403964941) (lf 9297915701458217795608) (lf 59926403964941) (lf 59926403964941)) (node (lf 138003542139083) (lf 9298113871936450363438) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905708437736) (lf 127554758180906) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 86321931657349) (lf 1135002774548742190) (lf 86321931657349) (lf 86321931657349)) (node (lf 1107986125593821334) (lf 7084306414808068325404) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8929278100447367282850) (lf 8855401031261475225664) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018081) (lf 9002956972751445442630) (lf 17249018081) (lf 17249018081))) (node (node (lf 121506572181645) (lf 1135026965952036954) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486466157489704943750) (lf 6862963506918730334248) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742795) (lf 7231790286609372577804) (lf 7315742795) (lf 7315742795)) (lf 3162439))) (node (node (node (lf 11208351879) (lf 878285499884830736) (lf 11208351879) (lf 11208351879)) (node (lf 8486322021408760414342) (lf 7600923328666862616592) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 46734814781461) (lf 8043645201829859950636) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 97867541135396) (lf 2007157) (lf 2007157))) (node (node (lf 11745239183) (lf 1080953531236483100) (lf 11745239183) (lf 11745239183)) (node (lf 1360112928808026126) (lf 9150368770466037219352) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 53332555767837) (lf 8855301946572114755638) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846250171) (lf 127556503011396) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268893331) (lf 864793393975787578) (lf 10268893331) (lf 10268893331)) (node (lf 137451504287914) (lf 8264916049926136627228) (lf 137451504287914) (lf 137451504287914)) (node (lf 15906676933) (lf 9298113889528636407886) (lf 15906676933) (lf 15906676933)) (node (lf 3375377) (lf 134155183489116) (lf 3375377) (lf 3375377))) (node (node (lf 1269903) (lf 6862873421732043227152) (lf 1269903) (lf 1269903)) (node (lf 15772278987) (lf 7822239234749645635624) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930661) (lf 107761535320076) (lf 68727060930661) (lf 68727060930661)) (lf 3359063)))) (node (node (node (node (lf 1138821) (lf 3260771) (lf 1138821) (lf 1138821)) (node (lf 15100813465) (lf 9297861653864642740240) (lf 15100813465) (lf 15100813465)) (node (lf 129757137682572) (lf 8855364989270316662824) (lf 129757137682572) (lf 129757137682572)) (node (lf 15906676909) (lf 107762072190996) (lf 15906676909) (lf 15906676909))) (node (node (lf 11342585993) (lf 1080953530431176720) (lf 11342585993) (lf 11342585993)) (node (lf 1044928033423917192) (lf 9298140877041540218896) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1098995421161226388) (lf 9298167914032467279916) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980549861) (lf 111061815083046) (lf 16980549861) (lf 16980549861))) (node (node (lf 87970662154376) (lf 1135014319756378152) (lf 87970662154376) (lf 87970662154376)) (node (lf 16308953267) (lf 8265006119719660945432) (lf 16308953267) (lf 16308953267)) (node (lf 1843297) (lf 8855301948771138011194) (lf 1843297) (lf 1843297)) (node (lf 1153060609204256988) (lf 127558113624156) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 87971199107208) (lf 1008913531800387648) (lf 87971199107208) (lf 87971199107208)) (node (lf 1597507) (lf 8855274910680699322396) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266164902) (lf 9150666044325327929434) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227941))) (node (node (node (lf 1409359877) (lf 3506545) (lf 1409359877) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 7084324422609508073488) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7583948817) (lf 9150666016837537234984) (lf 7583948817) (lf 7583948817)) (node (lf 8855513644349823500462) (lf 8117477200926966628372) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1155085) (lf 963859940656201752) (lf 1155085) (lf 1155085)) (node (lf 129205167022219) (lf 9150287705672744402968) (lf 129205167022219) (lf 129205167022219)) (node (lf 135254360244374) (lf 7600923345159537033262) (lf 135254360244374) (lf 135254360244374)) (node (lf 16577781975) (lf 97867943788586) (lf 16577781975) (lf 16577781975))) (node (node (lf 46731190509587) (lf 1008913530458210348) (lf 46731190509587) (lf 46731190509587)) (node (lf 134152365310100) (lf 8855419023669752184856) (lf 134152365310100) (lf 134152365310100)) (node (lf 1876163) (lf 8043708263219759530048) (lf 1876163) (lf 1876163)) (node (lf 8658067553) (lf 115461874925636) (lf 8658067553) (lf 8658067553))) (node (node (lf 1286173) (lf 963886881576763476) (lf 1286173) (lf 1286173)) (node (lf 1876165) (lf 8855392004271011168284) (lf 1876165) (lf 1876165)) (node (lf 136905372803301) (lf 1114120) (lf 136905372803301) (lf 136905372803301)) (lf 3227955))) (node (node (node (lf 11074183301) (lf 3506557) (lf 11074183301) (lf 11074183301)) (node (lf 100617059377319) (lf 9297942718657935556624) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410953375891) (lf 9150404810258172526636) (lf 120410953375891) (lf 120410953375891)) (node (lf 7852679219) (lf 8707628904894762926116) (lf 7852679219) (lf 7852679219))) (node (node (lf 95118293049477) (lf 819744752848519196) (lf 95118293049477) (lf 95118293049477)) (node (lf 7315234829) (lf 7084324427007554584600) (lf 7315234829) (lf 7315234829)) (node (lf 990912328639266970) (lf 9150666020136072118318) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 8389615707) (lf 107764085456946) (lf 8389615707) (lf 8389615707))) (node (node (lf 117108257235077) (lf 927848737836482614) (lf 117108257235077) (lf 117108257235077)) (node (lf 3691323417) (lf 8043537106642709839900) (lf 3691323417) (lf 3691323417)) (node (lf 7047258149) (lf 8855419045659984740416) (lf 7047258149) (lf 7047258149)) (node (lf 17248821441) (lf 9003002008747719229510) (lf 17248821441) (lf 17248821441))) (node (node (lf 990879889489084556) (lf 1117015865977405536) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15637979273) (lf 7895981175048344272936) (lf 15637979273) (lf 15637979273)) (node (lf 16040960235) (lf 7231862344203410636812) (lf 16040960235) (lf 16040960235)) (lf 3162443))) (node (node (node (lf 13356032135) (lf 774708755769425936) (lf 13356032135) (lf 13356032135)) (node (lf 22542605918217) (lf 8265006115321614434320) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327672045589) (lf 9298023798844391161900) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724918087124272316500) (lf 111061680865316) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11745222791) (lf 1135014318951071772) (lf 11745222791) (lf 11745222791)) (node (lf 11142328842320922066958) (lf 7600878297068635340824) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 123709890977949) (lf 9150512902146787754038) (lf 123709890977949) (lf 123709890977949)) (node (lf 8389566573) (lf 120959567364166) (lf 8389566573) (lf 8389566573))) (node (node (lf 12282159251) (lf 954870335869190202) (lf 12282159251) (lf 12282159251)) (node (lf 4362559533) (lf 6715398554930970476572) (lf 4362559533) (lf 4362559533)) (node (lf 15369543845) (lf 9150666037728258162766) (lf 15369543845) (lf 15369543845)) (lf 3293461)) (node (node (lf 2214830105) (lf 7895891089861657165840) (lf 2214830105) (lf 2214830105)) (node (lf 15772246155) (lf 9297978760649094119464) (lf 15772246155) (lf 15772246155)) (node (lf 13429788191944845590572) (lf 129751768203276) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3539287)))) (node (node (node (node (lf 1138823) (lf 3228009) (lf 1138823) (lf 1138823)) (node (lf 8265006124671490523280) (lf 6862945479326081286160) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 5302214727) (lf 8855392010868080934952) (lf 5302214727) (lf 5302214727)) (node (lf 7584211023) (lf 127553281785876) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033271307) (lf 1135014318145765392) (lf 5033271307) (lf 5033271307)) (node (lf 32438747504683) (lf 9298239956233342550032) (lf 32438747504683) (lf 32438747504683)) (node (lf 65426781003799) (lf 7084369475098456277038) (lf 65426781003799) (lf 65426781003799)) (node (lf 2023543) (lf 129753513033766) (lf 2023543) (lf 2023543))) (node (node (lf 5570453523) (lf 837764099630121004) (lf 5570453523) (lf 5570453523)) (node (lf 102816619585683) (lf 7822347312344609701912) (lf 102816619585683) (lf 102816619585683)) (node (lf 140752589652128) (lf 9298086856935755857978) (lf 140752589652128) (lf 140752589652128)) (node (lf 1007727) (lf 134155988795496) (lf 1007727) (lf 1007727))) (node (node (lf 6107144219) (lf 1116999922857476160) (lf 6107144219) (lf 6107144219)) (node (lf 680003) (lf 7822284264148849655836) (lf 680003) (lf 680003)) (node (lf 66528037642281) (lf 9298276037806919712880) (lf 66528037642281) (lf 66528037642281)) (lf 3162407))) (node (node (node (lf 2483134469) (lf 3309941) (lf 2483134469) (lf 2483134469)) (node (lf 11342749829) (lf 8043555114444149587984) (lf 11342749829) (lf 11342749829)) (node (lf 1728595) (lf 6862972516317008347180) (lf 1728595) (lf 1728595)) (node (lf 7584194665) (lf 127553281785876) (lf 7584194665) (lf 7584194665))) (node (node (lf 9887652997285959254020) (lf 1008913529116033048) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8633913990596238000266) (lf 6862945483724127797272) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 67626072694859) (lf 8265006131814288850990) (lf 67626072694859) (lf 67626072694859)) (node (lf 2039929) (lf 1392682) (lf 2039929) (lf 2039929))) (node (node (lf 10182981044251920580612) (lf 1135014320024813612) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3691405351) (lf 9298167903037351002136) (lf 3691405351) (lf 3691405351)) (node (lf 1892547) (lf 9298086860234290741312) (lf 1892547) (lf 1892547)) (node (lf 8657969249) (lf 127556503011396) (lf 8657969249) (lf 8657969249))) (node (node (lf 6241361933) (lf 1117009268907638868) (lf 6241361933) (lf 6241361933)) (node (lf 1630279) (lf 9298140883638609985564) (lf 1630279) (lf 1630279)) (node (lf 15638241449) (lf 134149546344456) (lf 15638241449) (lf 15638241449)) (lf 3350935))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (node (lf 127005875314855) (lf 7822239221555506102288) (lf 127005875314855) (lf 127005875314855)) (node (lf 8929188018558074372242) (lf 7822257251347178405932) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662547) (lf 108862657576996) (lf 16443662547) (lf 16443662547))) (node (node (lf 6346382602072256233604) (lf 864780749122306076) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 8855211858086892765208) (lf 130303739076749) (lf 130303739076749)) (node (lf 1810525) (lf 8264979114614571089974) (lf 1810525) (lf 1810525)) (node (lf 8255135803) (lf 127555295051826) (lf 8255135803) (lf 8255135803))) (node (node (lf 14295408773) (lf 1008906383028650038) (lf 14295408773) (lf 14295408773)) (node (lf 8120705065) (lf 9297915703657241051164) (lf 8120705065) (lf 8120705065)) (node (lf 7852564549) (lf 9150593972437638709312) (lf 7852564549) (lf 7852564549)) (node (lf 3219847) (lf 129755928952906) (lf 3219847) (lf 3219847))) (node (node (lf 221207) (lf 1135039060579942512) (lf 221207) (lf 221207)) (node (lf 127556637982856) (lf 9297933724652820332584) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040943819) (lf 9002749775282748817420) (lf 16040943819) (lf 16040943819)) (lf 3457359))) (node (node (node (lf 9740061023700435124228) (lf 878304191582781456) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57727112241161) (lf 7822347307946563190800) (lf 57727112241161) (lf 57727112241161)) (node (lf 102762974726246480931749908) (lf 9298086849239174463532) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905641320661) (lf 127554355527716) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1187857) (lf 878304193193394216) (lf 1187857) (lf 1187857)) (node (lf 96218677297294) (lf 8855256894083166552088) (lf 96218677297294) (lf 96218677297294)) (node (lf 14832853149) (lf 9150539923744552026166) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245805) (lf 120959835799626) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14429905047) (lf 1080971125435793466) (lf 14429905047) (lf 14429905047)) (node (lf 8389091373) (lf 8264925057125391384604) (lf 8389091373) (lf 8389091373)) (node (lf 7047274567) (lf 8265123246295321624660) (lf 7047274567) (lf 7047274567)) (lf 3522841)) (node (node (lf 2214797329) (lf 9150269686876188377104) (lf 2214797329) (lf 2214797329)) (node (lf 15906463941) (lf 9150422822457658785832) (lf 15906463941) (lf 15906463941)) (node (lf 132507057873069) (lf 120955675049996) (lf 132507057873069) (lf 132507057873069)) (lf 3473755)))) (node (node (node (node (lf 1204363) (lf 3195245) (lf 1204363) (lf 1204363)) (node (lf 417827) (lf 8043537100045640073232) (lf 417827) (lf 417827)) (node (lf 113813078204559) (lf 8855401018067335692328) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194343) (lf 7305793440084505690132) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476770955) (lf 878296495538143256) (lf 11476770955) (lf 11476770955)) (node (lf 102816082665643) (lf 6420169582758764707864) (lf 102816082665643) (lf 102816082665643)) (node (lf 1540295949585891350) (lf 9150404811357684154414) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 8121147447) (lf 8707745999584586399782) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 927836092177694764) (lf 14161191059) (lf 14161191059)) (node (lf 8929061901273685835922) (lf 9150512885654113337368) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 876645) (lf 8855446063959214129210) (lf 876645) (lf 876645)) (node (lf 2105583) (lf 120958225186866) (lf 2105583) (lf 2105583))) (node (node (lf 12550643867) (lf 963883583041880142) (lf 12550643867) (lf 12550643867)) (node (lf 1728707) (lf 8855301932278463594524) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044840) (lf 90169080578056) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3244331))) (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (node (lf 8412490009117514285188) (lf 9297933711458680799248) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 102158438020455122562727954) (lf 8855220876281263800364) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1153054011731837160) (lf 8117315080136474017828) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 95118293049483) (lf 1116999920173121560) (lf 95118293049483) (lf 95118293049483)) (node (lf 24741897609229) (lf 8043537104443686584344) (lf 24741897609229) (lf 24741897609229)) (node (lf 12765696388745191309338) (lf 7822347324439237607470) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 141303956283625) (lf 134151828045866) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10268876947) (lf 927848737299611694) (lf 10268876947) (lf 10268876947)) (node (lf 100617260679318) (lf 6346436651858344083484) (lf 100617260679318) (lf 100617260679318)) (node (lf 1925283) (lf 8855392024062220468288) (lf 1925283) (lf 1925283)) (node (lf 17249050865) (lf 8707908145663846449220) (lf 17249050865) (lf 17249050865))) (node (node (lf 121506572230797) (lf 1080981571400237142) (lf 121506572230797) (lf 121506572230797)) (node (lf 13893165191) (lf 9150666010240467468316) (lf 13893165191) (lf 13893165191)) (node (lf 16712016041) (lf 127552476479496) (lf 16712016041) (lf 16712016041)) (lf 3227973))) (node (node (node (lf 9597689991) (lf 107214866432035) (lf 9597689991) (lf 9597689991)) (node (lf 127005875298439) (lf 9150404794865009737744) (lf 127005875298439) (lf 127005875298439)) (node (lf 51132995625029) (lf 9297996777246626889772) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315731) (lf 120957285662756) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301723147) (lf 963877533110681628) (lf 5301723147) (lf 5301723147)) (node (lf 129753983303820) (lf 7084333434206809341976) (lf 129753983303820) (lf 129753983303820)) (node (lf 68725718605909) (lf 7822284278442500816950) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980598971) (lf 111063828348996) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838675991) (lf 1116992774085738550) (lf 5838675991) (lf 5838675991)) (node (lf 3959840811) (lf 7600833263271384809500) (lf 3959840811) (lf 3959840811)) (node (lf 16443580645) (lf 9298276011418640646208) (lf 16443580645) (lf 16443580645)) (node (lf 3293449) (lf 134154512400466) (lf 3293449) (lf 3293449))) (node (node (lf 1319067) (lf 6198790635077291409424) (lf 1319067) (lf 1319067)) (node (lf 12175328519692063694914) (lf 9297942731852075089960) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15772246187) (lf 7748398199865981878284) (lf 15772246187) (lf 15772246187)) (lf 3277139))) (node (node (node (lf 10268778631) (lf 878307490117713936) (lf 10268778631) (lf 10268778631)) (node (lf 7046766601) (lf 8265096187314162008080) (lf 7046766601) (lf 7046766601)) (node (lf 134704470319301) (lf 9298113870836938735660) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662549) (lf 8707854084876131860516) (lf 16443662549) (lf 16443662549))) (node (node (lf 10035172900632860393480) (lf 954870334661230632) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1071952929991475342) (lf 7822257240352062128152) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 123709890928797) (lf 9150593966940080570422) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224719069) (lf 120960372670546) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1677893641) (lf 927847087293972544) (lf 1677893641) (lf 1677893641)) (node (lf 8389140509) (lf 7822239228152575868956) (lf 8389140509) (lf 8389140509)) (node (lf 16577798375) (lf 9150593983432754987092) (lf 16577798375) (lf 16577798375)) (lf 3359007)) (node (node (lf 6509830161) (lf 6420169578360718196752) (lf 6509830161) (lf 6509830161)) (node (lf 15906463885) (lf 7896071247040891846696) (lf 15906463885) (lf 15906463885)) (node (lf 139104396091621) (lf 7231862348601457147924) (lf 139104396091621) (lf 139104396091621)) (lf 3375457))))) (node (node (node (node (node (lf 155659) (lf 3539297) (lf 155659) (lf 155659)) (node (lf 15100813469) (lf 8264843985735028801552) (lf 15100813469) (lf 15100813469)) (node (lf 129757137682628) (lf 9298023796645367906344) (lf 129757137682628) (lf 129757137682628)) (node (lf 16175177901) (lf 93468420816916) (lf 16175177901) (lf 16175177901))) (node (node (lf 11342520453) (lf 981891930814890000) (lf 11342520453) (lf 11342520453)) (node (lf 92919873962120) (lf 9150548910053085855760) (lf 92919873962120) (lf 92919873962120)) (node (lf 134704470204565) (lf 9298140892434703007788) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712114405) (lf 97867675353126) (lf 16712114405) (lf 16712114405))) (node (node (lf 79724123619464) (lf 1116985077504344104) (lf 79724123619464) (lf 79724123619464)) (node (lf 92487031319406406267060242) (lf 7822284261949826400280) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 14832803997) (lf 7896071256936496496698) (lf 14832803997) (lf 14832803997)) (node (lf 1153060609606975708) (lf 1900648) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 720660063086346376) (lf 981890282822516800) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 17181450400) (lf 7600896313666168111132) (lf 17181450400) (lf 17181450400)) (node (lf 16577781959) (lf 9150666042126304673878) (lf 16577781959) (lf 16577781959)) (lf 3522847))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351717) (lf 6420241635954756255760) (lf 1351717) (lf 1351717)) (node (lf 1071970524325265550) (lf 8855446054063609479208) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040911055) (lf 9002902902068126203924) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624369291) (lf 878307490654584856) (lf 13624369291) (lf 13624369291)) (node (lf 129204227498123) (lf 8043483061248158040088) (lf 129204227498123) (lf 129204227498123)) (node (lf 135254360342726) (lf 8855274920576303972398) (lf 135254360342726) (lf 135254360342726)) (node (lf 16712130743) (lf 8707854085975643488294) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161436819) (lf 1008900880973791267) (lf 14161436819) (lf 14161436819)) (node (lf 11946721428) (lf 9298113859841822457880) (lf 11946721428) (lf 11946721428)) (node (lf 1892581) (lf 9298276008120105762874) (lf 1892581) (lf 1892581)) (node (lf 2105473) (lf 9002902928456405270596) (lf 2105473) (lf 2105473))) (node (node (lf 14698111115) (lf 1080977173353726030) (lf 14698111115) (lf 14698111115)) (node (lf 11953940565910645915652) (lf 8855364982673246896156) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16712016103) (lf 107761266884616) (lf 16712016103) (lf 16712016103)) (lf 3522863))) (node (node (node (lf 10000375941) (lf 3391869) (lf 10000375941) (lf 10000375941)) (node (lf 56628540203047) (lf 8264925050528321617936) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410819158163) (lf 7822239236948668891180) (lf 120410819158163) (lf 120410819158163)) (node (lf 140753663525096) (lf 7748398213060121411620) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 95118293082253) (lf 774708756574732316) (lf 95118293082253) (lf 95118293082253)) (node (lf 3020201997) (lf 6420241640352802766872) (lf 3020201997) (lf 3020201997)) (node (lf 138003542139035) (lf 8855446057362144362542) (lf 138003542139035) (lf 138003542139035)) (node (lf 140754200477928) (lf 129753781469226) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10537345173) (lf 1135014320159031342) (lf 10537345173) (lf 10537345173)) (node (lf 4362526761) (lf 7600815248872875294748) (lf 4362526761) (lf 4362526761)) (node (lf 7315726437) (lf 9150548936441364922432) (lf 7315726437) (lf 7315726437)) (node (lf 17249018049) (lf 127556637229126) (lf 17249018049) (lf 17249018049))) (node (node (lf 720662262378037388) (lf 1080987066810892384) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15637995717) (lf 7084324435803647606824) (lf 15637995717) (lf 15637995717)) (node (lf 7315742763) (lf 81373255860236) (lf 7315742763) (lf 7315742763)) (lf 3211591))) (node (node (node (lf 13355835527) (lf 734172510832263184) (lf 13355835527) (lf 13355835527)) (node (lf 8486322024707295297670) (lf 7822284257551779889168) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327135158293) (lf 8265006130714777223212) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867093) (lf 107763145932836) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892722831) (lf 1080971123422527516) (lf 13892722831) (lf 13892722831)) (node (lf 1360147563759878182) (lf 9297942723055982067736) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 68725987057693) (lf 9150449851752004452406) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846119099) (lf 129755526299716) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268893319) (lf 878307492936286266) (lf 10268893319) (lf 10268893319)) (node (lf 137451504287898) (lf 8855211860285916020764) (lf 137451504287898) (lf 137451504287898)) (node (lf 15906676901) (lf 8265123242996786741326) (lf 15906676901) (lf 15906676901)) (node (lf 3457297) (lf 129757942218856) (lf 3457297) (lf 3457297))) (node (node (lf 1237135) (lf 7084234350616960499728) (lf 1237135) (lf 1237135)) (node (lf 13893197963) (lf 8264961092519480180776) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930605) (lf 1146892) (lf 68727060930605) (lf 68727060930605)) (lf 3408215)))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 1204357) (lf 1204357)) (node (lf 12953329809) (lf 6346436645261274316816) (lf 12953329809) (lf 12953329809)) (node (lf 1062970471896088716) (lf 9150512894450206359592) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16980484269) (lf 111060607123476) (lf 16980484269) (lf 16980484269))) (node (node (lf 11342651529) (lf 1080971122617221136) (lf 11342651529) (lf 11342651529)) (node (lf 127554691580040) (lf 9150593946049359642640) (lf 127554691580040) (lf 127554691580040)) (node (lf 9003002017000365523092) (lf 9150666019036560490540) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549845) (lf 1359910) (lf 16980549845) (lf 16980549845))) (node (node (lf 1204243) (lf 783720904101576748) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 8855301930079440338968) (lf 12550824083) (lf 12550824083)) (node (lf 1585337444088905760) (lf 9150449853951027707962) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 1056891) (lf 129757136912476) (lf 1056891) (lf 1056891))) (node (node (lf 87971199090824) (lf 1080969474624847936) (lf 87971199090824) (lf 87971199090824)) (node (lf 565315) (lf 9150422815860589019164) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 9150666047623862812768) (lf 1908841) (lf 1908841)) (lf 3260709))) (node (node (node (lf 2483101701) (lf 3178869) (lf 2483101701) (lf 2483101701)) (node (lf 10773348921001831055364) (lf 7600833256674315042832) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7584096273) (lf 9298239969427482083368) (lf 7584096273) (lf 7584096273)) (node (lf 1974385) (lf 115458653700116) (lf 1974385) (lf 1974385))) (node (node (lf 15944059559941) (lf 963877532842246168) (lf 15944059559941) (lf 15944059559941)) (node (lf 6862972516324592599178) (lf 9297861658262689251352) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1108003719927611542) (lf 7822284274044454305838) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577781943) (lf 107763548586026) (lf 16577781943) (lf 16577781943))) (node (node (lf 46731190542357) (lf 1116987276527599660) (lf 46731190542357) (lf 46731190542357)) (node (lf 134152365310100) (lf 9298140881439586730008) (lf 134152365310100) (lf 134152365310100)) (node (lf 1876131) (lf 8265069192104676802624) (lf 1876131) (lf 1876131)) (node (lf 8658034801) (lf 8117513256112264724548) (lf 8658034801) (lf 8658034801))) (node (node (lf 1946329101) (lf 981901280086278228) (lf 1946329101) (lf 1946329101)) (node (lf 1613957) (lf 9150539909450900865052) (lf 1613957) (lf 1613957)) (node (lf 16175145189) (lf 120955406614536) (lf 16175145189) (lf 16175145189)) (lf 3277107))) (node (node (node (lf 13221666949) (lf 3359103) (lf 13221666949) (lf 13221666949)) (node (lf 96218610196615) (lf 6863008529720864587792) (lf 96218610196615) (lf 96218610196615)) (node (lf 133605092909203) (lf 9297978762848117375020) (lf 133605092909203) (lf 133605092909203)) (node (lf 7718199347) (lf 9002776810074652622884) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537246853) (lf 878301993364799516) (lf 10537246853) (lf 10537246853)) (node (lf 95119232770189) (lf 7600833261072361553944) (lf 95119232770189) (lf 95119232770189)) (node (lf 1126020867820241050) (lf 9298239972726016966702) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 8389615675) (lf 111062620389426) (lf 8389615675) (lf 8389615675))) (node (node (lf 14295441557) (lf 954870335600754742) (lf 14295441557) (lf 14295441557)) (node (lf 8120623145) (lf 8264898035527627112476) (lf 8120623145) (lf 8120623145)) (node (lf 7852630117) (lf 9150566950839874437184) (lf 7852630117) (lf 7852630117)) (node (lf 9482761497348356702400) (lf 115462277578826) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 990878240020267148) (lf 1135030264486920288) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15570878660) (lf 8264916056523206393896) (lf 15570878660) (lf 15570878660)) (node (lf 16846266603) (lf 7748371178268217606156) (lf 16846266603) (lf 16846266603)) (lf 3195211))) (node (node (node (lf 7305658333200028598407) (lf 819744752043212816) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112241189) (lf 8855301925681393827856) (lf 57727112241189) (lf 57727112241189)) (node (lf 64327135043605) (lf 8043708252224643252268) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936101522781798484) (lf 115459727441956) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13892706439) (lf 774711505823563816) (lf 13892706439) (lf 13892706439)) (node (lf 96218744414351) (lf 7822239225953552613400) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832853205) (lf 9298086854736732602422) (lf 14832853205) (lf 14832853205)) (node (lf 8389566557) (lf 129755660517446) (lf 8389566557) (lf 8389566557))) (node (node (lf 14429642899) (lf 963877535123947578) (lf 14429642899) (lf 14429642899)) (node (lf 4362559517) (lf 6862972507520915324956) (lf 4362559517) (lf 4362559517)) (node (lf 9003074085041038983332) (lf 9298239990318203011150) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3326229)) (node (node (lf 2214830097) (lf 8043465042451602014224) (lf 2214830097) (lf 2214830097)) (node (lf 129206509461643) (lf 7084387486198430908456) (lf 129206509461643) (lf 129206509461643)) (node (lf 13429788193594314358828) (lf 134149814779916) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3359067)))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 303139) (lf 7084306408210998558736) (lf 303139) (lf 303139)) (node (lf 7449731147) (lf 9150539916047970631720) (lf 7449731147) (lf 7449731147)) (node (lf 7584210991) (lf 129752305074196) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033517067) (lf 878287699444989976) (lf 5033517067) (lf 5033517067)) (node (lf 58827831894059) (lf 9298275985030361579536) (lf 58827831894059) (lf 58827831894059)) (node (lf 65426780905495) (lf 7822239238048180518958) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121147507) (lf 134151559610406) (lf 8121147507) (lf 8121147507))) (node (node (lf 10134659219) (lf 878304193461829676) (lf 10134659219) (lf 10134659219)) (node (lf 133603213631667) (lf 7896134288639582126104) (lf 133603213631667) (lf 133603213631667)) (node (lf 140752589652128) (lf 8265096210403906191418) (lf 140752589652128) (lf 140752589652128)) (node (lf 1720445434587955310) (lf 134156257230956) (lf 1720445434587955310) (lf 1720445434587955310))) (node (node (lf 6107389979) (lf 1135012670153392192) (lf 6107389979) (lf 6107389979)) (node (lf 1614019) (lf 7896071240443822080028) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860044900) (lf 76974940848136) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3211559))) (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (node (lf 15369314469) (lf 8264916043329066860560) (lf 15369314469) (lf 15369314469)) (node (lf 50033618231379) (lf 7084333445201925619756) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161132323242088) (lf 129752305074196) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 86321394720907) (lf 1080953530968047640) (lf 86321394720907) (lf 86321394720907)) (node (lf 8633913991695749628042) (lf 7084306412609045069848) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12765696388745191374922) (lf 8855301942174068244526) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 8121131113) (lf 120957688315946) (lf 8121131113) (lf 8121131113))) (node (node (lf 10182981046450943836164) (lf 837765199141748782) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 65424633159703) (lf 9150666008041444212760) (lf 65424633159703) (lf 65424633159703)) (node (lf 1892515) (lf 7896161332227578953792) (lf 1892515) (lf 1892515)) (node (lf 8657969217) (lf 129755526299716) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127537679366701088780) (lf 1135023667417153620) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12027736546106338197510) (lf 8855446047466539712540) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712081641) (lf 8117450172732132589576) (lf 16712081641) (lf 16712081641)) (lf 3547567))) (node (node (node (lf 2617319431) (lf 3473791) (lf 2617319431) (lf 2617319431)) (node (lf 100617059360903) (lf 7896026197850478526480) (lf 100617059360903) (lf 100617059360903)) (node (lf 8929206032956583854226) (lf 8264979109117012951084) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16443662515) (lf 111061680865316) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171471) (lf 878307490923020316) (lf 1171471) (lf 1171471)) (node (lf 95119165653132) (lf 9150359763266782461976) (lf 95119165653132) (lf 95119165653132)) (node (lf 53332555817045) (lf 8855274924974350483510) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599027) (lf 129754318340146) (lf 16980599027) (lf 16980599027))) (node (node (lf 7822122132367603810436) (lf 1008913531129298998) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120705049) (lf 6715389547731715719196) (lf 8120705049) (lf 8120705049)) (node (lf 7852564517) (lf 9298167925027583557696) (lf 7852564517) (lf 7852564517)) (node (lf 3285391) (lf 134153975529546) (lf 3285391) (lf 3285391))) (node (node (lf 221199) (lf 1135043456478969976) (lf 221199) (lf 221199)) (node (lf 15570878600) (lf 7822203205952626606120) (lf 15570878600) (lf 15570878600)) (node (lf 16040943787) (lf 91268860657676) (lf 16040943787) (lf 16040943787)) (lf 3211601))) (node (node (node (lf 9740061028098481635332) (lf 864770297587589136) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 2751766537) (lf 9150512881256066826256) (lf 2751766537) (lf 2751766537)) (node (lf 12544308438262509764628) (lf 8265096202707324796972) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16712114419) (lf 129753378816036) (lf 16712114419) (lf 16712114419))) (node (node (lf 1140973581) (lf 864783498371137576) (lf 1140973581) (lf 1140973581)) (node (lf 130853629149350) (lf 9150404799263056248856) (lf 130853629149350) (lf 130853629149350)) (node (lf 139103053766813) (lf 9298113876334496874550) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067245789) (lf 127556905664586) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 7896026202252887867526) (lf 1116999922454822970) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8389091357) (lf 8855220867485170778140) (lf 8389091357) (lf 8389091357)) (node (lf 7047274535) (lf 8855419056655101018196) (lf 7047274535) (lf 7047274535)) (lf 3375389)) (node (node (lf 4362346521) (lf 9297843639466133225488) (lf 4362346521) (lf 4362346521)) (node (lf 13624713357) (lf 9297996775047603634216) (lf 13624713357) (lf 13624713357)) (node (lf 16980484331) (lf 129751768203276) (lf 16980484331) (lf 16980484331)) (lf 3490139)))) (node (node (node (node (lf 1335435) (lf 3244397) (lf 1335435) (lf 1335435)) (node (lf 1351843) (lf 8264898028930557345808) (lf 1351843) (lf 1351843)) (node (lf 130855776895174) (lf 9298122875837170237480) (lf 130855776895174) (lf 130855776895174)) (node (lf 16175194319) (lf 107762072190996) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624254603) (lf 819744752580083736) (lf 13624254603) (lf 13624254603)) (node (lf 96218878664843) (lf 6715317487938654404632) (lf 96218878664843) (lf 96218878664843)) (node (lf 1540295949585793046) (lf 9297978763947629002798) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 7986667575) (lf 108862791794726) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 927848737165393964) (lf 12013723795) (lf 12013723795)) (node (lf 12013838485) (lf 9298086838244058185752) (lf 12013838485) (lf 12013838485)) (node (lf 942181) (lf 9150593969139103825978) (lf 942181) (lf 942181)) (node (lf 2056439) (lf 127555295051826) (lf 2056439) (lf 2056439))) (node (node (lf 14698127515) (lf 981897981551394894) (lf 14698127515) (lf 14698127515)) (node (lf 1613893) (lf 9150449837458353291292) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860028456) (lf 91268592222216) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3309867))) (node (node (node (lf 9463472261) (lf 3506553) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 6715398548333900709904) (lf 1368103) (lf 1368103)) (node (lf 120410953392339) (lf 9150368781461153497132) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153054011731837160) (lf 8707610890496253411364) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10537246859) (lf 1134996726496591896) (lf 10537246859) (lf 10537246859)) (node (lf 59926403964965) (lf 8264898033328603856920) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510733439179) (lf 8265096203806836424750) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410315284712) (lf 107763548586026) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 117108257235091) (lf 954870335063883822) (lf 117108257235091) (lf 117108257235091)) (node (lf 135252212596902) (lf 6420223628153316507676) (lf 135252212596902) (lf 135252212596902)) (node (lf 1990851) (lf 9150539929242110165056) (lf 1990851) (lf 1990851)) (node (lf 17249050849) (lf 7748542346939895201862) (lf 17249050849) (lf 17249050849))) (node (node (lf 88521223348365) (lf 1135024766928781398) (lf 88521223348365) (lf 88521223348365)) (node (lf 15503909063) (lf 9298239962830412316700) (lf 15503909063) (lf 15503909063)) (node (lf 9150666052579048063144) (lf 9003001974662858768392) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3260741))) (node (node (node (lf 10134560903) (lf 117660831105059) (lf 10134560903) (lf 10134560903)) (node (lf 6715398561535624495238) (lf 7084387473004291375120) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 64327672045651) (lf 7600923344060025405484) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315699) (lf 127554355527716) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301985295) (lf 981891931620196380) (lf 5301985295) (lf 5301985295)) (node (lf 1062944631225090188) (lf 7822203197156533583896) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 51133398294557) (lf 7896071254737473241142) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846315739) (lf 115461874925636) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838659603) (lf 1116999922186387510) (lf 5838659603) (lf 5838659603)) (node (lf 102816351084699) (lf 7822194192156302082076) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638241477) (lf 8265096221399022469198) (lf 15638241477) (lf 15638241477)) (node (lf 3326217) (lf 9003002015344788996178) (lf 3326217) (lf 3326217))) (node (node (lf 1319063) (lf 6346364587667236257808) (lf 1319063) (lf 1319063)) (node (lf 12175328513094792527882) (lf 6863008542915004121128) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9224444023324234301610) (lf 8117333081340843999244) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342675))) (node (node (node (lf 11342520455) (lf 927831143100301328) (lf 11342520455) (lf 11342520455)) (node (lf 92919941079177) (lf 8855391997673941401616) (lf 92919941079177) (lf 92919941079177)) (node (lf 117112149942421) (lf 8265105209906579554348) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104933028069) (lf 8707908128071660404772) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 79724190736521) (lf 963877533915988008) (lf 79724190736521) (lf 79724190736521)) (node (lf 11289668611578869858322) (lf 8855274908481676066840) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16980386013) (lf 9150666024534118629430) (lf 16980386013) (lf 16980386013)) (node (lf 141304224653533) (lf 127557442535506) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10330320810210796666888) (lf 927848738507571264) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8388976669) (lf 8264961085922410414108) (lf 8388976669) (lf 8388976669)) (node (lf 15638257863) (lf 9298167936022699835476) (lf 15638257863) (lf 15638257863)) (lf 3408159)) (node (node (lf 6510092321) (lf 6862891436130552741904) (lf 6510092321) (lf 6510092321)) (node (lf 15906611397) (lf 8043645199630836695080) (lf 15906611397) (lf 15906611397)) (node (lf 16175177957) (lf 90169885884436) (lf 16175177957) (lf 16175177957)) (lf 3408225))))))
set_option maxRecDepth 524288 in
private def p39034 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe7422c4453873a114a12fc22104bd0c76112831c856f088c15b43c587320f1222bc39d08ad415e1cc909ea0ab159c82b50278446409a2a1c54320a942e61029006a16f18843224773907a1dca85ac25f04ca161417c50b39f1609942c083d4a1630bd407680e501211dfe3bf81da84c7149c2b086c904c504de09b876f8ede0e9a3f5c8050fd542be14e8362a15b082408550ab833a071a854c66d074e429e3e08834a14b1db441a50a380ca426c7f550a1841a0632364c0610d91427e036858b0789427611286dd0dae0c7284dc0ed01d2009a1d3c38f074d4266009852d0479425e29a801b1fd54256353909382d20d02848c7390a1d423e70981af1bd13de60d28f78a11b41f431e508ba116119c2318e1ea11738bc2378f2c88ab0e7422a508981ca191a843c16b20c942163989083086e1fbc3f8885110921ff43f3850f03a612723bdc7b70ef5420e0cb86d5210310dc25d507f8dba0d9283ec61d0c36151283dc169067941e639890778a1e1ae4400883b907a20ea575c1f309ca143a559caeb20ee2adc1a58ab2a0ef0d5c1a88be095d70d641a7835515d541d683a889906ae23e283ac35906aa229a839cd3d1a8a10dc6a650718b0216fa837c06120db01040484fdf8a8a16fc7f78fde9b7315b46dc506b8e361c7c3814af7871e00ec09a876f074d1156330845495872bdc561503ba0762e7c5c7836d16d141a60cd80bd038d419e39e86050e09419635683bf0959418e35684aca0c33ba470c84651e05417e106818888ab049c22a505d921226541a988bca0b7065421b84b8a0b30e6c2ee8544a07740ec635836f18b5415e02482d50479415629a801b04c92fae021806101211456106851495ef2bdc1a9834917d52bde602834d19cd2b0e57b8ac3068e2c42829d03d0402078c0e55051823a115a827c01300360242826d0412085412e02081572093005c04850479cde11747335045834a0da2821c06104c941062c485850e4940fe14e836486070874181503d8402061281dc37306f2343a81cc39d023a115281bc6dd06cd3f7e39e8fdea06b0e7422a475d8ff61d72819c209031940c647d88a906a625fa795cef1082a3be2793cf27082a3caa817c2210b0209821c3c20b070d40b606c82eaa0571b741b45029833a0732813c5dd01520ad2812c203018e0422811c205070537b66ec82c31bd940862a5859aa03f0bdc80ec6290c4a15121d1c38f0745406e3a48518a0331c7c38c86c6a02f05ac25547598726172c3ac9012a02b07740f18186a027086c04b829a875315441d447c18ff61f02808c1dd03c606323b6c7fb0ed936fe1ac866c8edf1f0c3da876e9b73014411e4db79b7236fc2318db6a01f14c429986e89f17162c7c5474d8e9a145a806c7410e11402e30b80d905d140260728108a00f1d041c45005841e0e227e5c0931f95204e2a78812a007154c2e3821b01263ee414c8f970f111ea6086876883a33fbc39d8724831f1d340e8410d90821ea2083c10d03c2041a0c5c18b03be063a800c12708b11d6e3ad87ba9fff158411e4ffd80620e927fdc39900ce03c41e24319804e3e4418c83409ff315847fbc2cf1feb012411e47a190a21e823bcc8490ef13fce1058ff182d606327f7c6d90dae15127f6c0e5021508f610f823c9fd708841314f8b84423e2a27bc6db09ee1c227f4c19509793f9e30b824105d51e7e078879e900720144014fe5808e20440134fe382d2082c0c64fe18dca3f7e30d87249fbb169c35f4fdb8d021c1a0e8c2130715073e0e781dd03a13f262928fc90bd93f662a6822e9faf029429b85350a620adc0d080269fab1e2c3adc8430eb53f4e31086428d9301b41ea46c58d921c6c3624fd1903e1e327e7c7e510a21dc27e6c27b04593f2e01580fb01653f2640d884110113ee610b80351f713f1e31a8fc58b8a17a27e1c5c7058a17a27e0c20103113efe06a81b9037e07a27dec3a50bda3eee3de881f906e207a7dac6ed0cdd1e6e7da879a8eaf1d5c419866e9f730b2c1184fb78d6205d41a047cd8f9a3ed642087b89f67060c0c081e89f63155401d846f07513ebe2338113026d3eb6358817509553eae0f981db0a1e1df442887fc8ed7209c3b547618f9a21043b04fa98d761af43924fa78c3e190a7d2c1e103be0bec7d1c72306853e862e9854500420ad2323c62105f517be36d84ce8bd7027406a451d8bde14742f546418c821c743234f9f8b8a17b27cec6e506c93e6e2a2862d0ca61c92290c5210b31204608c811703d11e5640887948f3f18ac211470d8c56109a385c2c31c95001638587190e19000600280010f3d1e663cc87cb8ff61f2a3e2c8410f991d4e3a987c49f331f14408c84110213e5e420879a8f8f1f1c3e748138dda17b23eec16b03d11f4e3ab87dc8eab1d5440947af8eae1eba3e3c7550f8d1e7e2e283de8eb30f7c3ac879e8f2f210c3cb47598eb21f4a7cac8410f291eb63d6879d906e1e723b3c82b0ecd3e4e0b78173004d3e460b8816d004d3e3e0b38165004d3e36321855b0c893e2e03682649f130f8c2114f87840a0e227c2c0b101f93e0e6ec82cb1d753e060ef81e303993dfe100816903193df60dd81c103d13dee0f081e5039908b610b822c9ef31c6415183689eef1c647bac19d06cd3dce76b86351da93dc6032806903d13dbe16682c31bb13db616182c91c85) (ReplayFast.packedGroup 6 0x396c8f1c2791e0d47860ba84aea3bf136455751dd8332071a090c125024207a28edc20709fa144a8ecc19d03d145a6077861f22d1475e0ce8368a3ab067c1f484d09b1f1c6437086e51f1a15126b6cd6308562a026b4c0c9020d29de53b8d8f152610ac6b64a7794ee10bc2168d6894ef2a3c2148a76a3a718ac0788424a393472464751d18336435e07590d6a39f033c0a881cea39b0f241e38290a39702748e251c9991610bc51d51c7811a042a8e2c5d3056543be36a90eea387142438451c181a646fe11982e0a37b067481b50fd8162372a874d19f035243f41b4468b8756141436d83e321b61a2c265840703ca11142fb90e9084146ee076825705f546e609f814d004d46de01f80d4a36b015c12551b3888e122a8d3c62b234d46c60699028a35f05d425651ad82d612b28d5d09b05f546a61ce839b0999469e07882faa34b0a5480551a3833a072a8d0c79f204e42ea8cfc3eb034e13428cec4f90a2546661f19198a337058c34f8ffca3331c6438e919789a2079421151958716464e38d871d2309464602385eaa31f011c06a518d853e0be28c5c16b1f4146260ca84baa30f07942685183849a0bdc17a87232305461612682fb2307079c1a15181887e3eb285dc0f1217545fe2bb859b22fb1d543dd4105839e3dec0e6917d020944be103912ea2fb010403c9154a2f71b941528368a2f301048268026a2ef4134048517583ca042a86dc6db21b545ce3028642a2e30ef4210516fa05e3e2c1eb516d82d20622276c19f09da073287ec2b3055e177487e516b8fd220028b4c3bd0849459e09781b6a2cb08040e651638fe21ffa25ec7590979458688a83a695671d24559515f8e7a18147e95133a26a0a741c481dd03c244ca8aec72121fd456e0f08388a2b3095c18a8026a2af1d2c80251558332066c0135153834207a28a8c20f200d453e0cf81cca29b0674815514b8e361c7c38448258ec620928a4c6a90e49451e37083670cb7196c3925145840a450e3a58388a2831864174513f8b3644f63aa878aa2771c7417d51398dca0da2004c0090f1208c289bc741070d44d614e87190e3a0da40f290fea26743fc898c72106d144be3a48516a25b174c158512b8e924212894c74b0c89449e0a2813b004d449639e90c6a24716ec890c3ab07b1447e06490f48a071cfc281511d8eaa207288dc73f09fe430288cc2f505f6189415a50d989fe1cfc86c51178ab200f41d0822f222b1e4c3e1511383ce0612888c2a10bbd443e7c88342a21b1b9c26940c3818602e4013510b8d3e058c24f51098c0e1902883c2090205440e3709102a20b038c085510383420c6c1b5510181ca43fe14e82f8a1fb06a426850fb8ef21dfa87cc60721ef16ec32050f5811a041a879c0e7021543c61d583d0a1df065c25e50ed82d20d0a875c08b215943a61dd8544a1cf01847f550e58b023faa281c2070a06145a871c4ff0a2d43860cf84d0a1bf079408250dd832a138436684bca1b70f8c26850d98426145a865c0c90406432a86bc3e7015543561f1879ea1a703240845085840e4212868c1a90dce1342867c3b9084143361dc84250e4612b23bac17f0eea1fe2865c0e70211432607282f88d1718243458702a18f180c7d350c581ca42f2861d0a70ce143061088516a17f06543669080a17b188417c50bb8c560be285ac61905d5418684590608fa71f4c3df50b38d9a12ea854c1e70319428e13a8e5ea13f083428c50858a02145a83ac3a50f821e0a82ec8090ff9413602e805f03d1400e2ad85be9ffb076c4064fdd8c3e10927edc03f01aa3f6600a80909f9715548544fbf8ab641c27dec61f0c793e861dc84ac9f0b394c2aa8e6295871cb4273850e9567181c7e9485b8c420bda42cc0471f7d0e3e1c78fbc90af088485a4855844242ca131c22104c5214e34d908490a3088482648498442428a423c7310a1d210e1118fa0908307bc7c24759812e1d6241ed07520b920de5598ac287530e3c1d4482b8596400a402c38f1ff91fee1628fca8fef1d2c32147b7842e3f621efc6a31fb90bfe39d8fda8537087417f4229842e08a210dc21b05350a6610d8298849708641254249843209221c9c39307bd08be10b822e8457085c1154231842e08c2183c21d060d0c1610e83048603087418043a5871e0e921d0c38f07410ede1c883b68efb1edc3be47a78f6e1e9a3bac7b70ee9076e40281da8f6b20143fb47938f6a1e4a3b1c7b50ec51d7e3da875e8f671ed43d947d98ff61f62414c82b10511f5641587d48f4b20ac3d247e3907a1f8a3f4c83d0fd120ce42488468fe321243f847e190921f82404c851101110f6428843c8fdf21443f747e590a21f92413c82710651f4641b87d08faf210c3eb478590821e12004c84100111c5e42b8716909f216c38b480f90a61c5a406c8590e2d202e42a87169013213c38b4525901a14923c3c80b0a491e1640485248f07203c29241db8f0a076a3c0c78303b51df63c381da8ea31e040ed443d8efa076a004c75100110f861c983e087bb0e4c1ee4395872a10f2848c1ff21212fae13f8beaa0870884821505984464162828c39d20a1404e2e59012a00319848004fb1871e3ec27dcc5531f710abe11182ae8567088c15942b184460ac21f8c39b07e111461ce845084cb0884132426184420982133c22104cd0ad611182b488b3)) (q (ReplayFast.packedGroup 6 0x48b2874c6e721d1098e2b68262a5cf15ec97348af83e622ba116c03504594c2e01c822e874f00dc1d352698a8e49a2984c5511f3d3f1e2a38fc6a3db136c8f650bf89be42fa82dc4df20b54b960b892e49f9b00bc7e6465f8d52197a8eac4f523a913b610384eca1b713cc86d5307841a3fc2978c04325e1472e16991caa44b1204912530583ba07940845303a6064c144bc836f11d54c161b8837d11a14c0e4b2899706ee2352980c54b100945862ac846b22c14bfe88c82aea5fb150429f8f93004e0f0425641058406041297dc3e701d610828d7c6b1235d4be62bd857d0e494bde1438561051d4bd604e809905f14bce3208403020d4bc61428ffea5df067c26752ed840e144a975c6df033e112c27a84cea5d317541f852e78b9a156c2a2406780ce07a2972c253068547de13e91f6a5c7037c30c8418a5c336b407d8de6915f136c28748ad915a22bc2a252df83e207ec0fb89daa5bb139471952db8c46151296cc4eb07c6466428b81dd03c213443908422a5af195c34952d5813a0ad2969c71d0e421c0a968c73b0d7d4b3e3a38386a59b1b74184836703c60cf2965c6890d894b261a5834916654b1e32a8458a53f4a7c5d54d619ac235ec2158a7ea4b700b492d52bf84f24afa962c3ab09192cd60d986ef16694b0e04e82b2a583100c1e752bf8a9a48ca95ed28b079d4aee20a92b0a5731bac2854fcd8a9a3f3295bc5d305694ad62e98610a50712cc94152b38d7220ec40552b180b615e41db4faf8a12072a59ac64b166a3eba957c7d11f691d463f48750a55b15441d047578eae1efa953d2a702694aae29c8458871f15441c752a9815217741f852a78ed61efc1d150a5802a035259ad0a50cdd2cbe1a08343061a2cae12a8544954f2a9c59a8b2b09ce2cba59ac4db09c22cd28a0c0df22814a96301863ea54704742295001873a4002950c5d108114a7e5d884d917514a7637381a906d14a6e1be837715f549de2a89276a3bf088410f8288954f2a9c8ef8aa8a5331d0c363517da2fa166286fc1dd21bd4a5e36d84ca816702540595295833e134a7dac0950b8a0e4a3b6cfb5035e20d43b68faea52715d42cd52918e3e1c6c947c68d0e094a3605380a906d1478635891e0a5170f1403183d8a5130a8c0d283628fa71f4c1d35287821a1e22941c115250508c62ac803d04614a162ac9161807a4582941c64f07294946928880c800f001c18252818ab200f41d2527f8b8e17b262ec37d18b949f62f082d8a4f714a493cc5390d251ea6088803b026a1ea418145238a460c0a922c303248a1ec2939d273104617b293bc3a71f7617a2919c03d246549d61bb8cd2a4e71f047d852718b8e17b41bb90129f6b119c3258fb495b70d2c1ab8adaa4df1adc336422d859608b2936c8190f2608aa935c22b1fa33f442f452698aea18d42cc47538ea60eda3f6c77d0fda47f2933c0970b9610541c9526587ee0f4a3e3c7c70725498e32a9034a4630b8416b85d3056d4086918822c8f771f2c3c1475f84fa00c43e187bb0ebe1d5403b8351204149861a883571885497e1a38cf4a45b00f4916822ea4bb195408e8481206948b63c587552459495692a822ea4b701640be8076a4b3027415b52578a62099a92ac7910f822012929c5dd01520ada89fc5cb07251ede2a6913f0f6d494606f81daa49f278c1a589e6a49b162c0368266a49716dc35f52498aa608c47e88f9ea487156401e9242a2c345841185247812e172c1f052458f820e9a921d2310461490664a835115b948fe32a8692a47b049c330831ca4771eb418252399ab20d4467247a78f4e213a91bc7a50f0148d66358349189936fe3268111246a0c0c3d8810d0eda20bc6df8134a46b0d341a78135214a19b2919c22f24631e443e083a4a45f0274157522d8aea4082915c08f031948a6118866d104e1e3a913c64d0cd9489632a9050a447018412f52218d9e202288ac03d07424454116521f8446088417b465f889e12ba32dc65f0cb54636013909b231908a601c8228a43b1d24860521b85f20bec15082510a893fa67f484f91a15486638e8518a42b084480d507783c2108a7f4c507170a1a2424184d50cca14142778d111fd2297c83b842f1a1941de2838b850a0a34441bf8c510c0e19f44b389650d2241f433284d5090611e434484ef1fd2297c68481951a1e486465080d90e6207cc32086430b1e1c6c90d8afb242a41da90dc7311f5605640ae84ab1a0d48662838b850a0a34441bf8c510cca1354241868909de19f43488fe914be48641fd879f0856340a90cc60712ca259c16e82a1053e1514320840b0afe474c1f84fe99a12343c39881f30a1e0dfc62880cb0d9a343c39887fd0ffe1fbc4198fe90de60f6c2f0840aa42f1c6c391863ea42b1a5434d90171a0d484e05180990815484606482030399483e1058382a41b00bc13b855700ee3f567ea822ea417015c01880770eb60e8a904c1a90dce133a903c7450d85481607080e3004d480e10690e38e7e438a3a6c2130e9948061e185a7079d47fe1088518a3fb057434d849ca3f710a456751f989ce30628fbc2771cbd47d63a3838aa3e7083c1c151f19f22009c1858340a3df0c3c1b34fe5813a088c7f251ed89c2137c6bf51eb88f2134a6e3c1b3036a371a5b5d1e9190e136c5b551e989b2139c5b151e79cb63c241658de6a3cb) (q (ReplayFast.packedGroup 6 0x51ae390871d0e0a4a3c33d901ca7874b2467e4b0196020d2466c48bda8d622f25c7d3c306e20df45c753c397820dbc69353a9a7524f0a9cbc191272d52a64ff8a72a94f023c14754a583c6079c0558f8ea8a3175c15b9451014207a2a51c08f050d511e3039446a943088c10f82d68497016c125549f82a6073aa4ec15327b9526e34d8ffc93ff27fc500837714bd4196832854493ff0dc41be89fea93307dc0f68a00a92f13645cc5495864e0ca433e8156a927023ca2254918b9a523e3058544906720cc379548d8e42419c302928f20f9522e0938456a913051c81e5487828e0cc2a42c7210e4650ae184942b06cd4d6e9ad8518a0431564810524fa90a493c1ab835114a1521653889f506922972a41c4f9080d52060ee8516a8ff100c1e84a578d36295aa3ec4ef08b21232a3dc11d091151e603683d6a8ef0ef4037547583be0d0aa39c141038d51c6551834b153d51be57d834b15d151b6a08834b114151ae4ca834912bd25764c9834912b951a61849288a8cf19ec1868328a8cb09fc1a15451814a5142a31c5370a7a18b29f5c39927d551865cd8d0b06ee355aa2fc11d02ad51762c183c4a7d70e6c9f5945b81ce1082a2cc7310e66354aa2bc55126794dc657a834b161d48e69b89238a8ab07fc0f981f91545514e97291f0a8a3175c15b410383be040aa27cd5b173a0ddc686544d9742136c6a850678cf6419aa25d2e506314eae93093aaa7df077c9f74e9f8aee3a7aa24cb0d03da2e6aa14c6572851511e111821f05b551161198290a887032c083544185ba0d9c15b4cf98d3a33e29f5c53527d550fe390871d286950f604d809903d150ee02580d4a873175c1595437814a07a2a1ad04104cd06167c78185004d50ce9ec8544a86308040a390530396020c03d81990336009c10f8225064d50be0b18faaa85b0c2481b942b83c60d02a14d19509194d061ce9340a84f00341595425803a055a8bac1dd22e9508e27784caa7eb077c9fa53d3886e4f4a993d327115d471e07391c69f57136c0ca8faaa8430e7490489c4a83f077c1a0541d8bae0ac2a0dc01501da4462a0cc0490bd5505e33d94158e421c7438284050e0d504e1888f74a823229c1a8894aa81f18943148723073a465480e822106895036083940b88060f62a04c3ff2579501e18693f8a80b023c9f85403880619020c2c13d03095006110821f050d4ffe29985390c594ff60ef84aaa5a7142496953fb9fea08f40218106a5a7180c96953f986820cfc0b88feaa61f0d949878366a7ef069415953f583ce04229f9c6030c814fc60a7818aa7df079c08553ed88fa0f529f5c53b0c59470e390871d23854fa61d58490a7cf0ee425353e5888a0f8c26553e38b9a18429f0c19d27bf0c241b353dd8a0e073a9edc08d051d4f661108225067d4f5e2eb92c2a7ab1c8438e8704a7a747f423987e10fcd4f461da839f07a94f3e85f86cd279b1fc440753cb8af616fa96dc62725b54f2638e87230b7a1afa9e3c31106cd4f165b3837d19214f0e9308544a78319dc90353bd849a4ef29dfc04702ad4ef6186833ea7770ffc1ec53b98e3a1c8c33b86c0a4c30e741cc84a6a46b498491a5195844a0e7433085449f4b46541268fa4a76f1c7439193b58b7a1b1a44ec89b113a1512496c929125a15129d9c30d06814ec627584caa75f0c3484953ad862e0d9a98ec22304424c729d5cf9309594ea62209016a74f11047d653a58d1e1c1a9c9d39319754e8e106901aa743023c148539f83e628029cec4f309a14e6e2b283d8a733022c0835397886a134a9cac0a105654e4e65c8667195d4e461be8b64a71f16bc9c5538d8fc611ca109c21320354e2e2ff8640a7130c247db538782ea0d129c2c16309394e0e9959118a7031c7439186bea6ff322c1a88c48a6fb10bc2148a2ea6f707e40fa8a1ea6f3018c21050d38406434a9bbc72d09c6143a9bac4eb0a214dce21b849ca6e30d5c1a48cfea6df13e4288536d849a0a229b5c309206d4da60f18344a6cf134426581a320694d9634d849e82ef20440bb5363818a3e421d8c69107614d8609181e8a6bf06a40d08456a6bb05d41a15021807a40826d1c02f007a368a9adc1df09594d662148bce9fab080c08440759faa01d29abc42d17913fee82b8ffb05e94d56054840aa6a7360469e834b19e54d461a78ce4a69f300c1a58be8a69b02ec8f84a19944228649a5c429143d4d2611b8290a68f0d64587534580d209929a1cac118060d245f443b1876215ba9a0c443004d4cfe0368feaa67b015c98f532b81d24caa99dcd310856354a99cc69d02b63ff299bc06100be0d12852c00b21494cd67c583d0a66700c41c7533186962b22997c71d0e461a1c2d986c0a48b19340889244a65b171c1c7532b813a0bd2994c5070921040e0f381029ed71adc7b553278daa4172992c01d01a94c8e0a78330a6430934876531f80624c7a639c42b18e54c7e03a875b8eb6201298ec0e505e94c6e40b87c126014c66178862ca62f080c0e35315985e0dec601517da2fa0e92989cc0706fe2d12988cbd5167a0df45e3530f814a0aca97ec9fb14560ddc51e528f8e421c74947526b8aa649aa8c6d21f2319486e80e921a9b1f1c846c75159844a456218cc53f063149be35492fc8a9315249374b3588c22cd2986c03707491db62a7876ca22b156488a522d8a96) (ReplayFast.packedGroup 6 0x34c0e746bf8e321c7c35f550f8d060012a86c7210e32190aa85c20d02731d1428c41338b721d0c32240038272000c0994b4386e22d0a8f7c0a924a647bc01354e386a60d1c57954c19726340c1bb8d34a8c32d14603837717dd2efe1b88bbe9a433484a30549985e23752a35c7350e5a356aa2ccb9b1aae13846a55433984230ac2708b4e969b13945a65413857a3ae23b6c0330ed9214e26b8852a08b0a8c82253198bae4c62a07c55929c5428e0e290a2a80f07d4a4c50678e5e516236bc6d720cd4ef63a08384a7671aac9d953af8d564ef2116c55304594d763a291fea69b1aac9d7533f8dc2504a947c6b126b949c62c5933e8cbf05bc32f51d58dc64752484c2c324e117b61a58be2858b4544a3585ed0e421c74391808b298250cc162839712121c246ea84012a1940269fa83429fbf0d4c1aa8b249edb09e46e842c5a8d653042f69151011620dca1980790e464d347b682c5067e0d040ef90089edb1c8ca3594c10bda4544045883727b220f4a1980791eda15ec7ef9433251d3db63918f6d2a164d747db8fad02ea537c186940ea69b4544a35808b298217b403c8081107a1c8c41b93d926993f7e9e58fdf0c42501aa85c72327b20f3c7b68583251618aca0392daa8c70e6ca594fbb9f760e82a19c60f0c0617b4a3594c122a2518c346867b2796542c2e6808b0e4650cc201950da7ea5352a19c723079e0e642c19433106d542ea3594c100f2022c8a885ed0442537c41e901ca8c717b4a3595090102022c390871d06521c1c198811b0a12518a71ec27304f238f2a84c0431bed541e20082e0aa0b26f44e184371365372616682c305923722a45c3b9235d391e7d6830d2915378e72d8f0704de3a3a6eecd3b172a136c69c4dd580c2537a3e5c7cb1069373e6ed8ddd1c8e0b046e784631ba9377616382bb1bba118c6f152338ab248ca9acd35917a139166518caf06de2dca6edce4505760b1c6ed5009a012537a861c555007611bc86155039bd609bc6eb4df78ace08f215fc2bf1bed54061aa8b32a9ff0d2c5f254f1a9e20d1c1aa8cfc8b0b161413054fd99c60d3458654fb8bae0b72a7cc30920fd4c662c293189bc30b1c6f054f7978e2f4ca7ac34b178553ce5e38ab106ae2f4aa38c56127950b16390871d06421c1215fc2bf1c920b146e85359a6b22f226fbcec71bee0af473b4b8b971651c2a78cd55069e338aa77cc0117ce0d2c61454ed83fe07cc5a254eb84f2396a89fc097227d393ea088c689c8b39141608dcc98ab31845af836f18a9391e7278e4508c6391aa35d46b020d2d3626b8b4ca187430c1d254e58446087c16c54cd8b6e4fcaa35d46b29ca19042db85ed27de454439194cd068640cc41b54e986aa0d3c62154e784ee367aa66c5ed28d653943108221212e5332a72c60328d5537619894c3065151ae390871d29ba51ac2008708a9af155c78b546b8e3a5374a6b85ed0e421c1434193cb07b1242698e946a91f32424479834b11f1538e2a8854b1cfd53862a685530ab23cf2a6fc5851fd55376a6b85ed08060f642bd85bf0d065052a6dc26f0f6d3e167c285570ab23ba2a6cc60b251d535e304928ea9ab0d0c41b54d19e1611bc70850a3808e11eca2f426d84da36c4a688d9a84db09b48518e3884db09ec1368e92a9a736c413c8d9aa9a309ec1378d9e904f209c3e6c64b0cdd0e4e3e68392a99f36b4747826d1cb509d66d68f0704ea3a3aa65c68d29955336390871d0e0a4a3ca65c67b20f9531e9a78c2ca8af1a0c96845ed811a17b40834f8386962bb215fc2bf1f054cf62a38e748bdb023438e933d0e421c2499e878d0176515ca6382690dd610041fd83d905023bcc7848ee11cb617142a885eca98f0bc4a1c5457a67a52b499e826901ea10046d68f091d1e515c77054c18e3a1c8ca604e8b82fa37fa03ac02f00e9368e7c7818c8f1b032c8df405980b2015c74545ed8bda08bc11582bf1b4517b63c8878d0f82207c94085ed057e3abaa5ac661291508be2a9822e899313242035471a8e22e6a7b6c68d0add3aee7b68ebb057639827b7c2c11ede3aeaa0bd4b5282d52f691a8acca95b1c8438e8708a8e3342c1b98c66a8ab087c11a8026a8930d4466d5331a46a4cc456b53c3a78652b2a0bd4552891114e0908452a82352f45b3836d17194f0e1ab9470a5934b249e1835715e522f6a0888bca45b3bac7838ee1245a396a99ed33d263a18240468107296e505c80e54638a0a4fae0ab8330a67b180c04693eb020e100c99e93ff28c64b9c1ec533d811a041c30193eb0c124cf410f94c6a67b1c8c2e6860327d6182404693ef165e041c1fe80e708420ef4a1f840304d203d499e54c98d1e1222a63d41725b54cf672d8e8f1dc236b42ac933c99f31a6c67c546d9dc2408472d4def9bd61adc6f75411a8da0d5ca0854c59e0e1adc78554c38236055a96ec12f25b925760f691669177257445d489f86ae0d2c44f54bb8fd2126a5c5d4bb17160db45b254c18d061b0aa5fc3e3084152f61bc836f18b152ee1bc836f18ad4d8e05d9362965f4f645974b2ba7b205d49ae93b316554fde83f93f7206d52e634d8498a96f0e641cb83d0a96b51540fb81f115513486690837106fa2e2a690cd2106de2eeaa59c0cb081552c6093848ca95f1b340ca84e1097552b65c18349155952ae14e82d8a92318a4a35867b2921)))) (q (q (ReplayFast.packedGroup 6 0x59b615982af0bb60d9ab35c2cf056559a62c386a50789599e19286c4accb0a7c16e5663a3e60242b24c743204958b62e99648a74f14e4b1643bf87320efc9d38544acc34b5c193565f808608cc048444f87320efc0b7844eacbb09fc11e444f8956113c2a2547da8fa1242b2dc0cb1fe94ff638d93fcacb31954ac15657942e0d2c509565598020d2c5f356538ac64b5ab28c2e1013a0b62b27c2cf258559361719270960f431c583564b8e361c8c322421b8c0a0b62003c35d000e086ab24d2b70562028417d43ef87de108ab23d2f52a6159169388f8b21763edc82b4137807611ac09b4b1b88562c6ab21d35d2a160242b20c61f28b958fe7b3963d8dda3da2b1dc6ed265958e607282faac6f039cac656358ba60b4c96a53458e8616dc85b4f6f82d24d123b7c76f000537b67b78deca70f1ac49c35633897e52d2b18c3b92b1558be15286e506d558b6150901eabbf577c82b562b8ad608f2b14c5ad2aa9589e132902f00ca0be2b12c24d05f5588e9a69095064e0cac2b58692a45708340b4922aac431a9c876561f86124252a0ec2af01d65072b0ec0e521a5586e3a4921d080a190ab0cc73d0b7618fab0bc567052113360d184470999129625283c4ac2b0fdca2d5613a4722cda47dc97f11f60d544d45577808255dab07c15b0ef958360f1836688ef143c23b87e10ffd582e355830d068950be3a38384a1b31cc4a1750c7a0462a94b068ad12c1647cc4f590c7164610bc86c50c78e82583c8638b14ac1f47cc4f5842b21b34364590560dac1a47cc4f5961316461d2c3038fa72c1d584e8f9842f13d558463a58384ac1f10ac58a53c78dc24f1ab06c18f1641582e1bf8b26ac1354848015607811a510ab02c585205e1912b01c42f164158062848004abff0abca1bc0a1286d57f6326835d060157ee34186c4abf31a9c3634303822a0c0a943c115250e0c0aafbc54d045557d63918dd5068557ce2d485b30a8957c638f836682ef05dc0f455ef881254e420855edab5a0ca2940d281297957ae93084ab03d2047490255e98a9615547b4534786aa4d1aaf3cb3706a63562af2c5310a5216fa7a0cf411e49578e29a852d0b7d578629b852f0b7d54be111952eabbf3eb47c555dda35e49c494755db8e92188439255d98b724a62aebc16d26c257563538340aba70c2c19e55d18e420d9aad1d155038d4cc6047818aa52700cc0d780b49fa3154c7e8822ca5030e0499841f783ee07ec4f850a78d06568a2a4c3a1214e15227e6c04d1ffd3d2e1688df687270e4c94043a788c60e9c85387cc9e833d2c2318f4084f7153413d8fcd227a4a4aae7c4dd2105462626f9188ab9b077c1c547118e221c3c21b849d0976572e3f887e68d0b1a1433a8544a04b41f432240c7818e4092ae4c65508fa1a4aae3c16b20bd57163a29374ab4b069cad2557d807e55f2ae1c6a50e8e1b1aae0c32106cd56fe27c956e9c8f391c7db55bd8422144a578d5bd06ae0d2c57855bd96160d4467055918772564220ec41f083a108aac8d591084956ee1f183b9230d56e61f19196ab6f0eec8c355b587c6101aad8c1a9221a1154ad855b3835256c637383669f431a947d055af83c21462ad6c52f0a821a4aad5c55d0d2556a61dc84a6ab2b0e6caca55838736158cac14fb58e3a1c6c7da55a78772462c391841eab4b068c01355a38e761b0aad0c4ef0911508e1f49422883b079420e84d2894f12a425381e70e461092acfc1390d4a4ff2acec73f09fe144227dc73f09f5566e38d936eab330eec3138424ab2f0104a2f559587ca1512ac9c41f08421c8cac8c1e7095d461e20f84210e42461a886c1a92219563e27984ca8dbf1b7c3718544ab1b187c211558b81ce1092ac4c0110046055aa12c00d2849561e2be86a90a89561602480d4ab0717442a247d7816e3f523e7c7d70f9d560600b8156aaff018c1e7505188f64142abec09f004d55ee04c809f084555e613c930aaaef04740135065872e0eb483255758e921442181c64f06054c5e28493168ebf15dc02b87b90ebe3e548da45158e8a1452a0ed41d24a6108aab9c20f238d55c6353872482671884099556f841a144aab6c5ad0b421512ab5c71d084955a67b88266aacf18843239563aac60bda914c5572451559600a80e904ca191a32cc65d0cb21c92ab1c0e9056955862c08264aabf194c3288724a7cb1b7c9f2555d8d9a1374379555b8b6e18f2aacc7431fa542d606f90b4aaaf1864120902c9f9f3f3c24e55558d461a842a2555384660cc2a47c5f9291d55462de9444aa9f1d1c7c3554d849a460c168828889f713ec288554b8d4a3ed61dc8fa103ce10923b0c5b7253102ce05987611f69552630f95478e9219129b2c15d26c955163a39004aa87169c2d88feeaa831cec381553f8772474aa9ec6a5095954ee3a28510aa7317441f855378b0e1c92a9ad015039154ce0a2813b213607a40cd9126aa63487c013909b00c20beaa97c22105f94b1e24892c7091554b60a381ceaa57137421b8f5ea4f3158c93c8610aa530e6c1cb853b0a5a184420355278caa1142a92d4d11dc1548e28092ecaa43149c2988610aa3f3bfc77284651c293bf67718efd08ca384a98bc60f0009031e0f081e5018e4c5ca398151240954762e78610aa371c8438c863eaa33168c2d78feeaa2f1a3ca8ac5050009544e38c8384aa23) (q (ReplayFast.packedGroup 6 0xe6c2148f3ea20310bc43e496782b2235c375877f872e0e6c28096c1081112561cb839b080d05661bb815903da229c24a96d5130912560ac81eb092a265439484972dc60e741cd8967221a26243bf898d279e46744c14159a2c60e741cd8967221a26240ca8495132a1ca4b718497109e1dfc4c691010efa05644c2815d279e229cadf898282b30564b8d494b9296056c453516387360e7436796cc8eff125c24a89950e525b8c1cd839d03e6139c28787fd1006203491096cc892f150c49d83990736184c30c841f12fd12568808497131a1cb4273877f13121b340ca9261130a07cc2a1893b0a1e3eac3fe815d02c61fbc453894b09761a9c8768495212e2024aec8617132144062a1893b07320e6c06c80df10fa3cfea2d897e8eff1dfc1cb839d09de5bf23bfc39b073a1dfc886837712cd1dfe4c18497131a26243bb926113091dde27381f30e5a42fc8b1850e892f1ddc4c89261130a1dfc4c18f3f1312125c9ae887c9e7f1d14275948123511dfe27c96fe892f06540f785431276036430b872b07320e6c1ce90bf086e4f3c3fa87f10efe1e941bb8497201610b479f837f0eb11dde2a1893b072e0e641cd839d123e542c4bf88a701be07b49ae96d909aa13acb6d84f91312102c4c18195015a04bc0db87770fde10f485f815b2db9247e1cc839b2d85150e48f96f328c647cc4cc88d701ca0ddc1bf89671236440414e82f50e420d9418485430466032c16b56efadd65bbc4765463923e4544b8b898d28c65b2c4bf971f8c0610a44c8571d811a0f4ab8bd11b123d518e1cb839b28c6260c2828406a8c7116ca31891f01ca246cb7988d7072e0e641b98967058a0bec1e88025003614d4009808d0116426413281572e170c241935463923e0e5ca3156f3ac3a247ab68c39707360324284840e923f5b4448f970b2d965bcc0c7914511b210ac47156f3ae165b2c81196f311b1247eb68970b2e2e247cb65818f2e3a0ddc0c791332d9625ac2158972ae3b26ac21589ceae370e641ce84a8923f5c2cb8d853f0a5a14ec29a971d2d9610ac48f571d831e24b2b8dd70b2d96063cb8d837f139d5c6e215837f135522c6458910d11455c661cb839b08155c5e9de96d0a2cf07bc4d18973116a26c406d81932e2643ee87d9166ae2b183c205571387320e740ad815d2e23255cb87d1e113755c2eb85818f11155c2eb859611111d5c3643891e111095c2eb65842911015c260ee838aae0f5c1c4e6873513a55c1e397873113915c161cb839d02a6122a6dbc90d072e0e7482788c100e636dab81c53f0a5a50bc34956efadde273ab80c68f00095bfe1cb839d2dfb1a2424456fb872e0e6c20386072dee5be64e4842d13455bde215842f134d5bd646791e111b95bce21688e6ade31c641c456ef89b62712b76c39b073a4a5ab75d6eb09c2139c4e056eb91c6136446f56e9add213a427389b0add3236c27188e2adcf183c20356e5853a0b72b71c399073a1a7434d96dd929647844c256d1ada221f4b65897f2dba10ac4c656e186120ca2aadc7432ab55b7e2828982adbb1d24b6c8fd32db713fc4cc912b11ae181c1bf891aadb344ac010839700260e6c20384090c0e0352b6bc29d05ad5b561cc839d2da705ac25456d1ad9625fc4c8842d10f949863529260ab1f0e6c1ce86db2b1d5b3e27a96bead9718acb6556cd92ce1b348868988ad970e641cd80f1084d5b260f181df03953b2e1cb839d1cfb3d6479984631ec91c2e765870b1cf93b2e15d82c91d955b1e069840ead87187c20f56bf833e46a24dac8db2d6626d40ce896d2d865afc4c156c3a28a032444196c313625b1621789b2ad8726d40ce896d031e260c2818371136d5abe1cc839b01b2036cb5756c1a2565ade0699528936b5aec45589b52d8225b485c96b713055b064da96c12172260ab60d6b32d7f034c1b68920ad730e641ce815b02ba5ac24dad6b301a626d2386c0f10e1926d64da896d136e0dd449049b5ad7622acb5c89832a9e26d4b5f8f771f0d5afe1848351129d5af61b487191f0d5ae6b5c89b6ad7708040a381caad735acc069837b12415adeb59853b06ae0d241a989b5129e23f43538309067e0d8c12680d325855ad618495d4ad670e5c1cd8408ad63253c8f089acad5f266c386893ea11b149c29985a121195ab60cc814103955aae10281caad533e2c8d356a78416450aa19cbc106b22aba5a6cb4d28655a9637f86f90e495a8e2b19686ad431a1c362569f8cb2115ab4ec0a707e15a6e18e8326ad3317342e78724ad2f195419756958c1a17ec2a2515385de454c95b5693980a2fd41b88c30ad0f40742a285d305f15966b43965907f2122ab48cbad1a7a5a3e1be8d82ad1b309c60a8ac125ba2d42b45c7190cc502de8aa820303d2042405b8f90ad1312fc285568787f21242b42c5cd0ba64322a27cb3d06fa2f52692c6870add2efe3cf95de971b513c5df8b8d06fa34925dfc36f177d5a0e0e292ec98e728e46398c88ad034684aef4c0d981a10ac613567f824e3eb2b3ec1e10e3a0be22f7c4f30bdd538627c848aa81f1d148424e798e461c7436343ef81d60fba735d4e1281e39ac2a38e688cff19cc33f85449ceb39d435b8e78acf74bd48db5679827a0622b3bc7472bf159d61f283c4aa670804a998188ace7029c0f4567188861232b37c71906d137e66f984631bf1) (ReplayFast.packedGroup 6 0x45608a8305073a04ac1cb848a90670e641ce869b0d3a5bd23d6c61924a10c1605a837b016a0ae4010853b0a860acc3d5840506091eae05a85491d75193e0ce96aa822b116c6ff811502a65afc3968665004214ec32782b906ea0dec2a1815905665aac0ce897111461b3426c81f91c12143c16188330ffd193e70081cf2d7e14fc29680210a7614d41cd839d2a22227449889250f5613647188e2d1c36193c3d683571c12150cb354e01839e5afc1908e0101a61eae1cb892509b21eac7104e01ad7e14b4010853b05720dd41bd854302b20acc7c396ab0e960674308897109b21c2a6ffc0210a76121405a85491bfe0ae41bd82bb0a860acc70347aba50a380208ac50d07360e7405a81150f560c8c78e84e72dd60dd488688d29ccf1b743834e35912a259c4d54831872e0e64418495fa746257a715c39707320f3c1e8808d2bc5387e471836f12e537e632787ac9be308040e38dd183c606226e7c2b3057d26e630a86171307268cb65894092bf0e5c1cc921507a20f3c2dd904e9277053c19348f98a0e141447648c58a12238a41ec50111d120c61e783d1011e578a413c91f13a9208e1cb839922011f7e4de915711091f6e1bc892c8fa325bc88689b88f67063c0ac4305816a0c142a480b51ba20b0472443959cb60c1675a82bd1bcd085e1648f08822b26242a480b50572008429d839707360e7410b8e6d1cde39cc08a864f0966411c1ca87df0fb61ecc3e88305248e0d6c15a8e48842f085c1ce8f0508ba3bea10bcf05042e0e7477d87a9807a15643d44821a6ba255a3e9cdf91be11f362a48397007600e473347ab872e0e6c1ce8e1f091638ac7178e33096611746e747a98fa64a0a3cbce5b04d63a3a336d07b107a192e353833e874f0cd41d383028a9352dc05a82b925e226321d3c7ab0f2e092a05ac3971dc2085c3d48113006e0e94411866d296e152497882d10f9a1ea40898095006e0e743dc87c31f2e1d8c77d8f0b1d6a404c05a8377074d15263d487cd073a3c1c77d8f0b08c6192c2a447a9904652dc2a587a9050a3c1a3d4c5550a3e19b44118013073a3d2c3e68f5d1d921eb4790831f12761ea23d6c11506ba0c143d690128f9b208c192911f0f53044c01b809507461f0c3b192931c2119b608980ad2e31044e1ce8efb1e7e379c089882320aa0e5c1cd866d1e523d547ab855108c61bb432587578eae0e82336c1131e163cfc6f3882320aa0e5c41087a90cda20d441887c1103e0e844108f37104e3e7a3d4c39708c63b82336c39710463cfc6f390551042192c3d4852d1fee0e643e6866d0d6a578c317882707421ee43de87c5103e3f147a492671d8d209e3768f36904315542a78f368f53044c4118f3f1bce41547a7839707360e7479a8f531eb63d9cb1f95e91ed24c2423188271041044e411852d1e7e379c7fb8f4f07360e7419283210f523d4c7ad8ec51c6a3c7c089835d2026193c91d47a98a5a0c8484c8ff720aa14d43d495e32c220564462915f0e7a190c39193f912be23e2462c7a92bc658440ac8321130624341b8837d11ea231487dc19d06c5260e3d495e32c220564190853521f61c6c4c193f912bd260e42d90bd1306079c1a050fbac2205647e98643212e1c8c19f895f868e43ec4af47a986420c9434186892e0605643d4911f873a38444c484651df51ea61cb839d11fa3b8477d8e111da20d1c1a987a8a1f70d547d5d61102b13d3e2c7898c9e7f208ca5b82851319085e1cd8ef28013085c01a80950011373e1cd839d135e5bb48d496bf099626dc0ee87190a2e5ba24ccc72d1f55208e4c492431cb500062a885c50bd2206c41187c50f8200041d2498d872e0e641e74989872e3b824c2c2c521911ea632787a89307006c29a828104c925fe184833f067a1c7cb06475b872e0e6c1ce8f2908c63d3a03bc75b00ed252e38f87190d8523e6b0888f8849715e4125493b872e0e74830491b864a073a46bc71f0e09229e4b191e1137d21f62848406892f00841cb8013073610ac48f89ab21f2180c203840b0a1203520acc87d131a125c0ac89990a8624ec1cb839b12ce25fc06f8dcf1236265446b81f32e3e2624203840b130a141405696d51296260c87d88a6932b563c01083970a120324af7498992363cfc3fe8994923705644cc8021092e259cac7898910fa26341cb84d509b6246caf7499590fa26344ca88a702ba125c4b38dcf02b22664ac7898912fe0e5c1cd971f0a1e101c38896de9e7f125c4b38dcf0a8624ec4bf80df132a10f40ae88a69b9f05644cc958f1312125c0c8819511ae14249084995892e264604594b692cf0e641cd945a92970e641ce91e12daa252a43ec49702b2446c4cc449782b22664010839700260e6c6e7849710fa5b9c06a487d92ce26340ac85031331125e24b899110fa2654217898c9b9f05644cc8967131a13fcb59499582b213fc4cc4967932a21f224bc87d02b2266424b84ff132a263224bc15913321256301849482b3125c2f08967131a0e5c1cd899502b221f24cac42f0856264448f897e82b3102c0ac891b8192235a24bc4971e7e26444b3898d0e5a056446b91630a86008429d839707320e6c48f897f085621f488f80c90816102430384d50a0e0acc48d90991306373c42288092dc644044ca4dcf872e0e7437986651b9d44062db83ce9e7f259c4c691010732))) (q (ReplayFast.packedGroup 6 0x64c1cc839d0c32037c427880d0f6a420c4df91e12daa258c46081ed2c1d239e24a87ab06ee000c4db88d903b60e641ce8615101a1ed44738895126a13ac4e29083126326fc8f096d512c623a61a888c091cf12543d5837703b61854317819303de036c7fe8e071062230246cc39b073a135426f84e5138a273c8d484cb03ba1c6428b461387320e6c20f86131ff91eaeac787aa91970d540ac48c5a79a420a419c3970736183cb6347bf892a000c1cc839d11d11eae3d587b3872e0e6c27f84090f7e101a3d5c7b30f56270441980b490fb221c48f842b133d20ce301891f133e10ac44396d106e6237a3d5c7b30f56180c1ad83970736101c2848e1f07360e5c30184070a12102c001802100260564419915701a920ce1cb839b0c06102c0568407118a135448f80cb2d4e459c44547ab80061eac41988db06de3eaa419c603072e0e6c43e47ab8c060e5c1cd887d09ae12544298731123e1b541cc839d0f5620cc46c88dd23c2233c1a585431196186440487fd108e07e4b6a88968f571eac447c36f0a851eae301835b004214ec15b87aa8f67125400197070f6626cc4e489c310a626f4498839907360e74ac989a72dee18644478943132a150c1b788e692630e641ce8853137a47844ad869d0daa135c1cd93271012239c3fe884703fa564c4ca888e8f671ecc4e08429133e259c21788868f9b183c8df47b3ae0e12540018399073a1b543d9895f136226e440687170f6a1e943e6893d12ae47844dd8437231224c249ed707137212544af880d0fd6000c4d8892d13765b541a888b49263238c4d18995085a222a496c43727091f3629f852d0a760e5c29a839907360e74b6589671282222c8058295125a183cac984071376135484147b3892a000c21787b312ce1f3430a8617133624f442985430696386a474c69b0d3a5ac23e6d707085e1ecc21487cc91270e5c1cc971c8f9b259c24a80031336214c70d869d264e265446c47b3892a000c1cc839b073a220c42988850852564c44044958f66273424a89d3085e224c2148967135112561cd839d092a4434ac7897713b223a427a87cc91d31254ac789d9073a0e6c88689772d7e1f361bb88e8892b247c0108397073637fc24a89d90f9a150c0ac95ef080e181c8e5893106fe0dd44748977033a5af23e6c49513b21f341bd89308f9b12544ec8dff072e0e6c303840f01a61f3224ac4951bff37fc28488e9123e26a43d989cd0c060e5c1cd842b0816224c065915712620de40ac48f9882a23e26ffc7b3139a000c48f89a90a1637fc4ec8397073603242058607126238061bd915702b137fe215889293134874b6c48f9872e0e6471384631c3920f61cc839b073a38a420a8e248f671ecc47c84ff13b20df441e48f9872e0e6c3a68159080e10243df89d92d821f361be88e88f7f008400985032236183c06a476b858a58e227ec73d22e50e8e89b81588007000c282839d00060e5ca6443058e6222ba0edc399073a1a6c18241158a7e14b429d853507320e7434d869d115a4784450411381ca5892001c397073a044c0a794e10226501408a81132daa053c010839700260e7400189d9137e2434398869b296e02d42a4848b091a022c15c84d50cca22540fe850f100223e441d81ad01621ae406a8f6c8007044c0a7817908b60e5c1ce8e01091612346ff87cd00061dac3df83a3131104564e781151c02238a08ac5072e09044e08a81db0226238c28384fc92bf0e641ce869b0d3a5c4227ec11503b6044cb8288e283b7076c27c893483b7044c27e895f08b614b429d94b7016a413c15c82690c2238ac2f381db11cd38ae2a483971cee445c79b44fd822623b40edc4fd2e09044e08a81db139e13e449a96d9072e0e6c2049529015a0ae40894935a43a38d20edc115126a22d44e68e2b111612bc4a089671346037c30c81da9c6b0e5c1cd8409019654a2715c98303b626e44e4891f134618644a084af86fa150a0edc72903da5c4c1cc839b073a076c4e084ef2352132c0c881e30e3e1b2c257949b1375076e39481ed2e260e641ce86cd032a076c99c880d12ae1a6cb87498381b603644c14935835a14b4010853b002602d42a482b912be184471580d523cd22c61cd839d1161045649a8e01022938b6184832a9c43008429d835906a224044a98309065208cc1c1838505660774b374e1b87320e744a691e1133938261cc839d2e1938061bf80b4891f22a421488b8822b04541cb839d1c02123c44b4e01822a0e5c1ce8e01091e23a2700c35702b2408c70091f310d13806b08842f11cd123e0a98507091d24d649a88f907360e74700819503262714886897a9c0323040fc89d90e6224d426a850f0ffa230470389d903f238044a383570a85380621e80d901be38d249ac8c113b204541cb839d091e04ac0a988ed1c021ffc3bc89352d65381e1cc839d02ba056c453493591da381c0fc850d0042004c1cc839b073a02b40db96ef126a46a4265889501aa079439084272df5381e0c881952352271249ac8ed09b650844bd80cb06e624d2700c73103f20e5c1cc839b073a22bc4e294212352132c8c3819103c61c7c36589ab080e1024257842b085258d44df889513aa057434d90c50f5a251a44ec91f085626aa08ac11513b2230429680210a7602d415c83570a86056415987ab2c221842182c69d114d) (q (ReplayFast.packedGroup 6 0x564086878506960c1c2ba895106123c6a176c613116902563fe87ef0f42200441d87e30fd2076cac7875b092a000c1c6869b093212740ec8163012a26c443088e31382255c82d91890b921c3c38a86d105da0e4e35c847308e215d42a5803b20e90bb63ad81db0dba004c3328309259a53e4a168329047e0a4c38d82ed0e0a25041268f4a812b20043f484950d3612740b181db2b1e037c1cc839b012a19b44a9936b03ca21f421096f6816b0f4c04791371196240204ac8010fd2125434d849d03aa1ff43f784b9097617243bf84990042004c1ce80b50a920ae4737841501aa0e4c04a8df280ef00c403b477f872e0e74796475b8f66076a336c39b073a221c88688748c330e6c1ce87d08c275b544dd44b584660aca257d09711ea0c243364497886e105e24e81d52165076e06f8003072e0e6c1ce81db12da26dc8868417136218644cd842b092e220c46d850b0812032c1bf8920892f0e6c1cb842b0852220c4d980c90816181c7008920882f000c0ed89b70efe236c001839d0736037c4b6910d135e065436684950e521efc3f688ab2d7207b420b899b0f5a12bc49f441783da5ae41cc839b0842035c30941db8a7e14b40018693092a1d6c0ed8417092e12d427587df082a24c43f6853f0a5a000c34980df092a200c4cf897111be271445896cb06fa38840ac4803804a000c00981570a7e14b434980df092a14ec29a843712de22b41a88e2d12a11fb69d188308fbf0e5c1cc839d1e8112d620b81db0eb614fc29680030d26037c1cb839907360e74285910d12e624d425a896a892f125c29f852d00061a4c3ef449783b6125433388ed073a0e6c06f897b221a27140ca8003082e142c47384630eb614fc2968693072e0e6424b84b5882a3d0224bc8ed07320e6c49889ab137e516c210841f112a035c38e81ef213e230470387ec882f239c29f852d00061a4c20b87df08ba3b2a20bc53f0a5a000c34984691d95076e473875b0a7e14b4001869307320e6c1ce81db092e105c103912f0a2e1c7420f84b5082a3d1422e8f4c896b037c41e896a882f076c25a84972d7e1d6c29f852d00061a4c24a839707320e6c1ce884f1382101c26e952b0bc23d7c4dd84172b26200a427c1db096a125cb5f875b0a7e14b4001869301be12541cc839b073a138c7a68f5f082a200c48f945b0842564ca8281e1085e21d441ed1b12a51200e4b18437133d12d61cb839b0812032406996c1112a54a444e89ce892f076c06f84950cce125c4bd41db91ce037c24a84d50a0212d4333846308de25ec4e7819d03b623041008147107a071c4d580c911f1076e0ed8399073a07e4703884710021fa424e8351114d1f7e1ce8f02896b14fc29680030d260e747ae84f50a02239c3ad853f0a5a000c349849508ca12d44a38437128512d628084d5072e0e641cd84151c4e071420585e1082e27144e0842b0852221c4e191570c0e05641bd8924882f105c25a84370fbe076c4e789bf0e62417442747df87320e74394955d109a211440188090d3a257c2158429212238240ac91570fbe47844ad48e791d224f427a893d11d21d6c29f852d00061a4c24a839707320e744ba8667138a14044e788e71e4610544d5896711f3247c44a842f13a9239e333839907360e742338437137e564c47388f9135525d629f852d00061a4c1cb839d1e6223a449e839b07323c9c4a38437092a14044a1c943123e258a4a1c4950006250c4b1ce1b133a0d44b6a88a892870e641cd839d12ce564c44289431375251e001839907360e744cf850112ce247cac989c1110e250e2179504927b23a43ad853f0a5a000c349839707320e6c1ce96bf127a125c79d8f271e6212cc4cf8409123e5ada24bc19d0a7e14b40018693092a0e5c1cd866728421024b5d921101a65b0444a9529139e125c26b8db6927b14fc29680030d26037c24a839712f625c433384dd1e7523a61cb839d11d23cb249ac967123e21d4217897491d30e5c29f852d00061a4c4748f3892630e641cd839d0926564cb6a8e1b06a222a2474c75b0a7e14b4001869301be1254012801307320e6c1ce866708ce25ec88689c5086e26fcac996d51356055c47c48e787320e748f08963028e23a23adc75b0a7e14b4001869307363d5a46cc19d2d7523161a5942d12a5223e38f8706904f0b1432147ab857202d2365c92d2b96573a30cc967123e5b1444140df81be0dd405a40df81be1eac24a800307320e744db88ed0c3247844df877f139e214cb6789c48c331eac06f88ed111e1eac4b180df11da1b2c24a81db000626dc39888c5138a135c42989bf109e1ff4404861913565b2c41346198c32251c1a58542918b1eac06f96cf11d9223ea9189ce904f209c4a3484f908e07e4b6a88c08d970e6c1ce86cb0daa4a544e240df86ee1eac1b78159092a037c4e781f30e62000c4db88d90a1e1ff442786cb07360e7436a89c509a607741c1484f8e62076c404884f104f186430b88271355037e24a87ab06ee000c4db88d903260e641ce888f01be1cbc39989d502b2262427589c512621c4470396a71181223e1cd839d0d961b549d889c481bf12543d58377000626dc46c81db07320e6c1ce80df13565b2c48f92d9128e2754ac989c50c2e23144df40df892a1eac1bb8003136e23640ed88e713aa262427589c501be213e447894681bf) (ReplayFast.packedGroup 6 0x44dcac4452d844a088c25ac36303ba5bc41b242ed83520bb2257c225044641fa24ac62505f9124e38f871b2e120d9a063c003018d123e2c08283208511ce01d85551b7d0e8e00186810e3e550c968439d86ce0d8c2ed92c2873715dc2a6826f0b350e662ac854b1cbd0e5e351858c8727000c37086e52ad90e3626f84e909ca362a183cdc7211d0bfe0f981f103de29b2176c22504461b9c1b542e796922fec1be8c18842f05f46d64159842e396a012c7432495006e30382d880271a7c4964009859e0a42001c01b000600240098745296e427c82740138012004c41180028027004c4358903085e2412009c0252d96004cb7c888a804b152484b879680270e641cd96cb1dd63bccb7b8415110100260048003004a264444c88a1068e004a012c00326ba009400186a70012259c4c88159268a16dc84b945712fe23041b888a282b3002424788b4804b00940ac4013aa8a0562004d4b7002600240bc80032a8a05641a9935d12ce023481882e711ea240c3538429120a16dca2b837112190b9e1a4835311e500862de828e80271eac0018179296e413c2de80130a92000c35a8397073248b2009c17900060084009826906a60d3482790990a86056484b87470716077c10280af01aa21c4467891321fa09aca73415f8f8a44fa099c7210e0d037e11982868037000c2de898c8013057c00d853500120d241a988f301be04cc13380030b7a1524144413380065b2c4a682e70266256a173c42d10e1037e004834902be000c41080090692057c4b3894d06a623cc17380df0852256a173c8f30006006c29a826705ce256c2dc93da85cf259c4a68003085220820afc00906a60b9c00183090c9609340af42e780060c24b5a81e30d4e50b41c0835b095e2434857837b11e1076e35381618e8a4ed20afd6b503c6008429d83630f560aca08ac50505fd037e0998002816b0a4c17340af8d4e0d0a04ac72d0a1d0096aa2800280130564a178003892a000c1ab81db277a0562001c75b03b614fc296853b0a6a00244b38995000622d447183a3004a183c3ed40258a7e14b429d83970a6a0e6ca5987da800700240ed8495012a000c2c78893113216549f988b88007000c04a88ab092a00240ed8967132a225c0f9875b2b1e02d4012801302ae04541cb839d211641e204ac4950e62025400481db12ce2654ac78003072e0e6404583d30b1e0e8c06f87bf015e200441d834b0d72253c3328355060e23f206fc1db001202541d1808b2daa12541a580df12a204b68ba936a81bf1d6c0ed958f0012259c4ca80b5074607fc1cc839701160f4c2c784950d3641e424a875b03b6563c0048967132a02d404a8665025a037c89b815906aa0d2c480830712a504b684883a281bf10dc24a86650d361d6c0ed958f0012259c4ca80b5012a20043fe87e90fde24b424c849d03aa12e489b8415129a0c1c47d40958012076c4b389952b1e1d6c06f8495000625b44b988d312e2228c04a896b0e622bacb6a88010ffa25bc3f487ef0d36126420a905a8013076cac7875b01be1254010853b072e0e641cd839d00121424419815f02c221744b9897110ea228c04a82b50e62135c0fe96d51ea23d0c7978ec3108e25bc2e588010ffa1a6c3f487ef093a075425d86d1025a11bc0a38e3082c300240ed85090eb606740b096bb116905860ed80090a1220cc010853b229a0accb6588d910ca10ac454415f835a000c4da400983b6563c3ad8003001202d44d788db09b626c205ac0b509ae139446f40b591c6137c4e0400983b6563c3ad8495001202bc05a895f116a222c47189c113060bb40ca81ef086e057c4ab892d02c61d420afc1db01be1d6c4b9913702b21254a7c829302be0d54481415f8eb60e640ed80df12e64dac0f2839b285a1c8c21389a3259a023c183824d202a19944a0812b228211cc3f087a2816b1cc44238aeb03fa21a2057c75b092a000c4d788db060a26c2004c1db2b1e1d6c24a80030ffa1e840048095015e02d44d7888311b622ac4d8815f21b2253c89b815906aa23f496694f9047e093414982e5127d057e06b96ae816b02bc2498009012a076cac780df092a14fc29a8437116202d4332913702b20d5448083070d66231205ac4950eb6076cac789c10e621a6c400883b0d72163c24a81db2b1e037c4588397073202d2057c0df02be5b54057861882bf076c29f852d0a7614d41cc839d0b9102be24a8009012a076cb6a888511ba0654057812b226e05641aa88ff011e40549b584b4815f1d6c17681fd0ffe1de40ed8397073606dc05680b12e2a248a04ac1db2b1e037c001896d12e2228c21b96d512dd00263ff87790ffa1fbc40087e903b6563c3ad86eb01be1254001838d073a02544b6885d12e6234c4b8887511461cc40f9819523125b5425c87130da21b4c4b78499093a057c0b0812d0cd21dfc2379137036e05641bc80af06aa245c1c7800911ea183c1198e70825b20ec3f18495071a0e4a04ac1db0a7e14b429d853507320e7404a812d0b9322b48f093bd117904b624a875b012a0bb439887fd0fde20040ed80df00065b544d6861911ba462438986d10da604b4332913702b20d5447f8307096b0d2c4a84307804214ec18492cd29f20ca412684b4825b217c00189ad10761f8c0ed80df092a0e341cc839d0d7211cc238854b025a00ec1d291370f72))))) (q (q (q (ReplayFast.packedGroup 6 0x4b9a439c003231921c6001920490df000c90d486d800647c2435c003224d21a600191b890cf000c7f2486580064072431c0031b1d1a2e001868a90c3000c8ac485f800645e2061c00301852126001884890bb000c83e484f8006407a0e8c00303a120f60018fee9067000c7cd482380063e42410c0031f1d1f860018f92804f000c0134545800615123efd30501551ece00180812c8e04223d6c65d098211623d5ceb904de3a0a2e4c7430b91184e28386128f53133caf747a38b6e1a9494c478d8e4219122a1c52b0a851e2622e87a88ebf09c43af45358a8214d218cc54106311dfe3a2936e894b161c252475b8db64e723a8c74b1fa51ce62a6957883ef07fc0fb470b82da574a365c73928d5186627793e487df188c1f745b980060b8c296909a8a8714cca14453b87024f0a29ac6ab28950c66355831889ef183c3c642ed833251ca10dc0ef28ed008e35093c0803742ec7fd40118022006c064801b00220bb428493052421007e07384228037008c2a1821b003e0db400d88ef0a6a20cc44d8357125d007e00f82ed00461cf4008853b130e180c27b453b803e008c00d89190a76262c00882ed043e088c3018509000a1c2c34786ca8a7744ac008421b803e086c0088225043e16e429d88a48b730894110834d06b225243258992843716e410d842b05da008c39e8011044a088c83f86190c063e9c3ad45b98046150c1b680110c3244ac494421b803e150c1768023043e088c43c836d043621b22a1c22504460bb483f8023043e150c48a86031d75150e00881ad044a088c176907f043e18143ef82de81fb01cc07e402380220bb485c8022870f0524a884023844a0bb410f80230d060ca2011c2ed0022140c1c382ed0022140c01185358022089410f853a8047008c1ab88b310c610bc45b4387931621e4217898e8047272c448842f13a10046176959d00220bb430794e500230044112822305da41fc3d18919003f0bb4112821f065214d419340118046089411182ed20fe14b414a88d1043e007c008837905760b044b2915101aa372a011c2ed003e00442dc87510e8245441c3854301aa231c1768023044600446ec81b5035e3adc702850502ad1d462dc822504460bb483f85430f4624622a1c54305d916e6112822305da41fc3a8877f0b7225923bfc2b9044a088c176907f003e00443bf80d50fc237623a8c3730ea11dfe8a882ec8ea31d44176836d22a223523a8c2b904460bb410f801f002203546e4837311c2219c21788e50c06087c1118de11c9916e615c822504460bb483f87a285db16e417682b90f5a0894111837b06fe1dfc87d88d48b730bb43d682250446265c1b6837912f243ec47542ed8f5a0894111875105da24cc3d5837d06c6067446342ed85da1eb43d985b885db1eb417687512942087c11182d9109e100c11288211046394476682310f123e5c11182251d5a087c16c94a10f5a0c9c0a3930307fa0d6c8098ece9047087c11182d92942088420183351c723a0c41e8e8904621e247cb9013104520863d68225043e258419381471041213e44f88bb106716f48ef47518f5a2464a5087ad10661eb42dc821f04460b64a50822506ca0d8c1fe872103ca181c2118751131d20f6112822104463a0c1ae8e869063032406588c68f571eac48c42ed85da1eb441889190f5624ca418c2ed0f5a16e62dc93028fbf034c46842ed8f5a1ecc176899712160d1c4b042ed844a088c1b1819d0f661eb43ef882105da0d1c46a482387fa3a32176c52d0f5a08941118363033a1f7c3d9882104820bb410f837d1232261c270882305ae088441884051d2120ce065887890630d6c10f8221044638fc7428ea707f63a848098f970f1210041188e9c90471eb41be89190446087c93e482192920df446647df91ee0df446147db844a088432547b3844a0884111836506c61c7c9b447ada3e620843d688230f662564437818f085e25523d9c823228a006c466837f12211eb6b0887db0fbe1eb445b835113a11eb610f87db0fbe063c11187b3070a528416c83830e3a0ff40f084230f5a22cc1a889ca8f5b10bc3d647b3843e089419483270fb656b40a9818f2c2214bc00f853d0446004430880d5057e1eca410c82312c250bc3ef882090470894110853e904322fca17835113ad200e0698205229d1fb6112822120f51f8646880b110e5006e10f822300351f6eaa787da8fbf089410f9137127657b23edc225043e4b3c19383290d1256223e8c16b2a791efe38e915a8d97135c4c0452d8a5a0884111885b0d951c3e1d5840a8d9714b4387931d0d961efc446842b13491b2e296931d0d96271c3dfc6cb0a5a1c3c3df87ad11111efe365852d0e1e10bc21689a08f6721b421789288f5b10a443f47ab86e224523d1c7a3118e0dbc48a47a386da0de4468477f9232265c1ba89648eb724741b689688ea310b44be470f81e218aca9746d3ab96420a365c52d243e088411182f50cdb078490c46698d3e1b2a2a4c50702a64fa2296c549121e14b449c836d06f624dc25789448c33034ca234613875610422e4c5b71f7916e606994a08ab3034c27645498a5a24e42a1894506fa0dc44648937044a088c87d4543843e088c30782d88a7f0cfc19e871b2b9914ee0a383268a5b14b449b8225043e0ca41938535128a0ddc464954f02a656b229ac68f2172) (q (ReplayFast.packedGroup 6 0x15121b5d10306d61b9c228440fa04e103a53aca75085229f278fc53912ed3c6e20584f5255112fe25f92a89d9f048481a4ecba3a64aa2764d68908153b1e69e8b23069233ca762cd7d1b0a139c5d74bb99782138c5dc4ec38d5e1aac2a24ea78dbe3a8645284d08bb317643924e9d8ba60742746d62d05ed3a2e2e985449d0b04a42dc4e83ac9e14a47fa4e7786a22c32738c37f162539463128865267e0ad2726c2c527c538d605080f29c632e741b98d0c9c5b08040e34c9d993a0d245724e2b8e8623e4714c8970d81389e1c183851c4b078489d4e2194be0dd45394e1f86d21b9449d4e1d9b461c7ca2b4e1b8dba368a704c09d073a0aba703c09b01a9380639e88930e0937fe6748351162537ce68783751ab937862b392b49bb3599c9984dcf87560f4a6e4c1d10c21371e32d833b2d3215126dfc23710fe151438f87230bbd36de024808d01760ff420183d3249a21fc39186b1003e415a6d1c6831b3b1cec3824d8f855624ee00882371275362e00b889e9abf07940f081ca990f070c0de81e89817110c226850a918300440728c0b11812cbe597837b06f22ec2605c621218a45d48a39634965f35041bf8b9494f7027453d918e9657188497a803f113e0044b1a91530342208c08f848f06ce1c6432248cd813a177481388cd07e12bf60f096ac95434c4c1bc837b16a92a3631d85bb0cb2577a53dc09d10b206fc034886693b319f419849d7863615124eac0c5080621847c583d283a3225c0e849d386220ca24e8c6fb2abd218e0088862939f557c2a2454b8a9645f24e6c20f0211271e31c89c6938b00fc03092c3013a14c44e282ae90c7218c1b449cb91f24e024e4d2990d8a158c44b49c7802216942ad863b228e15124e2c011004e099c0d083150739270e44e81e89383046c0134499a7f615849c541d590021ff43f487ef0932126c38981d4937f1b3404a88010ffa1fa43f7849b03ab075425d49bd908e45aca5c49bb80ba4de24dcc1e503ce04a2381c73b107a1c0a4dbc6df132926d600889b101a926ce187943d004d26c64108fc0935f0c541568026935b28b4514834b147526ae45284ce93530b140e849a790e22696055802689971b7c26549a38e361c8c32149a1a4724dc4b09499f9a660d24676476d9bce3c2c784876d1df5155e2ab930a933b1f84254499b8176009a4cbc68512a9029e05382e11b9d029e17092808147029c0518fb29273186c49c49958bb20fc24c9c14f0655264636f84d087270e4c392498f834a26360d0802693171d5428d498982da04a24c3cfa707fa58da4c1c1e1222526060b481e892fb04f40a585b892f7053c344818b06624bc43624979914e4eaa485c309121525de82c85d3081510fe21f942292eb0aa40d2913105f125ce9a7835526a125c62dc82fc92df10a44f8496d88f64a8a4b5c4792a4d25a613e925a92cf017c03c805d10b12596021962a92c7187c211879f272903c60788fdc92c30814855495f8d4a1b1a4adce8b1b3925662a9822a92af47dca694955912e1b0a4a9c2210dea1bec2fb90410a8925461429054929f00dc7e5494d80c20a0c8724949828e06224a3d16d063925162178c0a8f934aec20a92af0f91250e5838b2706e22bf24a0c3d10afe16fa49fc52b0b7d24f61aa8b8e92774f1c2a249398be6190a49bc2cb20410e3e376838e926b1b2413241b18afe0f1209bc111036204da498d2ab07e11dbe01d876e925b00d491449298286009a492c5ab0a89248e1aa925e91fb23f46af475f8ebe4c02490c4d709ba137c5dd8603176d247e01c94da923b01f4013491789c6135c643491594f6138c546491382a65aaa488c7230e3a189c311890f91f21b0a426d29b15420dc4551484ba6da09349d78235046e1c2c43288b6892f21343da884b0fd2125a486c69f2709242e249942b06821c64ae649058be617fc2a24903858a1a0c39d86db0e06240639288ff8bee182444b48fd885610b46bd48fb807e45da47cc6870cee1512440c73d0c0a2204321482f8e961962337d271235d001e326854f0dda171c337882f1f2e043400348f781d603bc43448f5811e23ce0a3818a91e31a9436148ed89f24fa20c3c821030d23ae2ad861080cf01ac03348e98b62169c2a248e783521b9c9ef48e5888a1222471c7412749238644e81c891bf02a42ee82b291bb080480a81c691b703bc013468ba3321a2a45dc8bb054a4a442a248d9885a4d2a3ddc7bb076d235629b85810afe234e037802691a31b7c1b081aa919f1b6c38248cda4120fec88648098d9a136440487fd0129167e23d90388b3b195423e90348a37167c28d859c9197160ca9b46d38da6004a464c08f2aa1000e0019648918b000c8f748c3800654ca460c0032d0d02de00180b6917f000cb51467f800619fa45ec0032d2922ee001948e9173000c84648b7800646aa45ac003292122ce00196289163000c9d348ad800655da455c0032be51a1600186849153000cabe46df80061b7a453c0032b0d229600195a49147000cad148a18006409244fc0032a61227600191549133000caa148978006555244ac003221d224e00195189123000c6d1488d8006532a445c00326c5222600194a4910f000c597488580062caa441c00328a92206001948c90ff000ca2941858006061243ec003286121e600192da820b000c08248758006) (ReplayFast.packedGroup 6 0x162c32085330f1a18bc9fa8105079e0eac1ff83f520c64d9c4904105820a0f3a421d547225200443c68641072609a4040884321ce4314b4291051bba58d413490e7218a19041c9878d01025a148828ddd204e2184008807901ca02dc317938b212e0eac1ff899112432484782509788120efc1e749a7a12e2b32430d63723424a3443083669087190404080792c960e4c9c58843020203fc05d91e090874fd4982960b22260d142a28843061617444d351a98b6e19041c987430b6e191430e86a72d320094827c01111f13e3672d92851dc10e4e8ab83931f1a1f1ca5e43938b6e09a41c991a8904f180c4134f8d8f8e2b221c9c7430442581486286212ab25a1485b8f8d0726413a8d4c2690c82378c2b393fa95930d4c1a38ac8a2e700443a185b713961912628c37718a131765b4837d19252b661b78c5c95972b641b88acaa2d705040a88026a2ab01841cb509795b20df454d4f8f8e3e3e3a807c14b027a009a7e2c65710b93136a748c6b068e31322f4c5511f7617a2725ce4b18d60d4c56b4e4b86aa0d645664ddf862215125d4cbc715620d245e149cb8c3618744e549d5a082098248bd1e9122e31f24e2d391191919be33793868f8f0ae484b84990f8d2306682837317291f1e3e386030f8e27544e291750c76156c5d491570b4623048e588631c9527164ea89c517521f1c01f9157002201e42d180c9017624147e28b8493ab377c5d487c7212e0ae43c69175201e174c8e592d5013a42244ea8366a01f377c8ba878d1752455c1b48e4b81922e126efcddf138b2ea408087c70572472c4e290889bbf01e45d4878d020200fc8ab80c900222e141b4836503c626ca5d4c10722aa1f1c1ca85d322ae004415c93051bbe156c31d86390b4615145d491471709377e98293990f8e0e542e99157212e0ae43c68ba915422e141b38de3293219143a18309106d37761b382a910c12ea6b0e939521a50efe2c5904320ae577c2a283bf0896142a490c9211bba46a45d8916b1751374e6e982c11c952ed616382bb1bbd2486490838d176a45ca263d173098e30968fc8b48898f24842718c24834f14cc0d384c7004e068480751f183c602ac411410580220ffc08251ef865e115483046e98ac61a4a0d3c1a7034a1ba28f0c823004e07a40918344a3731a9cb4c8f449d233a4475b8ef50b963bb28d5cc07069a33a28d4d1ed06fa35e25dac4e3176946363a1964b0d8d000e3a1964b0006158c3605189957e30041a48be697cb2fec1a48be4a30f20440ab50b5848242d28bec309212545e627284e316a945ce8b98921071a2eca8b9cd7f1aea45ae26c84e112422eaa081c88b0205459e00a83c4a2c7557c3494dc1a5e60f62254c03b1b8105be0b784a89c7709cc13c8e3a9d5709ac755515f8c4237525f1cbe306962fe28add271079d45667c583ce8727225c1c94989861626228aac6030f8f1f1c320515395322b141be8ab696832d4c5a0834b1689453e26b8bb4a29b01ac0b583c48aef149c29894270479152e4088121091909be01e857704de152a8a4cab9181e0d5c5fc4ffb8a4e14cc34947cf9ff62242219c41508661f3c89f47c78f8e3c228a0d027275a416289dc35906a62e7a1eec4330f9e0f723e3c2c90f8d449e1e080268f8f449c15c90971fee396a2e5c5cb012e10543e392baa1fb394c1648ee697232084013881103112e1687e8b91170a0dd45d051318a8a3b0c32d93f8a25f540458651278572041c97891e6a23f2fb4603834b1861444e18483448f5b1eb4246510f8afa1aca882c0a5056a0acc0d08621113d26fe26c89be97230db41bd8b90a203213455750fd86f20dfc1b98d10a1b31cf43824f139bd60b3478947958f2a092a595c5bb0521247e2bb891e938b2cac4e245fd8be217f441e8f48a137396c84cd2331dc1209e39e8826a12f43d487b808d080616ec1ec508f868241f438d87231f19154e2a994d6a11b1744211508b86b20d44509507d9d860d0283ccec3212541d60f381e1031141760f088e0936b26d401f818aa09f0ad4ab385812ac93b267648410a08f102c20884eb255140c625087249fcb177c2a2465f9fca0a1a254c4430951113e937844f0cbd409637286e111d1407e2ad8f68a03b01e48824ffda15a038c0708fe113053fee023818a9fef15847fa4fef891a41848634fe58b0255a27f0c14b03093f2e17882869f8b440c0134fab8e461c743614f9f8d6221fa18dc31b004d3e6e37086e511553e4eb3f8fb69f2315fc8314dff8e4a3f846ff4f8f8bbe229a7b3c71f1ecd3db627394969ed35a643084f678bbe3b0a31fc73d0c7d3d7e35182668a7b18242fb8ec28a5f14f429786109eb70f9c211478d8e321e327abc71b10fd3d567b8825e9ea745d47b84f4f83c23d3a7a8d36708a13d3e9ca85312ad13d368e590f49e933b0c3924f4591f21b026c5c0151b153d0e35394569e7f3cfc4ee4f418c420b8c2968743112e1c9279fc34914253cee1a48bec9e6b41041324f31a7660992797c1f303de287a73bc2e30a5a09649a6890494ab299c4f5834914a9173e2e78dff8dc215126c5c00b1b151ab68a486ad0a892a5e1288544951f37fc6ae4a8b940a299c1be8a82950f299c540834b14a9282e5438a0b152e2a2c3bb8a8e99c7338c73b8d54922b245426b84d915053c9e0fc89e69e4719fc9c04f218dca))) (q (ReplayFast.packedGroup 6 0x16dc04480110c424bd4b3d8821004e0804435889d021e072c28384f523f243f472551f9a5ae25ac09450fdaa4a3e1487e8af7059337ec1648e16a3d3317463551df9bf6385c1658dc2a35719042f492f1079a02247f4803f0122005402f805d00c246dc323907d212f3aec725507da45e237c8ec81c3080d3fa632085e925e20f34792d1e71c97396c9218ee09c6f392ca7945e9802222042f449d7813a496442dc02710a306844eb45e980223fa402185e910a201f40c18181027a009ca1e80a505b921467f486410bd2584418f85b713460224b2f9337106d17a67f4885b0bd2190484b85af008601f40bc83cd0b6e00440608821004e06240ee8e37064221443494e37821e0cac770812720c241f4708485b85ba17a4320885b1fd2425c021807d079a4e8ca86801112ee1044285840b114a23124bbc20120d226c22f4c6411fd2425c2d7807d02f20ae41e685a32a1a0044317845b12ee0b3c792867d0a8a24bc2e088a9021e3b842f48e3720fb00ec9534f25859e010c00880c120fa009a4bbc6410b5e0f342d1801112ee190442d8fe9212e01f402183cd2a1a004424682dd1e4a4d540134f25824a2f9274ccebf1e523a642e58f24a3533c247688f0b000e3ad28abc48d065648f494e9000a12f190442d894d1fd20224b2f805f13460d0c2db8ec9ac2220da4bbc67d05ba25dc2a248b1a47a0a948ca485b9fd2010c32083cd0b5e168c4d1950d01120044aed86211b1621cc048801d02ca21b424788b110b6191c2a282cf03ca078418991dd025211247644e579caa395c71c85cb1c8541f6248848d07f611244974fe9a0fa5a9c1708641212e253483e807d010a0f341e58fe905b124be008892ea2833a241358e529247248c66e834f1a7d3fa64d190ed274619042d785b70112004404e8027027a41d44d8832706623f74093830f25ae122c5a1893d298234847f48b5508560ddc53940a5814202947d950978c82268c83e862100fa02144398011212e123c897c647221f25f483a5097803a21b283ec6410b5e004483e90970fee186c42e914305c20b640ee93c724b144167708e5b0f2f1e5c8105097a12e19042db8836a12f41f484b50c5a4a6102a84bc641129a268c044834303c6077c47d82e0a0fb02243108d8b012200fc1704f8daa4a3e327fec4ef082135561a093d9104504166aa8ffc811302240658104982f41f4110833c9087009c43887de820b210c9fa8c17020a268c1a04c178112032c60b508986ae2d1260bc843044a041404493f5020e268c3208343129a0184862829f010221b255dcc1717f60d5c55d4ae586aa0d4c572500586aa0d4c58e4d55a25e0d4c1ac8d549ffb30046148357157d3f96269859f132122569ec889499c74b246714fa3869233c27a9cc1729fe2fea79dc2a705b5377633f86c293af00444eb83689bab0f049a04105820a032c04447c786a621343e345a586220d92082c5a50112210c1708043020a0f3416e8011091e422403c950d260a2f96462840a921f2f9455d48b38b421d0c459890e9b830d4c1a38aee97df1d0c3604b55973e0d3c5bd4b4396aa2d0a5efcbef17be0d2c5fa4db7a3562c4a3e3c3530f8e2c0a5fbcf3b15892d56a30837d06de2fda5a1cb5516862d12673d17506d1302e1878362959730ac600837d169d2a366bf8d1706e234ea4ebc2a513ae0d9a4e6c5390bb6443c39249cba4a64f1c82c49338fc212aa219c433202d24be42e8fe49233029415b489b9972090467347ad8f5a1242421c60701111f1e1b791008b4b510c0444105a212022608285a5011250041048ffc820b04143e388ef0b4a08240458ffc8bfb1f440b583cb031916968ab81050f8e210c49989cb250253cc2d282c50bfa226c49783571231272e9f9884292675334421c8432c3a455c08287c7262216ec3e38105108658748ab9311011a3702421c8430b7624ca4e2cad319160d5c63348438c8227141108843011a0a446db81069087271493888430f8e04148ab89cb2c962714110808100c221b407090d32621272e4e2924d1396023442149cba49a488c42149c5a7b624ce49981050f8e2ac45e987c722ae04141ab8bc6926704143e385b70e8619144e591df11dd1ab6356872491731d0c45c492180c23d4a2fec73d0bfa190a48bcc9306e2316a413cacb1599041641393ef20660412428c6550251209e04581048933088438f8ec310a110ce38f86ac8727225c71486f50e49041641381050c42126408393d727de0e4c134862f01ea3e8c93883d107ee3bcc77584331d6920c62d785448933041438e900507261f1c24c93f51062222a24cc1050c4209a46ea87230726582c1a28225271e2172082c921020e586c8ab81050b4616bc4908107019245d43e3883109320fdc1d584011322218448b8f0490c327146334499926654341c98105124209a424c8107017603143e38831299e168c2d780c922ea27348628257004e21848a0840707a2415c60595de939b24841348499299e09a44c3d27107a124ce082892104d2126408387c71062533c2d1863b120a100c4c38a8d07a120c648c893306fa20c2490d1a90f8e24843fb8e4a92430414490894d01ca43142c0822123520e4c3e3855b0c765a147618dff2c6a27347254921820a4bc43cb4843a5e60f4a082cdc10c82210caa3912904d254246f1858b2582) (q (ReplayFast.packedGroup 6 0x2e9e02182d124512e2600882b90ec6192445e43938e760e4a4dbc223024e48f41518026929f169c45e492da4be00a23b1c7631b96398c4a78e528ec7490c6f2892d1dd111ce5c48bb106e22e52014c1370052156c1e583cd2a121f7c2d3876308e626dc7a582231d3926dea848611256a1744b4290e7136d1d8e014855b079a54243ef80110ec6429c44b85d31e951d8e01481370ab60f2c1e695090fbe184495a951d27c617444db906f1f520cc215ed4572a410426295861080531f7c09b80290e8a144428c81e12b3a54841fc83ff12be39e421192bc816f108cb3440298fbe57ec01440938bee1cec0088392805354243ef81370a5e548401493f500f202049659545016e378c08485d311f24e040494109815e542435a924b1bc62e9c5d48ddb057a0e646e58e3922fe4c3205bd50920863facaea968501ca0c2c47c80b727d5024eb1c88df272a007c084820315424d62014c1372a4214bca8487df136a412401480930ba6471447c83312702010444f4093aa124942014c9b5026e548429795090fbe41bc03090431fd646e404886a70e3200a4022809328564ada049d0bb174e251413c8dcb1c86394c6fd809307320e943e18763072a4a4a50ccde312891f7e50c91f30fbd2a7e79992431ce528663ef8a19070607840ee83850e3a1c6438d9023277a063c4da8137181a010c5f5965f1bc222540318369084a251453b834f06b22a7c574837715f1344e217842d1a2530363ef9023277a303482583312ca60c9a606ca190756497a50cc7df1cbe4ef409b8a1924f25824a848c0c9cbf54244da91c5256e389c485921a981b063c09b94c5072a472250cc7df2a1226d450c8c0d1c4e4712606c3ab1e952edeac18408943304dc3ef93bd2a4258240c7801120de01848218feb1216468450c8a76974f37ac72f9413201128661d59659079e531420484792bbd28265d38a0908562eda4a2ca19181a286446c8944a4cf21e4212526190ca0bea92fc2b91c95496e1e68e4aa4a33d2c925c3c907ea3fa2923c71f0e421632922c357185948ee8dd8872a4532fac85850099dca490c72f47df906e04dc3ef90030b0215f41e695e50ab64f2c1a1833f03c6077c0f393f5061245dc17d89b500860adc7a5c3951c951f7e41b922920124fd4022856527660fd491d821f1e9636e43ef88bd0bf61abc90e806110d948ee804922907920fd4a2d83f507922ae67838de71cb63bcc7758279006a10542ba87b717f20d5c55c5009a01220da90cc0612446039442b5009a432159ca84821f245217ec7619009079e4fd42c593b3117948e69198e5aa45b09642a252299d3220dc022809100c20f242b289b5002248742e885d31fd1487e1ff85109d333a64a84957f2cbd48767618894a437412409b906f2446410c19383310a4e14c4299831d12a65b5c30852199e0e3b8495f8e5aa42b0cfc3558692a4230d5453b515f8d260cc2889c3cf00c602440218e988cdf3eb4a5a866ea093003c82447ab9f0a1eaa7a0d425256d0b1e72d82c71bcd3a6672d8de7058e392a3d5ce5b1e163b447088ee12a4a00e492243bf83ba510218bc30906c904de087813707ea0c5a09bc1370f52592c3c6810f240a17cc2ff8089136a0efc8e292b70c423d04323912903ce444c41b43bf826e0c5c1e48fe8862f1ea409b9205021e5424317826e826f1ea408792052a1202244da906f00c21eac04891c5256e0bbc02283bf07f23a647ee83bb1f16129418b8de71e0e3c1472d8ed11c223b842a681369d33043c74c83bf8112018404880450f521e348af89b5240a043c3d591c505de4adcaa385f30c0617fc008840908460efc1e74f4f83be071a4d7c223135d259e00a896692a718244a9449789ba125a3efc0e10fbd22fe00888be9147004445144998e361262726c2ef1e9d11ce0448e4c88df11bc23948b7a43e22da45ac0111169221635888848a8714e42a1486f802221ba427c011109d169637085a49d070b3ca0c4ac383e62b0a371c2cf1d0510fe371843e9bc30b446f0497581d225d2733c7411ccd24163988aea894b0044482406b80d612928fcc08700fe44c600880269fa300442a242cb85963f42847c2012a6921b69ec886c877f3e2c9f083be8f5702240308091075e1ea43d590bb22b53a66044806101220ebc3d489b52a720f3c008858b20ae577c2258904905f1e7c93847ab8112018404883af0f5241bc08792052a1200441e7858b2bbe241432a8330857b376c9199503057a1eaa137cf071cb63b841378e8e8f5302242d1810f0c7218ec9029509136a00443d491b723f224123d4c089079a0f2c2d1810f0c72156c31d92052a1226d40089131071607740ef81e11fba241449c882f0cb6423c247864705661ea44dbc3950f2f3a643cb8e568f530fe44db87a8a26302242d185b7021e18e42ad863b240a54240088905127244c46c5955f0cb60244020832ca26344c441b52058c0e043a0dec1c3037947e6aaf91aa837b06f447d51ab866243f60df81b911f53fa67758eb51de6172c7474fd9861a0c9a2f4c35914e1043e2f4810f0e7a3f4c3218fe927ae19048af92f1079a43f24dac00d1fb1043e320810f129a3fa48d5807d010a17a497883cd011226d487ecebb220926d6008809d0bd621ac4da410f9fd219041e589a3235646b403e808502f217a497883cd0b5e) (ReplayFast.packedGroup 6 0xe48f9810e807320dc014810f01fe040403c8039079200fc8d780bb07560c6476780f507ee10042018f071e123bac7798efb1e0a18d42e2841509660f72087c039021e063c014803f012201841e48d91240a0fdc4dd8fe9059e28626c8c029007e024402e806100be26d41e491b7040a0fdc8ec8e5f1fd1043e01c810f240a00a401f809100c2017c4da8ead07ee0eac1d68403080226ec825883707ee004444a87231b223a0c7b34ead80723ab4087c029007e024403089b51b72100c8db810f07ee548c4dd8a18a2bf1c8c7b34d91ac162864288873f22bd35be38d8384952b2a546c8842b1add393e01f899a8073393c0088029007203fc0808079007e20444cd4e4f9c9e47cc01c411f823e4d8290dc4a3079d393e01c8029019600e403c921b106d38c6a088e311c9d486e9008011005200fc185899aa4030cac4b28326a373032401451b3869a34022e5cef11d2e3af42e58ef8a2c338447708f0522c2396a759c4a50c3a1632756c0d3005100e6014803f00711e263cb8e911cae0aec7578eb11d661e24756517f8e8a57e28abc6dd25f145562b196990dea18422ecd3ff2abd17562ea85d8a2272eb4502842f1755431627791b29f7318d478447bf88421efc20f4f9990ca57d279ad5711e690e6e7798e8f1e0e396c77592bb1f320e6a4f4c11b296125be4f9896f13d13cce210841f23a607840f394509e4b1d1490f4f1fab3a582274cce9914613b56a628a768c17182c7144035807a00d2743c73b1c51377e39d8706934b22744d24dc586a60d1c57c4bf7ad52474a2bdd001091911be2bd8ee51e2a38542378ed497532fdc6db4ac9854248b240ac6a710d9165e5648ba88a3b31a456a835317a104de29885291e3d020635790e6805302041e483cd005204dc35a8f071bce3c2477585470aea18d42cb8819102a1e4c40f8fb91cb636e415c8fc70a3a1bc47798be587e63c1209bcbe5010200a48f98f0907920f347838635031e011409b809100c201747478273128a408c1d5842120960fccb464be581020f3401481371e0e3c2431a8ab995722b049228c0295734d1caf3494f96660d3467e457b84e63a1c7448e0308de3a5a254c8f91f550206254871d070a12a4040857b005204dc008894f25e251c47d594fb11f1253e04083cb002212a42bd8029129e3eac47c85d70baa189415f8a54929f00a41708dc48103444c9fa84a91cf21c8c014808100f2253c55c88371c6e102c43680a91bd912a62548be5031e4ef401481370796253c9788561285e408c838838523e60e0caf28e270e3226d40ee81e1288210944a2831f0642379c7848e111e1606bc376943297cb00a41e780631e4a010cb3149cba18a0b7244fc23b139512a601484a9010201e498293f5113e253c10f8be525e2169c2d8840b1bbe410cb1c89cb05b92f964a7821f0952227c9fa930500f2020401486c5079e40644b283212baa0b747c5963917c9377e35393b31e6621b244fc4a927ea01e40408029026e253c44f823b157216fc838857d29a92ae611d821f079e20dc2058ab9068621b4b32927095731abc35896751d85227e4a784a9260a01e404080291ffe08f41e78527081620dc44f80a921ae4324aee92bc913f20dc10f886d004e1c7c385830b2c8a0d9c81344a9805226d482484a91bbe4554021823b2cbe2fac44f806300be017490080af084a102c8ab8ab90f8e549433b9159a0b20b7255cc31f15720b728abc40b1ffa4aa416e4ddf895241244da8011026e20dc8aa80430476597c44f882300c6377c1e7515580520b8425450098c6a09e49a144a9805212a47924ac99592310c1a68acc9b8b00a48f38e368953010c9788039aafe024201bc037095100d601a80391b893d2e1be8b509e670fb44744e9d891e456274ccc77085e31e255ccab924a5397e4da809100ba4bfa72cc7230e42198c43c4ddfabca25346e0cec306852ec65e78b89941e10bc5e843f1abca0fc255cd5b325512ad61668de6929f00a4792493f945210bc62444bf881612fc208492d8a6624fa487c45d1eb9210e1b88bf08fbf2ad41b88ac48f8f243c6e08cdd069a2c1a232ce531cb211946fd40298fbe00a4a1787c70aca0f241e68045259639e4362901907fe19dc2fd83f5083e24b403c930527ea1344a9e95271572087c1688325064204a4421492d802202448aa85448f8f24b43ef802905721f1c1e785a70d761af4b4c88f9043e392a3e3c94f260a1f7c49686770d064d7401481370796406492f821f2b82031c45e83bb0f8d24b64a787df26ba00a409b86c512963eac2ad83cb0b4e562c982892d043e0b440638369171214e40e887c6974f0c1c23947c7971a34845d387c716852e9e21494c09713087c45e4a55929a1e5a4a7c7df14aa19dc0088029129e3a6252ac01100521f7c36285a714aa481c35088bc94ab1f7c7d586c50b4e04dc1e580290d6a2e9c4a68b891762597c02f805d015e109452a952520963df4604cf0b1dc211a47824a5594aa3b1c6068dc1085a3022606c42f1a752ec63ef86b500521b142ad85a71f562e9c4da801106520b5c91885d31bbd2e263ef86c50d6a00a41e585a71f562e9c4a6894b209226d4008845b17120b44b2f805f015e54f48ab831f02a60d9410a885f0356239627788e511792e262d386b517112e9e82489b5174e227c5c480412a49)))) (q (q (ReplayFast.packedGroup 6 0x97c938826102e6418a4dac0e52729266e43c841e932b30a44b3c42f144525461b28367055226323d4cb43171a1ea42ca83b691a30e34271914e919b40941b243b7876e343c1bb8d5c911751a44c68362898b104420584c51329042629c81088f2f13e420844738f2e11cc6a083771a091f2e28284108f57356c26c8d4c848333946018241196d1ea65a18b8d0b2a2e3a3cbc47306fa0dbc68d407980f22c323c4cd21171a10bc4ff41c1952a0704548842d1ad50706214842f14f106ee02081c1037645da3a9c30d10c912562989043092918f62ad85a71b9115f6b20863c89933c647968f291bf23afa222cb2f18fa31841be8b5e876f2e3c5cf41bd8df61bd47a4412385fa0406315945c8187065425c40b98776565203cc9e708562c1201ec1e31e9d00e63cf90568053004403c8029064a06f2014c029007a032c014803f0122018402f80b9007201e405783cb0d761af42d39049007a0f3447c86770baa030c1678fe881870ae43cb83b7064d02e603c80390aba00a43d485bf0afa00fc048805d079624b4933806100be0f340de895106420d0c05c8693277a20da05cc45b0172063c41b40b9928a3b847088f091da2154453b811106b22bda03cc02900f202e40808123037e030c82543b791d20a9418e40c38efe50bc10a40b9805200f40658029007201e401e80b907960f3401f9049012245dc02a805f00c254f409190fd2096030c4a882cf063e252c1b281ab09de132424440c38b4e16c435a82b9018614e4350878905a623441db835f232a56840d543b79f0a116c331847b088a101c4988413076e4a141d08e551c721ee42bc8752876f3b6c7448ee91d9a15e41db87cb244d1e2615c82d907fa1e5a061c5a70b6223a445e82d9054a41640d584ef080d01e601480790202048c0df80c28a97183ca8b44c38e3a144203cc029007a259c091881100f243f4061c0c32095048e0148039007a0ae41e6812312a20b3c26140b9817226d2261cee11c223c2c75a8f09007658ea1cdc8a509a5048e01c83cd024600f2061c039005200f415c845b01860e6c0de8951059e0c7c8d4439b805200fc0809049136a00e43d4892d2bca00f415c83cb079a51f44bc85611f190cbe4b7842f1635030e01c80290f52579401e83cd007e259c2a580790122017c06181bd063e08ec60b8383106d06f601e82b924b600e2061c029007e00f401c83cd12ce152c03c9177136a1ea449695e50796124424684c308b225e42b0812280f301e4061412385723e3201ec011007200f42d385b100523fdc1e6803f0246077c0f08101136a02448db90fd037a01841cd86bd0d7623e433b832f2d32498483e439b8052048c08089b5236e43f401c8ff70661048e09180790052259c727811f10224802091c039007a048c35e86bb0052259c2d38ff7079a00fc4da8091236e45dc87e81bd00c2067497f832f91f25a645df4123824601e4014896700723fdc01f80bb004e20441974123807200a44da91b71fee46aa01ec03900523fdc3d483cb079a00fcaf2803d020226d404891b721fa06f4030812325862efc1fe8fe88247048c014803f007a04040488061136a46dc01c87a9037a41240f081df2bc224b41e583cd2162474c17d872310ea12b420390351199048e01c8029007a04044da91b70f5206f401f809100c243f47fb83cd20920784af0892d2bca0f2c248848b0aba49844bc92c308b24a742ae8061243a5a6a01ec03900521ea4af0892d007e0e6c4b3803d0aba1a4c2df90710afa048c03c80bb22a2478441b4123807200a43d495e5125a259caf0803d0aba41c493092c30796499c01f89b5236e45dc7f4819f2d3900f6014803f00720f2c3d495e1007a02ec4b38079004e048408f81232bca3fdc1e687ab2586425c1fe84050f111eae01480390f52259c01f95e1007a01e405d8027079a0f2c09080c902460e6c49690b123a64e0c17d88cd221a1c7443a91ff080e0b14285403d807200a43d4839b125a3fdc1e6803f136a41248db917721fa06f47c2819f08ae3b847088e5b1e163bec782803d1669048e01480390f52259caf08ff7079a00fc030848f01220ccc44580bb03d2009c08c81230f55259e0f280ff11f50e6e014896701fe01e41cd80390f52578449695e51fee0f2c1e6803f0176009c40881210a96122c2ae83fb080a49849618ebb0f2d259e01c80290f525784af2803f136a412404891b70a0e0f2c1e6803f12ce4134248819f0aba25e4963439b807200a43d495e1079a00fc0309071129a02442ae80e50a96266a01cc39b0052032c01c491f8dbe133a1eec6351e1d00e6014839b01fe040401c803f1c2e4b2c8c3803900520f7435a96a11fea38447478f07123e396a197c11f065d385e8dc839a9b2318d470b47b38d1212421cdc7b3005200fc0488063079e00e41ee86b501a60fdc1cd8e831fd11ece014803f01220f7403180390d6a1eca5dfcebb22c11ece1e78db907ee0e6a1eec039005200fc0308091020247d4014803f00c2024406583dc89672efc93843dd807200a401f8061012202241ee83cf1b721b1473c90190ad23cd439d84b324324ad47838e5b20123c22259c03900c200a401f809101fe040411095d713350f7607f810100c200fc7c5927107ba05b473c87b287bb49c4110943d03d2009c0d081252d01043e7dc8f068073) (q (ReplayFast.packedGroup 6 0x5ea15ac71f0d4224ba0bdc1310ea243ac098818b045e10cc15a814702f63f3423887b7872a2ec2238d003210e156c9e5875108e110ce044817b02620ad40c58fcd045e10cc0a387b7072a256a3dbc751011218e4238c3fd084642940d8947e886704c415a86390c76156c0b58f91002212942f98432856b05ec459813103163f341178471206605a415a447188e205ec098818b045e1eda15fc2bf17611ede5d88fcd1d7511c60bd813103163f34117862f08e23ad47848e5b0f6e379a238c1310ea223bc7bf818b08e2268c87648ef916605ec098818b1f9a08bc15a47b78b8e0b2a15acebb29ed05ee098818b1f9a40440bc822302f624b426382b52c123efc43a962d206e0c8c3db44c784461d440c591072066011c04e8820856b04c43a8818b179a36f20bdc2230262168c2d7817b02d20ad42e9863b0c72151432d8c16856b04c40c5875101122f347e68089171105ee098818b028e04c480885af0b46088c044818b0ea22f344778dbd0c7218ec6e48fdd07a205ec1ff89910ba6151432d955f0c5e3f3411790a9205e559415a814f206e131c78250a982f21eda6e4c6391f16191c8e288df002a108c0d84dbd8262062c7e68b88979b088c023809d104221625c4c22f23ce256e9708a0e91df0224098818b0ea23fc4100919111de16bc2d182230ba618ec31c85450867196421948ef82d643344d184ad202e0f1c25f48b38262062c7e6817904163f8c0c6838b02ce1d2c3a09561125a053cad587b79d1e396c7858dad00ae48323a8c1e1215119c68a683d08ae7595c511449b878201ba238c089214a29ec85e90e4845f19c4098818b1f9a2bda0bdd2a9204e41641f98659241104c6117849b0ea223bc4598bcf0d8a1a245e58ab10d062f4439a86650d6a2e242cb8e5f03f22f549bb88010fc61fa42718bd10e6a0f641cf847708e204ac098817d02f610d44ad8dbd1f5a1edc5e685750ae6127a5e4c6a728552e263628689179607e43418bd526ee20043f484e30cca59dcaa7874717862cf4363895f02b604bc34a8bcd08ee4f4424f48ef845e38dc45991f311dd28be2178bce91df08bc5e78751171122ce24d86708ea3126c11787510e8639e480c95712c22165a24dc22f0936156c459810727f6100c72548b3945e23bc117851d17923f3410b88b315a52f26477822f15ee2ec2517d42f11de126c1179609277a38da477c5b70ea308bcb088e368c7b36b41388e8e842f085c708449b845e1d4424d8db9078e2bdc4778bcf171218f46e493588c7b2f442af863c89371d4411783d1076a15fc5e4821f1fee3f342b0810725c216fc4ef8a371472102c20881f90e6a1354214850f145e20041dc83e507c61fa451988f9146a057424d8435086e12345184bc987a21d441178af7179e2f24882954527de165c05796b524e246849ac510595ee2e225e4c22f24521d4611780890ea236e41e38af7179e283c21592e11792187c6b547518b6e02241e887511fee4b8450789df06b228ea3a8ce370ea249c488251fb95a647ec56a52299c6e47cc5d891c906b22efe5698ad5116710bc4ef463da7962efa2d0c42501de4392117c5a1001a1ad431e86c52d421a0c11792b524520f62117cdad1e0e09f478488b31b72396c017822f0f161d5490fc6350a3522ce6d68f0704fa3b849198e5b1fea489a31ec00d0b4222cc7a7863d1d6a487c914cdb92451487e90f90550582379a90fcf0b1dc215546d6803115ee495472d463d9e9e3eac111863c916722cc6dc81589167489c90f8ee08ebf4be42a2463d8ba618f2006c00d1b7222cc0068db923ce012c75d809d1e1216843af8dff1e0e18d455c902323e603526ffc55f20e11d7e3af8dfea453100c1ca475f9b7222ca006cdad0b423b843af92291f7e3c1c13e922d1bce0b1c1608df70ace3ad4006804d256a4adc70893bd0dba085c0d7883727c22a62916d0552471487e7fb921ea4533c240ac82c3059a3ad46f38ff907b13ffe9c490568ebf3ffc7478ee11b5a1d7c7834fff9bfe168459a4dff9e12056416182cd1d6a379c3718ff51c4e14a441b897f25a916862d08db902b222ce20182c68b4336b43178ee11bfe1ad42d08f0704fa4c6c28d45a19bfe00442d088b30a723ffc7fb84a5244f379c1668f089fff14e42d084a502b137fe1ec92271ffe00347fb8de70ac200442d1961105820b3441b8eb51e12174c95b86390c763b0c6ff52279dc2487e57b92388537044414d521993ba288c1ab8a16a40b44e42a252018a0e054c24851e1a22e366a8ecc5812c4d46e619691ab891a12442779000a353397413b8daea30f48f4193516186f60db4581514f8e4a232c35950fd802a06ac7b850b19d860cfa84bcecf11f141f635e867720fa3ea497c85d711f141f611185db11d1418e9fc902ea09b15ac7fa50499d9e402633b8f67802223a27a7c55d0d761af43418f689e6b15742df4f298bce2cea78cc8e91d9f175c2ed8fa89d7f368c38f90a69d5b047c18e4e5f9b720f6272ac34f15e5341640893be8ce334141ec466b8756101a28fc6710a3e19aa417c82f20ad393e82a8330966b2cd48014e3989de56e270bd2b501553726488958a925305544944d6b87ee107a682cdb912ad2efe5e79359085e562c50747cb87561f2a59ac57f07a12c6e252955a95ef36b413b8e5a952b21e400f4a79abba) (ReplayFast.packedGroup 6 0x39c6a1e918e80f301e41ec4afb9ce22bec5514e7186f239c2669c35119a53cfe66282951a353c961f7916680f316ec03c8f1f8c0e00322d6c5ad243101e687b807899eb33d41a48d3e9e370d441ab8cdc9c432a6c1a48b569c0338045694afb86f62aba574cae906a60d346694ae995f60d1c5744e17944a285c1b88a149c03319c1a48c48856b1a8c15a4dff96ca27ec2158b5c9b933cfc50b4dc583fa02526ded2331b9536de4fc8a2506ee28525bdca1713f20df451240b1816214ee29d8b7b15460d445cf4bcd8b8e49da5e5c1e723e12a3e1bf8379151d2f1621594c0978705f49054ba9945a28ec1ab89de8f371e6c8094b899c420dec5c4411f8656047c4414b8f9e3610425c4ca7306da298a567c37506f6340a309c0d30c252aee0fe81f313b52ace41c86b8925f4584589837515f501e603c864091a71d249b7456f847615ba3efc7df156d01e62db80790e9200440c788d30abe406c9d181df0c8620dc9d9885c91a701e40068ab300f2063c80d93a303be268c41b89870685220655d8fdf160e0d6469f48738cb211422f4d55f2b5516b62d683530bd116b64f3835513e9165e8028b0480f316b42cb80790b5a16047b7818d0402062cb53875120220224008800d11a6157c4d1888110e62b3c18f909304c242f47fc892f25c224f4a544acf801a4044439801111023dbc0c682012d4e24de57b8b42925f2d0488f837717bd234e2d785ad001a01e43a888d3269a261c0088ac92179234e99a85ad8b6e16b245cc82111a916b631e85ad00f2062c0a39011002200342d785a31c025a9c4d190ed1682447c1bb8bdf10e700449e38863109b0a942a245ad80f2062c0a396a72022004400683250646533ca86888106ce2d0a03cc5b700f1165e2d6801111721d0caac89a30c8640bc9fc8fc50d8501e6044800d2c2201e490c88370b4616bc4d192e1109a0f1c02591af0b2e4fe41858309009600441d580d301820fdc2008455042a225443684cb21f9213641b800d109a0f4203cc63d001a2bdc11c9611106e04142d180890022268c440859727f20c7c1908feb22d23c246d68f0b042e1bb403c89f68b2f18848dd8596909b0344060886d00da22522cbc86d003a21ca28ec3e30a15131e5ba8ca506de32d21dbc0ab1112234a03cc42b00e6401403c42bf81e620420bdc84d22022c4c1b78b0282632e3c1db4093809a37da006c00d02f6024c792813082f7024c0988745213e131c098c00d012604c49d18f1f02f50036049851d0e8a427c00682bf012614740c7917f0b2d23be08384012b79147615f851d1b72255c0068bd30126063c5e3813120221d44106898129e922ce62694f68a3b0f6415fc2bf012623bc09c81e103be063c2db935d2a1654eca07800d07560ebc20083f3116614742cb95d52986085c567842d13bd23be0068093057e063c6dc88ef1bfe533c5e395232b3a513a477c093031e00349d18e36857f024c15f8745213e0afc263c093031e00343bf81392a760f440ef84eb0b2e575405796b5296a5a0493842bf81260f442bf81312022062c3a8820d2746428484f80672bc2453438e842307ce3f82098c093001a063c71b400d812600340988f2507b2003404980110b6e04c42ad813907a2078415f8df71e9e002c9038fab2cd2423444b42bf802216dc2638395080a54ea117cdb71b8a2ea2098c1311cbe0562098d2271fee0562006c00d0262024c0088e5f11de05ee9dd956e826300340c5801101263f3447793a31e3d024e098818b045e05ec49b892f01262f1cafd8bd5028e0df459e40938262062c0a382bf02f624bc36285631cf2024c49b822f1541256e2f989c8925f24bc4798130925f24bc1178bd3126e2f1c0989011167a0dbc5e2837d06962f549b58bc2925f04c40c58147171224dc15f817b045e04c40c5895b02d224bc2b183230bee305a4adc93702f608bc4978b8912b624dc15f8131045e062c80886f50e020c8c1b38f0529de2d0427288c186f223025c4c937026208bc0c581471541256e9f88130926f24dc0088131041606340b382bf02f61d440c59011226e3f844ad83d90aca0fd470b495b857e05eca054937ad4e04c215fc1310316051c15f47cf8ea2441c00880bb0f9d0afe09882bf259e00440c5817b0d8a0c9411788ef1c3a4c42477cebb11de479a15fc17b045e04c40c59011241e0afc49b8b3d178e4c44815836f178924de907895b1d750afe098920f00220afc0bd822f031604ac4778b89179e2f4c59e94ed20ce53143328325029e2f2c27284771e12379c49b8e5a9713483c8f3895b864a24bea628c0506f22d4a477c75103162f3404e82090f9d1ede10588908867187c044957b231d0afe320817b82621d44856813102f610cc15f88ef045e062c4978011098e3f343db44c78ab6174c95a88970e761b0c8aa92f90cfd0afe219813103163f343a8822f098e256c88382be92b704c43a890ad026205ec477892f831600442ee8011231e2444abd48ef82621d4485688ee8bbb080405f87ce898f04c40c587510446131c5e685dd0402051444880a9116604c426388ef886608bc4a245dd82f616c4098818b0ea2131c5e6817b259e10cc1118fcd045e251447788df0bba469c315858103a2479c98848ef8262062c1178433098e1d445e68945116710841e3840a88e3088c84b44338b6e))) (q (ReplayFast.packedGroup 6 0x4e7c2b382350ea6548c27c84eb09fe04246f08611151e1c2c22b83168ea74a0c9cf823507fe4e9c2b3840507f200449b085f70dfe1be458b920d1d8625fc7a4833f0ea644b258bc011162e48329b0d283273e08d41ff93a70ace10141fc8de1274a04240088e5d13361c2c1dc9360a74f0a045f583d8a74b379c75a82c118e14e7e1199282a73b31cc9de939198e2280c1bf81c0a50710141ff8bcb84d20b1ca364b1797963702145c5ab07a6162c1454af195e22832547d28112332a3c29d4317862e1c2c0ab9282840f081c28080d312312bc65c6842d220d19a69c8924f13422bc4216939928de2bb458b8b150cd22c7a9ccc35728914e4692789a1085a267c58e4c9d993a32e29bec3bd2555335e1c2967d070531ce1c283830e3a41da638cc7326fa28dc2168c70949f335c6898a4ea7170eac6e9c3af29b92ed65da8dd2a70f490c6f247e183c6079c3f053859d864d429bcc02907a52e9609993e294130c1c501ca09174a10bc501537181524da60938026940728245018ba4a6c73d6c1e253618e9e0424a9086b31ed123f621788fca6bf0cc40dc81bf0282217c0f4802700ca0a1a906cce3249e10bc4d0426d84da25120e6c89d0399445688a81b524194d662e888eaa6a32f2c1a0534f96ca2d9c21789faa69730a45f38351157d4d1e2e993f722592aee0fc8aba85e70bcc9ca53418a661aac9fc53398b72219417c5337a376095c3918894978b08045e29069019a26c25e2c201178a41a48ee9335810a2472836c3cf07b2018c8365327a0e224b442753258052255a98ec95720e2533a4a0c94107b1464e14e865c843701fc12981710435460e0fe939e8b9f173c1b44a6394c6460caa691930e3e1c8c2e985b51e914c6e00d924ca6272df45d7834b17294c360b493059d86221a548c29f15214c0ea628130898311ec260530186aa0d3c52852ffa0be062c0428888a5e705a482f52eb91120632531d183049a0a7c16882870686021c4114a0da95227fc531836f14194b9e1b78baca5b70eec313841ea593066c05552279d6e1d6477a4f03860e444c386ce111e1611b478244279f161c34213488b8b4a222c12e85449ddb1e7c93892269cbb236c719c8790845130e261841e88cf38cc7b284671eb109ee13d8f0c9233246416b4a8985de097a48ac915151109ee6d78e5d04f63bb26fcced91e063af46fc8ef8a5833ad47798ed11bf23bea4cec11d133938962888e250a25491e9238544a57f214491852afa41e00a2955c8db0849445672e91151dc54a9e4528f52a5475094a2f89329eb7009c46d8f5a9a5f34bc537529b85464a6618791f8a52b236c454842090b70b5c42d84211e66214446d5293811a4a160458028a1831cfc8604b4d969a29826fdcdfb250a3832946c84f2206364a941d06108e511e623c923e89930ff4264527da26a11ca28bc1e10a2d229e45391aca4ef229c2274d9b9b3603ec6e5526fa4a63cca224c4491d0934be6978a6c8ec711a43b1525b84d20ae4a36485b8022494c054885aa4ab51ec2485179a152009a762d17914c1112642784491b2716e417a4a89951229f2548c24f004d2a2654884dd15112ee67628bb909ca13a46c9465988a24182260c659098146c61038501236140a628081ce923307348148918807300e41e94efd9dfa117677d845d1dc149467be8e6ca49702f40668026a48b3b8488a8e5aa45b02f4066922ca4731ea4a8f522d840221ac0c34e039c0648a60d78dd6a44f108420f80ef29bd4866570807317b148366e591151bc93a1617a81e503ce3a12904c1e503c2071a902c6c904cd47c62dc82f8a38b39748108ee29a5f10a42178a64884f49c412f858500ca109a1c3c507070d2cc63c481c0963310b4697496f92de2c642168b30a0570d8c0f1902aa063185c406462d8c5a1c9246dc0eb11b53cb6032842482671c740994e498e3a1632447c71b111d132672492430991280e2148a029a0347142554b35885e35fa4b6c96d0cc518b6820862c921f2cd41ec44c1a0a21304818890e97072e0c680837719b139f621696909cdf0df45d647e181561f82612d2f920052eee41e8706950b10b469a490f8cb240e2234ce7d121e11a4796490f921e3ce2530cc251825296638d91c4908730ac4218c008cbb4a74a5a836506c619749af46d394c2296454486d315092ece5dd84dd176539b600595809ccb1b2412f4e499cde39247368df91cc943163cc824a92d702148438027218a04a44b595ee834f00441b28363034e173a5d2ca09140e10b45d251c58e3e1c8c3564f2d88be3cb28b3c8cb0a894586a5a969708ad2ab61aa8aaca28f0c248be871f06c90c5e3728316a20f31d462f837118a5401680285979a660d642cb4bc5978a23727a9c6df09a52d065aa8b409247248c7a9510589d22d3a87ec28f00192d565aa8355068e2e0a430d0fd10c144061be8bf897c72f8c60750fda1fa355c1bf8b9aa1fb0dec1bc8bbaa1d734ec678834b1af93f868ea92eb0a891cc639886b8909b451c4268fe0a12f425c7fc50cd98ce322c1a58c48a15b20f438250a9904201ba84bc1471789423676190eca0cf442c5fe5033850e0032815d28906c6079446a5013988e31ec1a58c609ff3051c46e4bc5819a02f4410903c927b24f45e24fe1a28e48127efc00f26491476208851d08153f1606780bf1041) (q (ReplayFast.packedGroup 6 0x172a189d20f00220c7c83c8c0912450406119814508ae483c04785fb00220a441438b170202100c1fa83c707fe0b5c3a8956f08421d3c98c8ba68203051422b808f052216ac14383d1020255bc91590a107f249343cf914c8203051422b808f241e0a1c1e8806d00220c4c169818b05221d3c080840901520ca40a589c08203023c1e89011031616ac2fd8b170c1a521c036850b12e2112c22a84c120f20404a1f4313852216ac2fd8b17050e183416b80d101820f4429a92772635051600885f50c1e051400886c50ab616f42d385fb0756239445e88971f56252c18983b70052264c0a78542876f41541d5801107a20edc2a1832a876f0eac026831f0286198c3a9847b088257bc00a81b0862705141d580110d8a16f4189802900fa0edc16b8331014a21a21dbc40501821244456848886270ae40a286c50b7a169c1d5801111ca0f4418982d3076e1024198847b09650ede1d5801107f202a49548491077a24a2189c1450d8a156c2d385fb07560044a178fab112e481c16b840501a2034c92a84890ea646544668b30828b183c00885f506260514198832b2aa6159c82a8239039e1b141db83f5078e06d4a9d8a08876f073c1db80292a163c0a1dbc18b039e549410b8307154905161898011285e430c3628fab1296156c2d38649009a0b4482a831f119a2ba48ec814507ea0f341e38f7b0bf622f444b8663023a517c3a89011076d051660487c7028a11ca324c3132a763eac00885f50652046c32480470806302447e937d2af62702324c329062654ec36285a70ab63eac00885f521861ad415c82d70ba6387c8ca86490ec60fd41e683c7083e2bdc4a24ae98d4e4fe46aa801d23e10c4e00885f50bf618341ff8897240e1b142d388e915d20cc41958239232a0c4c7d5906117df1d4c47e4ae9802217d42fd86c511d216f43068897240e0ffc1fc8405285e2fbc02682d1063e16949a88fab12964764331811d0ea62ba493a802895d32ba493ac1471fcb2e346908dd7885e2832574c22f1b5a2514574827106e23f946eb4bef8022169c2de8897240e0ae41949195096600a4042807d290e1806953850a89670f4425994cf28d917d630085f50b6e225c5f7526d83620f42930c17b00e628328f7d661066126e63a286c6932f538ca7e497187f23d4c28542fd912e1b1c2d38996839b0bf44dc8970828b08040a28f81039a01f40c651d18776499a7bdcf811ef601bc4d25171a4124b222cdc54d24da166a861c5bd0d89358e6b18a81085a36027f2c0fb1a5d0afea1282bf02ad26960e78f7b02822692305c3571fca33a22fcc5f90dfe182a7f2c53b06ae49d26b0c7db1ac12f2e1118bca933f4e644cf4a5994b24ea27c7c6e106cd3cfe0089260824b1154092484b8022212a003c2c3000d3b0e07791709d1702fc8e84a8980ca2a22726c1e51c993946949944285e7175c17949c1844a270270fc2231d1536fe10f8dbe93af088c4eb4dc78dbe3f923ddc45b23dd113e295844e87230e443dd48c5844623126c7c7231f1d27362eb89cc8007000c3204d618d4e3d125e5ce51287126ce11289b29767363c70f4903844a371a45dc4f3120512be25788ba86d753c4a774125824a0daa5d3c65b0651234694f88d117652bc60e391dd11ba066c99a476f862225420aac45702aa1526014800c88af0554014860d08ae100c4a044578ede115c2a482d127151dbe0aa802920461d5e97085ac8a930ae416b845707560ebc1fa85490eae0c7ca2f92c08eaf152422b83ff0756183c3ab818f1e051d5e78185110a261c640ee83690e1a2e9a2a4c2d702aa115c1fa83af07fe18342fd80112a220c7c8119385106d115e30681550052250218bcfbf0d910b1e6468c8309c22d920dac99b08420c4c46d415582aa1d5c20183f50ede115c3ab81550ede0c5c1fa83af08060b1c00881b50a225674289871b1bc207740f080ab10fe2a3a0dac75702aa1dbc1fa83af08060eac1638317036a3784781831f02ae4d1c08b879f0a9106d60da8de71d6a0b049a7475782aa0c5c3ab876f15e230247858f050dde4ef41c195211bc231f40ee8e1f19ae3cfc75a476f846605523abc31702aa0b1c5788c090eae3c2c7828ee1063e15543778e1103661dbc861835717292bc60aa831708b64fa418f87579e163c147708ed10aaa1bbc3268756858f408c0aa8567062e08cc5d29523058e100c1fa8f7b1f02108c2a4c2330ace004490693a50ba64c12163c54902aa08d4a918567062e0b1c1fe80bf274e3024008920d0e1614d419cce5d11f90b1e0aa83172a463e040e7831f274e0cf4906415582aa0b1c9c541b59bce06d478242c782aa0fd42018565062e4bb47bd8339174a108c1638c708673408c0aa8403062e3e049768565002217ec145d305241905565e5828b1ac23f7c0aa93bf066105566b0828b17960ff418b8155031e4e720aad3e902aa381c8c88489214a3f7c1348af106720ca2578c0110a22567438c871d06d23d6c5c28af0867319847ef82151ce251b49068339251e25fc22c875b170935865e5831725da473c05f902300224d7c411920c94eb47e41e8428b97960c5c2fd860d01a6034406083310652537408d848923f20a2c8ca48fd9ac223f453a4b178ab624923a9d37d1eb50c5e1fc840525064e7c18b8457a77a063c6398de127490c5e1ff9283274e) (ReplayFast.packedGroup 6 0xc5e0e0866711f90c4e38f8d54815740443a880aa85175a6431641eb89de467a080c1012119061e7629105185502be03e818680d3183c03440a5803a214415b4069814a004418980af00d20a2c45e8657064e07ac0a5813d011e037c1278a91004e030416b41eb8626029400880af00d20a2c45e86570ca640fc32886550bf623e453185f50c0e158c0f5859b07ea0ffc20183af09961e7c16b829f089e19a20f5c313014a00440578069051622f432b83270256194c81f86510caa298c13485f50c0e158c33282b920460e140c7838319ae1c9c38e81eb03ba077c0f082d312e2133c25584c9073e0fd42118a0311fa07041c6847706ee1b4c6898d1c851716ac103c251051101a60578269062617ec2fa8607014a158c15c8011062e081c04788c901be425c3498ffb0ca24d34133924d00d20194850874f106652fc761850b07ea0ff42644207862e02bc18985fb0bea181c0528563002215c445e86510ca6195c193859b07fe100c1458207284a39b43259230851700441d78657064e194c32888f90e9e12cc2f08f81051512ce329829100fe0f24259464b90a250ac8fc826701bd1786a128e6d246217a4428942b23f250fc06f459b8626496c0574571815e09a418985f5014a0ae42b88ffb0b561ad4783859b1cb513268e288d1071a445218bc3130bf617d40528563057250bc811920f07061a4c91f92d703ba0c9c9e3942524620adc20184c8815f0c4c2fa8607014a158c057864b07fe100c16b829d0bc20c5ca96956f1fc90c5e05285630bea0c4c05785e10c96100c16b829f0c0e0fd43cf83af0bf6004418b8763117a23e432886571aaa20da3b1c02900223fec44b89b90c191786a1786931ff64b5c2f083268c9702bc00880a50c0e17d42fd83170ac61f1c33b88f90c96443c3b18f3e8f8f02bc00880a50c0e17d42fd83170626158c3498ffb25ae194c193903f0bc2192c9a68147126a378c5a1464b8bea029400886070bf60c5c3e345e1a046483c1c18e271cda077c79840af8022029430385f50bf60c5c1898563015e0fd41ff8403075e0b5c2f0889711f226e496d860d005201f4a968fd71c6a3ecc504460d92ae25122f0c3af00221a4c7fd923f25ae194c9a084cb064e09846f185e1106e051cab78b4d1e091786811920f284a4afc0ab4317862e19dc47443179ff6400a057c3130bf6181c052856300220c5c44b942f11f226e405783230bc2192c84a858b20de0f4a2f0c0110bc204f40a58e790ea6399450c40af8626181c18b942f002202942b185fb112e26e447c85f5064e1834b8580af178a421c2398b4308aa53aca8f40af86265c2c00885fb014a23e4a17802912ae2d0c069803d015e162c9bc460d857250bc2f0818b2446378ca3645e18052255c3064317862617d430380a50ac619942f086931ff648fc96b865126820c9c1308de3062e248c41b911f298e051c80b872b16862d04ad9837d17fe30145f08bfd2aba1a7424b4317a046063c9078383284a07749e3923107fa31cc4a243138bf6181c052856300220b541928317112e19dc47c88e913720c4c1fa83ff25b6073c5044313862e50bc30380a50cee00442fd88e90ac6225c4dc82d506420b44434831320320d947f24869814a08cc18b80110bf619dc47487c780520f62306d1891b9210bc9a14317814a0c9411c823305aa0c8416885fb0bea181c2b180111ff6400c18b83f507fe4e140e7860d031e335c9578c73128a098413a43178c0e08cc05285f51ff6400c2b1923f0d260c9411c82d506420b443e388691d0a591449a831707aa4d34b2f48698b4a00449a088370626216e91c84728f8f02942b1860704664abc4a046f3ac8a0f4a2fac607014a158c00886890cfa17d42fd83ab117a1f1c4a086f3029e00a23e3cb1705121d8e2c583ce8de717d419383ab014a19f434486070ac600444a0802900fa021437982d70ec6122c9b884088ec702942b183ab0c0e250401495bf070e004445e845b05720fe496d8dfb140606bc9c38dca8de710140609369091519260a7906c8beb029433e86890c0e158c00882d106420b541198239064a17ec1d588bd27ba250401492af20f217d41fc860d860e2d022fac07d07564b6c444818903ba0784055896a8b971c6c72444c1a5c22832259c85b0bb1115e39486f284bb0974436444b88f204a21dbcffb247e3d4a052c60f0c0e0292189c201028e2bc20d3c363251226320a2d641225104064819078814b051400884570bf6183405283ab1326053c8d5908714b102960a28457034e100c1ff83af2ade54b4052810100fa3c0c9078011063e04f401392891fc904060d383f5028a0ebc20184570022029416883ff2a5a483cab7818b0ea2404418f813d06c602ac0138ec3166102960d38403028a115c1d782d706520cc4080807d014a2702080c14508ae483c0d383ff080654b41d783f50202183498e901106620ca408d956f128a55bc0088e5d278e3f920d3c101028a183422b8941010a01f40d38de10662004409e80a5004d069e0a28457020200440d38bc506624154189956f1e050c4ea92920f07f24bfc285929d08e5069e0a284570c1a04044a0807d010a483c2fd82b9002204f40a3802701820b5c189831f07f241e40d38e9d076e13ac9609051125a4c0a1dbc0110a16229486b847314ee0704a6286670796)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4bd418080890806561420282e506b722dc57e82fa8603159c82a8109256a100c172884e826718849f14101930a10142b380110202219433d813285cb09fc124c28107b1040602492f505f247c457e958480ef2594006405785724bc46d68ee100ee3f34192831f05023c2c7688e8f0aaa193419a8057100a1ee47ca810d04920c04afe82e306b644b475a407785724bc46d68ee105ca0a040808e8f00ae01da172c2b9022b4bc4006410185724bc46d68ee105023a3c74f82172416042422d95251e9e1ba203bce1105724bc46d6800d042e0a0403b8e8f0aaa482c785846b0e023c12078c6b9107e1fac3da8416804b009454d80f116ca542c5b4818f16b60d5459e834b24562d5a078c0251536022c4fd850d01e210bc5b3408d847e0b92012c11516ce02344ad8b65004a10bc21489fb16ba04040738f8916d51f2e7cd8d60822b256c078c08916ca009446380f11bfe0ebc08091691eb63f7c3e5408d822a2da40468f46822b2d7c46383a3022a2d7a046c08d277a2d6a046cb1b0b7a2d7c5b1808d22412d7e5af8b6393f6256c5b28025085e37fc5b381011eea1f2a5afc95b16be02245b38b65004a10a45ae810101ce135c7c48b6297cb01cc5b0c0291b592d66861854892b7256c0c78b5b02f20d5c71081db16d1256e59e818f06a62d6a405c3b91f6a56bc2124025804a022c5b0880b16ce4e8c6ff480b9d4a009638e895b004a3d12109c69b0d9a10dc8fe87e9101500960128b6717ca256a012ca9b12b600941ab821316b5009639188c716d22d6430d861d11f20092752c08b13f63a945b0c72323162d825accb6716b22da25f2cbe51d4b10b45ae4b5992b62d645ae8be58d0a2d825acc95b26ba10b44fd495b96ca256c5ac8b6696c3187c5b38b6116ca256e21789fb01162a6c5f2895b1ed92d8638e909f15362d847528b689e8b47fc4fd4ea586ae3a925b0cb610e3a427c54d818f2a762d6c275936f16c62d7c21b8efb06a6549c9e48b3c8d0b0ee43424ea5831e2d6a5f2c50d118e2d645b3842912222d725acc0890c3e37fa4adc08916ce10a45ae957316b6256c58dc35716d1256e0448b6708522d7431186270b7a1c7439188c71e891a1638e872326b515f686f836882032d9408083e316c60f944638be501e22d9c39a842f13f6022cac5963115360ed41dd8b6103f20574287880103aa1dcc3f48435086e4d945af8b690d0a1234095817f00e2127e861800c82032d9400f8423083e27ec075842f16ce03c41d783c901aa4b82078cb65011237fc24f8a9b0c3e2c6c08085bb001a0f2c20f83db07c60f940788b62820345a430f88c707b20f3c04783b907762cf40808b6912b6556a080cb61076a02244fd81fd118e211c40087e922160d545ab8b5b0e9615f42f985ff020103c630f808913f607f446385b70b76168c2d78b690a8a003404283cb2556109407893952206211c5ac8ea50ff92c6e30f80890f9655ec8c78761a36e062a24fc0891bfe27ec5b28f750f96187c58d85bb22520f3c5ad83b507722d840ae909110021fa424f93650d2a1d845b44b1b967a2c6c1e785b706b22da258dcb3d0c3e231c1dd835916d22c6caad85b70a7227227bac61f01ea55ec8db80d5075e0f642db85bb1edb2da47a3c35916791f2e26a861f118e1f2c79ec3e30812465c96d83ad0dbd1f2e5b18b6b09ae180c3e58b5e9e6310d47d64f27811643d47934f2da4da0f62793c029020d3c5e48884249e074f6419f86570a8917a67d485e89d8b3eac9e54037806a00da752c7ef21dd377639d88ff0bee3772530d37f15a505de10a8176830f061c53047058e7a54343824ea380f6404274fc28500f129ee1778a7a9d3715148ab92d49d0b14240e74e7ba49a3cb413340f380ba03ca104c2091d3e3d1a52cc1e514b11cfe39f84ff0c122eea5f0d06717c1399662f842918d1395e38d968a9c9338c46298b8a8bb70acc15785db1ee938d610890f29bf723fc6ce4de59c1206749174ddb880610040024ae995d235741bf8b9e9b97007418792b69b7b4f146344c5388522e1e6298dbd170e0db45c94dbd86e60de46814c51811602248fd46ef8dde1bc478b47cf9e1e1bb4788457598a231b2104c5750af23a8a045c08b04121f3a6d9c1652cf1020619e8081212534be200870c8bf31c042fc465f8cbe0a4262ecc5d1a7534766a08cf706963612689c22100da009a632d3b9265e21e22e7c0110b9d317669484291a79314e62f8b5d06de314a003c0071b6516967ce85a4978b153c9394bc182d606225d3d34725692d361358e9a96331c7c38c915495e3457c8494ae998ba0dec1bc8bc09523154c99e8e608b4b16942a24a6380220d9cb1792468beb39ec1358ea4858f2dac16341f783ee17d24c6c1f7131a07d45364a578d3a295a52cc1e70252236a50cc2a505b1261e4a689869127224ca8d498d83ee17d4586497194d629b426c8a7292d7319463690dd16b5240e7b6944c80b7016c3268390800f36846da80071b4923969358f3c91933ff4954870e87330e64729854d1dc922f600e84431265222693c815490d309a484d48339bb6445c72b47c7849a469a3b1c5f7162d1b4e1dc899a8cd336f46f2464b9a5e4cec2178b188c5b104c21845f583fa3c9a2f0d1e11b4d166e2848dde8ae31c6c84f44c99b4e03ec6f244b3a5be2a8a23bcf831609) (ReplayFast.packedGroup 6 0x4294a0a8fdf00221d4c7964705801a0a3c38280111f2221246c78e311716462c6294849802210146ee8c0918aa2304989424984920032382c6030e091ea60038339231e5094117820b041a02640238e071f660c7c741836300f21ea2117c22f000e0ce48c78099008e381ca128fb307a108be0038339231e50940238e07013226047d98ff1001a0c7c7418363214a0c941c1822f249a01e414781b12af61c74a0a909f0f5338c46eb8860867306e4003831f0f520e7470481bf038a0c9419c80050282054c008804710922be41fb80bf004e019c7f44af9a04630243778d1b1a820db463e48b796ae01e2424c047037205040df801110910ce619c804720aa05040df81b9002222dc14788499ee2212219cc007008e0ff42b384030282054c0a381c5064a004431d8c0915f20424b41833895f318ec3e7c88f214e0552377c6ef0f9d2bce0b8833c93bb347c1a88cd4925f149c11b8fea916f06e40a081bf002202fc42f489b8c9607041bd8c70904f24bc41347a98022001c0df81b902820c7c02387a9109302fc01347a99ee2506cae888b6896b35bc6aa40078466001a234ced306ba3ada15ac1c5000908be85d808f1fe2415c0d8828e800f011c00882cf04760c7c11784b501a621242348029000e0ad40bd8b4324c20d4c6d28da106ba344215ac2d5064a0c7c117804711ae03046aa4007808e0044167823b063e08bc25a80d3109211a419282d50dd60ad43538d55284a116c00342b58dd6011c00882cf04760c7c11784b501a621242348029056a222c5a187a924c236c2445d0712bca42c22d2d08916a512d67ce888b12fd11a644d83830a62077c60b422f863e212415a82cf045e408c0c7942f277a12d423485a506b20d3c57a89e3085e2bca2d2c5a513ea2cdc2178b328b4b0d345c14469a696169423488b992ce30b22d2cac1085e2772234c351211610bc5f4446388c62b145f683511861118e23191b31675118e1ac834f15f108be11d82d5064a0b3c15a8849063e034c1178ebf106d08be11780290022011c23181a70b4a0d9400b902b0d7e20da231c01108c60fec85188370d8a3b144a585df112e198c47444638572011c003845b28be11a41fb8df90dda118a003c02916864984003489b870a335c18f871b27f1212618f8849056a0044023889b0ac204f459885bf01821d4445c4b3180220ad4424889b008e051c90782cf064a04f42b082d51d7e40441b18ec52a162cc4abd937d201d226e19286c51135118e780846308be3b9c2008f0e91372124167901106c6483c19294c51136376c0a381309137531480883630ea2483c0a383d52c8a41ec17a8dad16ca301444d827d1d252d965b2836f16812d965fa834719b1212606080110e8701f480742b585aa190487c82b5063e0b3c16a8047027a1d0c2c08849217a439400a8e528e870ad402380110e860f343a880c1078e42a4807474396ca01e215ac2cf05aa0c9411d8233005238f415a83f700f10ad63a182b50d8538f6119823b063e0b3c16a96110022030471e4e53934635548ec8621205d38f6014804700f20fdc41b915f1aa9190e31d86429c43495c15b4dff9ca201a231cc71d0e4618e480f4de18e9242da235c0112459072e708846b1e09066610080110396073c80a809b033200fc48e4d61802208046b081889b9700443a989449ac33f146f84b178402051c0c487992155014e1d78052921f40f43ccc0111f891786008885f11210c6e024833085e7107c1798420851b35fc6c1842f150501d6146800c80ab0154949912080ab183c949810700ea4a4c1d5873b0112243c94980750e3a031405d80110bee0eac3a0873b0e32116c04582690b562c5c29a805500ae4a0202ac0c5017614d4134917500220a1c02a91cb256e093c18d836680ab03d4864805504cd01d694990f10022156c282857f1775015602a8f850bc201d498f8e528497092c3cc92ba9797240ca2c4b6b861a4d025b4c43709ae07548484b67a2ba40fa5b2c08b00d200440c1818100fa403ca1e8b63a86e0b725afc0691d7d2a6e54d8e1c8eeb05740f684df0e7e04bc3ba463b8b7618ea32dcf0b1df6117c782463b8b460224034863b0c72003497884a50cb6557c1944b5d8d4e4b4209dc08b02763f7a5adc21f047608e414f831915912d5e97886408b3300a404580688a8f151c2cc911d1f852cf613f82e0963759448fc4afd846600a231fd3d50c7d2a6e008873b0b5216cc85648bd917a449a4fdcb232c0627aa46bc71b11ad271e03482e093731bf437b868325f216fa4c4c98901a64c5c1928e849313183c4c2c0d305c1259635984511311256e1198836918f0a24014480b84d24c922face3d0be91d7e148800c8be31cf42ae86f50be218e44e8875e8d0b1a14405484f817e208a402c75318e11dbe4dc96a1112d1cfe0ca908085cb5424006413385ca3a34310856702660044432867b0e421c7438385090c521cfc8d38e270aab280c325837918e10b96172835b846a010c00642e58ace00446fb928d05ca1c74390886502660bcc33d83110e0e40dc4a8850503c60cac751925085cb159c9468df7116e372c2b3928d0ba622dc0d090371bc2005c0088951138e1e32080c5670022415402482e5020258d42e9809d0dba0c043b59585080a2f2c1ad4301849e09443b7854485cb012482a85670266)) (q (ReplayFast.packedGroup 6 0x3c9c19c80692662174c2e685a107961c9c02b864c8e4f0e54326c217177d16861348f27083e0f4414282830af320cc63842f39bfe582215bd1d311be0bca116c61f23a616820e4c1c9227a08b2052c0110a8a0adc37080a48aeb0a04838436380221a9c4bf96e12856095434386771e4107be9d1818f03de542ca9195bf06c62ebc5ca909f0e360d54989932116910d8ea8592032a4656fc1b18d85213e1c6c38c8d41069611cca158cf686c756fc1be909f06fe31840f792032a4649f210cc37d1a5107be10c950b2406548cadf818f2ade13ac0f78baf172a0d2c5be922b06aa2d220f7d09f0e36542c0f78d411b0a11cc1a5917d19ed07be0f7837d1a7107be0f7837d1a7907be216909f0e361c9c0f7821d86fa32ba0f7c6cd032a07bc06c861708e60df48be8d2919ba1a148cd8d36843356fc04592031506548c502818f06fa299a0d8c04f008e104207fc8752701038e14e836303ca2d9a070c0cb03c2039c0108383043e0124438814101ca079408d839d004a02245c38e3108522e2c871805b95b215d202cc2811fed008615c899f0042039410f804910e2016407180ff01ce03840f3892f047a0a0402d825527663e7c4eb83c524c9016e0728021249a267c15c804901c624bc11e828101fe0f5a02cc1e51c120c2c7264021933e012415c80592c5603fc01081e1133e012415c8383043e21c438580e503ca06c4070966d06c6039c064808b0a7602244d082b9170e2e1481d83730852446c4ee946e80b306c44cf8049057203fc499823d04d20a3c4d783c707ee016c02c8ef280b73bc47958e9700b63b6202cc0590a9e086202cc05904333bbc76b8e95082a016e19a8bec80b3171402c8da91b4a367c20a8579043a016a02cc0591d1e3bac2bc82191b42193476849af8572267c02480ff0362087c438870b126608f414785ab004226bc1e849b393663c6c577834b160d26ce67a8b24935f267c10f804910e2038c07f80e701160f144d79671042e54945778b0706962c924d7c99f043e012443882b901ca03840f381e103ca0504af5966d06c60e0c46b8b84926715b46b741b1933e012407180ff03ce07840d889b307a2039415c80e1055e0fdc7f441b1933e0ae407f81b1051e397a0d8c99f043e0124438812701c2038c4e0832101fe039c0f381e1011606c41e38217126654944f489b311ae250a4cfc99f01fe0ae400680ff050d267e07281e51d760ae4070966d055e26d40718e4d018a26ba259cf931a2511de4cf8477163907b60f6940709650b5e16b89c69ca71604831463f8c0618fa71ec8db084137e6044808b1581376679b86ed1e7111b65918b1508522c82230c46708da11847ae4091a52602426ebd02711be56cc7654dbf9f7649fa3c2c7850f724ab26d0c4150b8a0e426c4c19d073925064a08d6f8ac20f626b3d2371fcd347e30b82ea9a374a4c0064cd58b7a4cc419186c485f7443c17d42658a664d341324b6584662d0a227c539089d272631d89c895371a0c54d47db8fb62d9239fc7ed2619137e26f873e8033006466a4c0b8b7a3762598d29307b1138e2718b3082030b540804037873e00da4c6c1a1181507de4c6850d03ed1dae044876a83ff07fc28694170116460a08fc11f0661275e11a8dbe8f131bac3c4422593ae4b0a0dac22503693446134931c99b34f649a8484dab124a8a404c03f25291506008884c889f1504227472d8e5a202266ac00b26f93156008933892a300444a848cd802223324d3cafb134d2b261118ac8913f227c46f41bd8ac606f2629c6cd09b212da5f6d0c52561200e27a880297071a04aa042d781120b843b582d696cb1a9c43f4b578e8a1b1c8bf8f5e969b08ccb854b3183f202524c9c7290d3a1c5a492d437056524564d191ac83e316d449241ed83da07bc0f889e68ed74a4c48a8e51001a3d342e98e51001a26d408581dd256a1dac1288e1f278e58d487a49158ab64e6a470c04729b9234e2028f269183039479f48b784d200a2424c0fb1b6120961d783c911211c165a68e688a9b357c20292088a43141c6af44a3a34e162c8e94433833e0f8cadb89908673158c0348610859723f40e084e309ba24546b3842d1b1109269498068845f20947e141c98a9a18d429082ca82bf104c0af414982924cc20bbc1e503c20722035d07711c1001e0038339231e027c04c90a5008e381c18f8325045e264c124817725e24b2c4248705091222dc2199611042a0f3c0358e7082ef001c19c8325063e08bc4c98249231e027c7ef80471c0e05dc27c84890946212627c88d3116d128e4a5920700461344352845882ef001c19c8325063e08bc4c988492186001c19c8325063e08bc4c9884922462302035c06b094605dc57cd057067d23060038339064a0c7c11789930492463c04f8705116f05542034705800e0ce4192831f045e264c42482370492463c85184050a0a1c12424cfdb00191c160088705116e4e423d4c38327fa0e12382ce592af509261d5822f800e0ce48c7809f01320c7c0238e071d060d8c1928011284a3ecc0068237045e100c2008ddb15e255bc12482810c820f5c92691a1272109260038339231e02640238e07284a3ecc117809f1d06003414783c71fd108be0038339231e02640238e07284a3ecc0068237013e0c7c7418363064a08bc0ef820d04161ea4124907b0e0a) (q (ReplayFast.packedGroup 6 0x34c6aa94951cda0464428860b031e22d4267885a8c1705ec09883510c15068604e92d5278e4cfc0ee81e5034234148f78883203a3a0a169ce6f1a790a76006855d053a1004069822320923fec2df957510490a76824855d1ff601e42df4261813a088c45182d3008e208413d900f10ce09844be807d21420a74ad5892d0c8e01b41e88825ab5619542ae8ffb08020fdc2658761871a3c1214ec223013a0b4c3b082cf1146403c4338261053a01f490789571685098643382d30446027413d900f24f6228c3b082cf24b201f402383232b66403c4108ffb05724284285838d1156098446883ad0d263e3c0ee81e5104a01ba468d4cf238922ae93d93b320f256ac2b489572389219e1698223013a09ec807927b06461d8403d944501be56ac127925920223e3a42dc38d238909ee3b082cf04f64e841118ecf0cee22aa13dc2d30646088c83e809d05a6088c80788d1013a1d8416782d3008e216c43386b51146483c15c822316860a94ad988f9126614540c383c304f524cea85850a91a30b4c03e809d0446403a433c0e312ae018412f89c12129216e45182d30ec20b3c14e8323212a216c0718957151201840c1886690b7483c5a142d383160274111803f1042417c3b082cf064e00fc04e885b0446195c03e802711860c3c16948c384463c62169c85b0116228c3b0920f05a639e4aad8fe4916b142c1fd839a90b7062c047876111460b3c8f785690aba03440c58327241e027416982230c8201f4013830f024e216a451c0d30ec10e3646891ed071a35e42738d748ec3088c3b082011f8a25223b0c08b013a46443b0486baac63cfa419c3071bda0092262d2cf269a42541859621106621ac2c0894d11464bc403081690022443c1988fab0296060c26291f09147004434388f9010a3b3c62a486b8d4e45f40b4909528ae1b141918fc100b72e1402d4833801a335484a413384fe04ca3adc1471be1016e02d80248e4f2194864425d8b12097233fd2931f9511be23782888c9b19ec34685448b9716f44af459993b247ba262d4371721128e10089c288df0b4409943878316020c5c8431582d2230a154cb4d28d2403a007c00f062a355213ac23306c5070e82c84a311bd038e6f181c304d209d401480e31cf20bea071c2a904d209d4014808b008658ac03483210386038c957807d070e0bec2628641116a3f92154c27504d200a40e18387234e022c15481e10c8e3b52154c275008609a401481c3055236cc6c942a984ea010c1348029038601f42cc846f00220aa4410818885534cac154829f1146531481d4599802206040c1813d201e50dc6c9446f84d24abc13a4387838609a413a8029213e1c7417d41c384ea010c13480290022070c6dc838708de16641068db3213e3de448e459984d2070c6dc83870ada09d402183c90052022c008807d131e45ec9e3854514c6172c190830f1c52531401392fb14ed11be2378640870f11bc320846f070e494c134827503864abc6dc83c90052022c799807d098a16647f2864b16be48422ccc26904ea00a4045950b240604c45068b8d085a0d54a60446f84d2070c2cc8db8870f09d413481c3255e36e402183c90052022c00882dd000e19041c3845b01a610041fb80c12ade01f438688211fca009c1908189229607748d681290eb6549a1c3c2750386190413480290116001c2b692af1b72010c1e48011070e100433f83f72ade3f94347867b133623f21c3c26904ea00a4045800703864abc6dc80430d8a531433f8ddb0261070e13482750e4e11bc18f8029070e483c021823d0a561b14a6281c3207608046d98946838709a432683870e4e09d40218df7047a11bc18f88330dc654943628029241e14ac045830f06124a744918491091a1164ae38bc103ba070ca8a83692b0a4e44390957a90675314362826904ea00a49078df120760c244598f131c2209cc9148b5488df09a413a8029070e1c9c9078043047a14a46fb808b08de001c0c08183028e1b14a628925207637b483f91e88e872a046c0842f1af91c9e1c3827504d200a40458727000e11bc014807d0116001c907804300221b14a9280c1004e27a438589228e4f09a413a80290e4e022c03489ca8e4f09a413a8029070e004436287430e4e11ba3a1c029241e010c18f95250612248c246808b00fa01a44db82dc8e4f4a243a145998b3209d2262c04301160044100867f000e06045b1886a870f193413a804304d200a4192856b2c56483c39384c5106609a413a8029011624cc34995bf070e3f92499c08b2a1635847f248338e4e09a413a80290642010cb15920f0ad60c94326808b00221a0c1e792030cfe20cc0608821031207844978a7706aa192a497c0b91c6520ce1348275005241ec5aa8e0304e63c1a262c83304ea09a419080432c564a24393856b0052022c008871f0e421b942a2858d00c60eec0d380690dc61312419c26904ea00a40088043125e5702393c26904ea00a419080432c56483c192864d0022194c32a86770cfa19ec3938833278e24be03e898e906700a4907885b00fa1732393c6e306ca034c42d467f802225da326c275008609a4014808b0c8201a46fb45cd8402228a2d0c55b0d7a1aec2d496990cfe3da217ed24d1f5a415a02bc70107f21574242848308b6101427c801100ae1af435d969905f9015e31d82f304d2) (ReplayFast.packedGroup 6 0x166a04cc467056a19fc06789890d06026400890b9037e06e402381e9109e4a0204cc0e908ce0ad43e785630e0200440f281e103ce357c04c85f702824c1442f865e81d30ad43e787010022081c07480ed22d6357a103c467040e0ad43e785630022201417c446780220ad43e787010ac6073c7c0887d08ce0c8c067898921721a0c0a89281182e0cf42e8825313492096144829100c250d2233c2b50f9e1c0423381ce819f0ad43e78701019e073c1ca846786461f3c15a85630dea1bec4c48011237a4d1c2338725100b19ec43244678ba6158c391865108ce387a067c805056a1f3c008853d017e033c44a853512a5201641282b50cfe2012412c6030f9d020e82996c91abe020a103c2b50f9e158c37d89890022472cb1a85d3237a195c70f8e9b040d1f3e8e196190a1200448a587cf109a4b9441289890a12452ca1691c3230a48bc15a868d00225b2444386d90bbe027c067887e909b19fc15a86831312213485c9280909b1f3c284914b056a1a0c8e1867f1312080c85c8503109a0c8475d920d230a50b4917484d8a12452c8e1867f13120ad410190b90a0646f49069185068248bcb6483251d75201634182032172140c90647cf8a120ad48e1898904060044281891b039e479c0a0815110091db633d868d10f119fe284887c856b142415a80048c7f27046aa42b5840618fc15a887d0f9d18fe15a873d0b764b4c952446b8eda384215ac989056a00442358147040238b446e833123ba066c021891c88d719fc31f867f04060044b00846b02a919fe15a8549028e237497883308637051c74242b58636080c33f8007038a050415a8147065242746ef87070e7a055233fc33120aa580218dc011063607940f080cf1f5e02640e2916b111e019444a431b8cfe011c18d467f802219fc44e884f190e07a400281bf1c9d209605f916a8cff080c00a8171190e001482a833101a62162312c35113bd18160b188010ffa1fa421e9397121917e631d918c8b3715744e745178ac61bec2fb916689474a4c00341bb8376412a235c8ff28ad0af62c482bc888b17e4341888f28ad087611982d8815f002c00a80ae838f00442dc829f038d020e008808300f6128a0e3c82103d1059e0a3903d02ce4054100846b038d03960728a45043a111465787470b3632fc2178cc10a2e01a43018c39198a0dfc7c38b728b3711140c78cae8a2f08740728a45085e10ac66085c91979111610e844518720dec1bc836d198a2dcc65186830dba166a222c445197e0394034821d0702145c3a2852d281e14645b981dd06fa4f1c8bd8cc511d23872222c4450c4a3302222c21d01ca29142228cbf00d2172433f44458702087428b8605088a3312302c6dd0c0a368a3ebc5bd00191c9e4ea80e28cff10ac65e421d843a330c33f8caf06ae0d541a58adf17ae325c0478f7f16e643e41bc8c388cff087433f96a715bd19fe10e8cc30a5a0d5c1ac8351195e2f5c64b874b228624e49c781df260918a604783d6843b03945228cc10cfe548c66080e5148a19fc5b9821d2b3a331210ec62904391c169a69147095e45f233fc42f197d18a6660818f197e1896072842f1489176e05188ac8a2f32bc6518e4506e2140c662444586fa44ac5b9424f909a3cb2072ce5101ca346a101d2931ad10086010810a823f009c22689aa81cb145c29685db01ca4a4c08387050702022c4d986770d0e1a0c0d0872681cb14b428b85db2c0e0e0408f9639104a18a4312844501ca067449d867e81cb0e0422280e527063f5208fc0e5049a093c42d87d7040645ac08f485b8116216c1bc8c4706922b4242dc08b154a0d245be482581ca58e417a876b27a9074679181d08cff0394b1c867f05e9182e7d18b208bb7176cb038c388bb7145c1bd8cc506f22dcc30585db0a2e0db46518e1d0dba1dac8eb460b8a2e022c56f83571985176e2ed8cbf2236331494994430a2e0dec61c45db8112330428b85db198a0df45b98203238e10a465e45db81162b7c28b852d06ae0d246618c970b5216cc35389a88a2f182c28b935d0a5a182c28b9545195e02242ed8c5d1a762094315958b076a007c1f288bb1a72022469e873501ca54fc86983bb1a6e2e540e888af0b6220047a187e922163372412d0cb165d176e30585172a8a176a305d1f30c1632ba382c0e5049a4ebc425963905ea3cfc94985611f95182e35a808b11024a4c07286b5011626cc12693af25ee3cfa2edce5118c1145e8f98d3e899735b46be402f805e4922058d2810162493a233c25110d5118628b926688bf11842338e1908be38ba1b0ce3b0e090c06180826b04f23aa2180ce7f04e638fa111d29320dd06860d0822305210ace5678d1506da34d214ec19d2b81088e0d080090642027414e832504c20a3ca1782230566176c1558217104d0ace0d08009013a0c8402485eb056645d4b3642b3853a0684004809d051e088ca1782ab00b5088e11182b304a223e214ec1a1001202741118ffb24f64b541598291046e08d449d836106020a3a0d0c2230aba0a74412840107ee16f42d5923f09960684069860b031e1d820d0c29d0aba16f4ad5927b04c20682305c55d104a0a742d585bd013a012cad585350ca64b5c13082cf01a65254428860a904b0a742de95ab0ca2194c2ae923f25ae49ec7fd829d04d2098404e822303420ae416791ef008e)))) (q (q (ReplayFast.packedGroup 6 0xcaa0dac3ab1bb610041fb85bb021a0f1c0da832b04320c5e22f8127296a198422a90d1235e0c7210cc8fd0e9a548c5458e7d1aca08645d141b5800e157c1d58ddb08020fdc2de85bb0b56043402594dd00224bb40dc8a7713220c5c1658f6482fb533c0c38e90826b009c0ab88210ea201ba086c10d078e012c2af8135000e06d41954135821a157c1e3817d080604d416c8111054a0cd41fb92db2d8616fa19ac3c7022200448e9804b0abe40942d3822507ee3b0a0dac3f7036905f6008804b07ee06d471e832b02823f7a09ac5ab00220f1c8e9804b0abe100cb2882d90222286405283f71c7904468e9926e821b0f1cb0a402d805a0cd40be8111026a1da47ca810d0a4646d2260c03f00860b8218ac7390b0e1cf43a5871b0c4200442608d8b225e123c323831522fa016a323c739221e18842608d8b0e72161c38d90bd053e123c042886c89831ce42c3873d0e9616ec3108089001a1d4432390ff0b023dbc0c682010316130400389368e7316ec014800d0eae0344310875725ea16ec2c3874b0e364d1439c47578b7600a42c3874b268a02243ab4739906e46ec43646438b7600a403c45878c763f4a2abc71925dd1296967802888df288c538834714b90cee37d87248607465460b42cd8c761912159c6430c89069602d81a5278e15141569138852b15ac8b140eda37e08ccb2880cd10fd000e001891d2211000e076891d298a4514001829501320acc48b8c6a852b03b448e830312760a54159884b08de0b343c782c11bde08d4008833a859b44b49178def1e260b347b543038566000c8a28099104e0c0c6f9446f85120954194830d094a19021e2cfb7078a161c57c42b3852a24743c693e0852b24ec48e80890f1a190414a82b3267e475c252825108dd0ace14a8003228a44ac6718089249e46841b64295800645148958ce30112247432085ff0be61e34940924f01da24ec1348011115610ac23b8739225a3a2c8b4916b052a0acc32080110c5e3ae475e8e050a36205c40c87c10f263ec42ab8eaf1c860fd41ff805108064174ac642958eba0a543c7ceb90d6e3af23aed46f06ae334a39cd33f23ae070c4b142b3852a2c0468740ed923a19041598003228a44ac67180890ac6493c04c80ed085611dc39c854d23de56341fe949c8e731534ac683fd07f2246a076c2b3000645148958ce30112493c076893b123a0044192814102a20a2414880611eb60db62158476856703b4001893b123a004404c82b302a605040a883231ff649ec7db825322d624cc2b18c17017e3d6ca048f80867702fcb25887e856724ec48e82b305120a44008832706760db401f80bf10fd0db6159891d12760a247ec825500220db4ac1864086db247449d82b3064e0c24425800301320db4158949d24f50db615983270616247449d829122e247e2159c2b3123a485c35786ab09490c0e1bd836d06ae349a159c93b064208d41a08d55017e00f2076c0ed038b004433e869110b903b60e2861b0c4224ec390871d0e46247400880ed05660714310893b00061c8438e9145123a026441289b3123615ac91f94031df90ace0448011123a24ec00187230e3a1c84310861b038a03b430e861f01320c0c374864081db0c940a0832305120a44412942b06823edc03082b11f0249744548e5b01da4b020e2c61b0c3e188449d80030e421c743919145123a022404c912b05660714192882528560ac41ca89c5175210ac88342b38e72187430d861f1276000c8a2891d0112004404c875d0a8a4cfc1819281249e10ac159475d923a158c32047398c3a186c30f86211276000c3909145123a02240088ce3138a4f84158830310ba158c2b58eba86071c8c97283330a56195c32a88851e0651747688f071c223bac77d83030f621ebc3ae878f12d21ce46d68beb1cb5000e48e8011000614cc29c852b1c55000e008891d000524ee0148f1f1267190448ec5b70b7600a4044800d228a16b446ec0d300524b82468c997231122ee0ae9372915f1bdc37e872484a7094c57948ab993a2b6c92047158e2a0ba2451c08f0b7a302c14845fd841617f4ae147ad829e1eb2441c14f28f921f60ee8dd084e709cc72041d18c1217dc0e8486b8ed64322433c06905bd2126105916c81eb03d403486b50c5e09a407a801110925824067815490bf0eac93c48498b2a09a40148db1109237ac82a91f690b7215c0714859811602245c08aab06922e72427c3110655213636086bf0d4e27520e5c1cb1dc120160088f5a8f9f030479d444b88960caa312ca3b0c4a28a23cacfdf277d19fe10689808be34a1c4ac43a79d9a3b7c74483a71db514b604e91b681e721e407945038f2a49a2233c3e513350c6e008885c85770b8c2968864856b4684a0e42079f8a06220dfc181001903b615d8eb4819f1bd437d85f11849026604c89890a9203b415a867b019e051c19381bf0a12051c100914b2d92357c8d19053287a3ab401f886d00c20d0a0dfc0cf028e0c9c10082b50d1a19ec04c80110e025b246af91a320a63ab47cc85f7037903b618d809913121522067c09913120ad4192904d1d09026615a82032172140c3e7870101320c94b64887d0d06033c301920c81d33bf44d940cf8ac60044076409981d20ad43e7870101325b242b1867b0022033c076c5f72609033e37a86fb002220942fb92f910ea) (q (ReplayFast.packedGroup 6 0x30b48a28313180914260448c2d0852432c60743138a1230c41c0837d06f65a4c5a98bd301a6166c0a38151106e0c24a34831327c1166e0ce8e2d0005142661486030e7a022451189070856303c449861f1f7a1c2486c92f90a12166c5a983e506f20dbc2ef8bd3054a2fd249bcc31180a0df45a94933866223dca6e40218042041a48ec19d061242ba48bc7511fb9178615d94de859b0274a1d41b98c3e0b347d3413b81a602fc4d88201037204ec2f0445d88ba3c12158c5d3261e0ac2480c1fb03ea2c3a47fc5bd07b119d633a88c291ef011c02682d69183149c298825921610e8e1d18505170521ce0278047029a1472432c3ad079d20c62d18830903b4bbc73689aa9033004471e40a38146403a40bc73b120100d6204840b0072142a019c0351b9a00cc6fe47b18efe52d4acf478fa42659ca392cf8b247649c2238c725203211c436144b3a51e12cc9d5447799c611dc21489a08e671ccc3978c688f0331c477680e317611616938858508491da620f8e3d023639623aec1e12ad51d5e4c5881c8e9b2bf403e8183030250dc8074739a2be336237fc0e312891bee4cd84210caa195c52c439380d20e4c30846f9a86e0b7a370ca03025e0cba1cbce79072d1686021804d031511860c580111be200fc4d8442791ee41d21e9c7810f4a0ba219dd29317d5015e38085a100ae49e20ded3bd0cf64bec04c86fb0dea1c0430485f7002221e42a292671336118407f81bd0d5a03bc1fa83fd07c61a8c347887306760c1c77e931286770044807920c81ff1bd419d409380fa02144c7403991a61c042fb86090c0600e404983d30e7e0552049c6090bee1be400886ff00723d2429e860311a61c0404990ed067e055418680fe812718242fb86f900221bfc01c860f0e0241042a2946701260c3419543d38b7a2d7201cc6e1226e14241fc84ff0c06183c46980110e0200e4b5288ff0aaa1e7c96d8423083e39ec3a883cb011e5314071874c8073183c37091370a120fe427f860311a600e4ad385548073183c39186e1226e14241ff83f909fe13cc301860911a6004437c87010e7200e443a8ec5011e0f4ca5186e903150f4e2aa879f1d8650fa01cc4270eae023ca5383d3007249323abc6b52caa531c21780ca884f09a41aa80e3084e192a39cc6e1226e0fe427f86030c1217dc46980110dfe1be438087391d0e1d5c53b8269084e038a39cc6e107fe0fe428284ff09e6180c30488d300221bfc37c87010e7221d23abce8714ee1e7c7619435294e1d364ca94c68e731c8c76293b714ee1d0c3cf8ec3286a528ca9286e9863e25b2370c60300221bfc37c86e925f21b846ee90028dd3180c30485f711a600443808e8702a91b8646986030e0216f40aa467183fe0bfc5cd466184ae2d6a079c01110ca03ca323c0432cb90cbe197896e8bbb0c5487245d7850600a217cc2bb05f1161e9a98d811a7a0d5c591816906aa30542c3917d21da3464141948925cd161e38d8d811a7a0d5c591935302d20d5460a808f29122eb42c383090b9f0dbc68c45879a7a36041aa8c150b6a0d5c59193530b0e41ec2ba83268b0f16ec69e808f2022161c68c814725cd161e008858706ce1b8437281f08b0f16ec047808b0b7a004408d814b278e0c2418b81f10bae2734983801117dd15ce1bc8bac8a4723e480786c50796062a1eec3dd1e1914663be87f884332c6437d955f0a2d07a6ace845e836b56740f481b50d8a548c10c8069031e1286a62845e836b548c2b1821900d200440f481b52b3a43f4250964b2a8e55d480d87492a9224e4363861d07fe11e40ef8d0125791286ace821900d2042428c81b503d212844634519aa1656fc37444a184325674034818f0ac64ad419c83211f3a016a0dad59d036a086403481e900ee09fc1eb83d900da12841ff953b10bd06d62b1821900d2063c0f4875f00c2128408485190e8a1ba48ce81dd0369146610c83390ba201a42b193e303d2144428c8f6926de0ffc0f09279016e0f3a250c563002207a4b25954720361d246f0969910ba50fc0ef8657182d117e57491e883d307a410cc8d32b7907a610c84f90c765674034845f2c1207a4250808f0ea11286034888888bf01a42de950b0a9107a6ace855b0c7601a49f186110ba2108c10c83ff09f2582493c845f03d20554237c08f202107a6034952103d20554047867088bf01a493c820d02a90866ace9523031e144c0ee821885fb493c4d0842d08ed0866034855b0c7606d695a95210b9e016a0bed05709420bf209ac55b2c2d04365509310819715cc980846e805f0f340179175036a157c1d584012b7a03241fb80111bb6032c2d581348197157c20095bd0192032c1fb8089079a0f1cb2d95e520e20434961817c836b00bc06583cd093d0436044892d20e22302017c3ab079a0044017855f0bba1004ab78ddb07ee04342d59011026b26443b0410d879a0044017855f0bba1004ab78ddb08060fdc1e3804b001a030441087b7026a062c3a89011000e04f446a89912dc20e34086413580221edc410818b0ea24044003813d11aa264409a838d205e52ac086d1a9168500be1d5840107ee06d408683c7005e001c10c845f0b6e5844440445f880223f43a6953b110100be22f82b9080610041fb83cd0dde36b47798e5b005e3c2222fc1b5066b0f340064317a78e44e40f84219862e) (ReplayFast.packedGroup 6 0x322425cd523031e36f224ec1d9240632220ecc4bb18f2022c51c828b190207f424e8c9126ee1ff43f781d9004a12e462c95cf06e2321463484f50b9512e60ec8b170049076625d808b05161274648850d18e2076464283e306ee56c462c449d811614346388011013200940ec8c8509e60f8c86d8ec3114a02141d7890f0811076625d8c7909ca022c2868c71147210ac1458c8103fa06540ec8c8f098a312c0b180130e221f943fe8aea83b306541458c81086e1394482869b10a626f440087fd076a1fa43d087ef23a6127425c84df187a07643ac87148b974b3c64795231912051c25d8c790516320432796bb18b2067c4298c848b3724bc93344bba41e053c4bd8c8f18d2251c1a5820122da312a145c59b097600942e5828b18d2429c647834b06de312ca168c588517166c145913715a9172e2cd828b15aa1ac43528c4b191e0d2c89b8c688b37324425d802505162b541bb8c5927120df46258c690bfa3fcc647808f069e2f4225dc28b15aa0c16100814717810a2e1458305191e0d5c8118c6882df05bc1d58a74860b0c142de84bb094a1f5c18244bb8b7a2f441a98c68860b0c14145895f1f6a080c6384305aa460a2e1458dbd004a0a2c648837718b2242c6258351069a323c5e887470b950a2e45e828b2b3a3222145cc8f12da0094182845b06ae31a43a0835118964a3c1c581dd06b22f4425d8fa5190a1b6c27990db0516403225dc4b11c8d0c1663c835118960c143fe87ef06ae31a4485859b18b232140c986d509b63cc425d4305860a4604642496d8d621a94625896986a2323a4b3c37718b1258e2de92ca928f31a47188dbd128e4dac6258349068e0d2c56a8bd1191e023c341849e928f00440f188f101262b52478c3570692323cb5a8c4a917b1cec34188f08fcf189c2e880690f6623ac1e747b387ea189e20f86230c4e01a4008852b0a8a21d4432452b8a56042401c8ba48efb159c7b4467f966e3ca456b44a79b7201e2220c6cd0ee906660a9819887e340443a8867e866f18bc1d5806907e2063c4a284fb066e30842178a1c866f152c034861307e2063c2208b4f032a3cbc50f862f128a30ac39586cd06ee2fc4899890b17b22f9c30b80d92336306c1dc84a7086a52bc3fa87f90f6a1e948188d1f066e1df2220c62f07e2063c4a280690c260eac21789f90a9628943d9870f07b60f9486e87b5144a1b3439a8db7002244cc4858a11142640c434a869f0d3a286c18993e71f421104474921a8f670eac034861313f2136c2a58a250d9a06540c78f2f0e6a004405680c101a236dc899890b1422284c3f383db07f643743fc87b50ef640c40db869d02561ecc18947e79d864b6c0138929131e2634187917b014a1a4419543f187e2152c4b143f180d2184c1d5842f07e20f6ca418c010fce2d3a1f8c42f00d2184c1f88c01169e0df42a58c2a8fcf0eac2038505128d13ee27795b487e301a4309862f0756116c00881ef233a4dbc27d877f0f2e520c0f0871b0e3a0c4c06080d112ce25a41f883b5117a454c3f39365183e2d2c1be8bfc8fcf1f9c3f88357168a437460343f1884a0fc41e74969957a0d5c5ff4967885a4b644ac496380d2184c5bd4959982244045a3494989be1c4c45d494786fa30aa49dd465005124de80b96d3078e485a487c08b03ba078c7389014840f051c1008011040d216e134885a808f0c245a6946904a6011c4c795f110d9241e2988f2491ff00744ce480796560032322c33f061a3aca30ec0e3298a0c4a029c08502ce0d6c0298085121d15ee2bd832a815f0044057461b9f16038a2fcd569051d07161f3840a82771df44034101986a31041b88c368107020c47f804901121904894878d0c8a040439e91cb0276381c1b4805a8277000c0248011027503a647f9402810723fca01861f11fe02240038907228a03a432085f920aa159c18d832b22561014186808306d903a648391450c36187439188ff0092022400380110ad6413447c831b038a195432080bf080a21fc04180e8920f187438e80490112004406a89070ad622341c281a4920f0224a0a87210c424f5c0248e0706d21c741c2805a91ff16ec7fb47058e0a45f23e7c08f11fd17ee2fd87ce91f7187c40248c180164cda24dc1471ac108b62dd822c82e705cc24d48b9a50a3f6a42ec52710b91aa631d8f4e889f1aa42274037a50a23ea019c037006514de29b88c0801f007400740e181c2001a2bac5610ae9006600b80188bb317642a242bf9cda0afa219c4f50865222eaf0888a8fdb1fb457843b7ab5a0eda040c1690101069e00881a690bb14cc8e8436da49e0db467146af86120cf2284c3e31dd909ce284827904e518660849521176d1336132869287670f8c266861910f2397471c83b30dbe101c20480d12a4114267558e8086270c4c614818f0a120c4ca918c288a1324dc189959d18510c4e2848c3106262d4c357837f17a51abe1898b530a1230c4357837717e91abe1898509126e3944511842f185a450c0ee890700d24e3c3fb93c710b9142628488b9128e2f4c49d9151011620dc257d42d29f21abc35584ae928f1424616850d132a0c4c5a9837922a2301249dc509185a259c5fa831316a645441b78c048d17141434545418a82024e04990108e0b1abc382459b8db613c447145098112288c892842b181d0c4e2868509132a))) (q (ReplayFast.packedGroup 6 0x12ac76a856308f104fe3a5805500ae055205bc747094a0e2c03f85bd03c20f3c3638e79016d01a643a8e78809b37fc026850508f601a40c783f9080a04fc02a854904d2053403f8c73028a0f3c31d88eb25e20a0c09b8578828b0f2c3d481452a424a2a0a6c13f0a9201342428b5900aa448c0aa413f809a141423d814d259e5a9c105813f07161c6c38e901702df548400883f9080a1d4c95e88eb05e604dc04792ea809b063c1fc816f007201320f1d4c50e850136907838520465624a128e6d031e142c38d87190e3a1d1c3a581e328be22b4026800d026a344484d41e389a610741cd81e3008212ac796416f87f2183c47b90230a16483c0088e6d28be544c1cd40bf83ba0eda034cdff08b600e4a17961123e6483c44440578b76015403485bd0b56004402b8461093a0ff41ef8339021218e493c81eb02a6473c05f852123aa122c211816f200211641938017050a3cb20b7cdd502dd07ae02a80690b5612741ef81b50b7a16ec93c810906720ff42308b190022015c2ae8fdf09ae12040f592c70da64e420f5d0a500220ecc0f5843f236e3cb226bc05500d216ac24e83df036a16f42dd92790672118400880570916463c1f7939087bf00441ef449d88c216ec02a801100d2015c2d58055002201a430c92a10c9911862dd8055002201a42d585bd10be0f7e2fb864c8747051c100906908c10dd65518aad15310666042820d172103360f281e120ea45da046c3df011a003c297837b06ea300c4858bf2817b033405e8814811b141c5a883df09ae300c1b88bf30a5e24741848bdb21f60a4c8d8849d144203641ef83a31582066460a8c2709c61ff43d0808d12fd14be26b83a32685135e26b850787be0e8c560837d06ee300c5f9890b17d212be1a8942f06250f7e1ef8c03185e02645a883a306de0de45f98bd1095e4d0a1efd3bd185d0e8e1d1849b16a10e8e1d18bf306ee30bc89b836f18050e8e1ef83a3185d0f7e89b8c0307be0de45e88705298d0f7e1ef8c1d03323054a858c2709ca14bc967961f18062fa484888010fd2004c4868c23086a141c0d485ef185d14be5f9849d06ee30bc89b8c0306f22d7c5e843df874630bc89b88bd298e0e8c617913718060de45e8870506de2fca1d1d20f0a0d06662978199241e2b020ccc3a3185e066429783df06260ddc5f9890b06a22fa2297c199074630bc283c37d180506665a885070a5e0664560452f89ae300c1ef84fb86ae0c4a26cc4d91b89135e8118b5089770eac27d43df87be50bc60143df87be0e8c617849d00d2184c7a544b98a0e034ca4f43df801e0e8c1ef954f26290f7e00783a3185e0dfc5a843a3802212e4340873b07460f7c6ee44b98a0a12e4560814f0d1e4fa225cc179277a2ae224ecdf91ca205e42a444959366248c0478923092a4d4c5958923093a404c24a9353010616ec4d98ff926260dfc9f98d1c893b12ec49184b9093912ee4d9808f124512e62dd9444893b12549a943878022059c0a3820100f641d48348386892b125487589b3011610bc543449583de26ca236c24900fa060c0c0900f062f50f437c42f78d42198a12bc00b002a095c44a42958ae246b2118c5290a7217444cd4229abee08c41148e2285171c8438c8294849f021403e8011104222b40c441d9898a003403e81d91cf20bdc887885683b30034262848f03b23eac17b41d98b4e00342628011221e125447c41ab8102488a064c233255d02ee3c7840a80db0ebc227906480ab0154949940c80ab01b430792930fae01b404480550e361c7c61280bb0cf600443b140bb80da0154469888e80ab02ec03682c5011603fc68d85ab10d60324140826701320154736833081933c9c68d806d058a03fc46990c12526022c1fe8055005e007c04c8287035639b41ad824e817701b49498089017657847df81030a7a0d0a05dc06d0ab64a4c05d871b27b217dc0818886817716ac05d806d11a6156c0088bba817701b416280ff002214f2036cf271ca2100c06280bb05160324198832913824a4c00683d100da0a1a064c0891ca2032429792930ed6076482a428b81123944a9086a92006032429792930ed607668ba91f3062e016a0d5c08b0112549410b846c80cf06ac033419b92fe0c249f082551eee1b943e5400f83b22b541458c81093a3224007869b097232440cd8c7909c60d5c1a8880118d2312c3f4890b23fa22ec62c8435190a0ddc0128f8709ea155a0cdc4b91922003c0ec8ad509ae31a40cd8507004a0d44625890b12cd066e26b8c690972324400781d915aa00441a8835918962f444858c5903360ddc012419b92263e1c8e7819b1ead12e600781d915aa004425c84bb18f2135c634835106b2312c5e888e32e0214f480386d90c12077c44344d7801e07641ab8ad4897712e424e8c89001e1ad40ec8ad500220d5c6348741097642e436d802512d21c1c38492dd189619ec4a9853d06460cfa25dc1d915aa003c1458c8106ae31a424e845b097232246428853086e135c62c8f592a4e399a25cc28b1902003c34d81d915aa127464481f909aa1414279884718f2321440087e91175003e647942f128e31a40ec8ad50516004404c8353069232445e88c4b06e21a9c62c92e5267e23c41b1942b12fe003c0f38281046e08d438c87210dca095412693630d7e499c2ec449dab3a12e20ecc49d03b2) (q (ReplayFast.packedGroup 6 0xfdc1e68051043e0f2437d81e92bf650bca9d889a83d34a4c09980070ada0fdc10f805103c60f2437d8db9079a18a4201840101d2191c07181e9065e29dc7478f071dd63c241a8850283d30c840c7959d2a46389493d828b261e016a0f1c13301d24a4c00383f71b720f341d583c90802430ca62870d03c6130c6b14133879a092ca6286c50266082494983f50c823b540c7952303d1092e09983f506420c9409983c907e6375c48d8832826715b46dc83cd00a2087c1d5807f0266063ca91959d0496016c4c793c72b824064349424b9b720f3486184a0826736e42b683c9079a18a410492930c8e04cc8618ed50c82592c026864506d904ce1e68209252604cc8c695fb285e226a099c56d079236e41e6862904124a4c32380e302660cbc53b8e8f1de63bac1a8824a82670c842b683c92526191c6dc83cd0c821e3409982b11fd10826104856d0c8e0f2415b8fe8841315b432391a7079a237c1e483f501c63c1c7848de71d6a082431a854688f714443ae851288c31444289871b283d0d0e008876d043206f2063c73b018d0c76362861c855f01047368090855b063ca1785750ac20e149078383204647cc713871b0e321c740ee81e1055a0c7c0038367055e001c2b0801102aa37b463884251f12166c1e383b90dd21042157cba7055e237c3879424855b0e0c0f081df03ba0e1438c942f0aea389c8f9902325e20044195831d061e0da41888e83068657941568235004e01bc1e38136868715840f885770a890c76a178575070a1c6c1c181df06860cac91e93bd241e4bc4230831d021211ac01782171fdd1186a178575070a1c6c1c181df06860cac91e91f32046483c7ef815508d5086e10d8944888b222c41b40cf819e548221fc5110a261c6ca3a441d8c46108a204cced068e34ca1fec0110b350ace008873d111a0aca1efc3ab0ec1087682c821c876714e41f286d285a7119c0f8421b865e0d6453b420fa5ae485207ec1f501f9033eaf080ce830b1a9c817416382c602640c2416382c650bc5464185a85e34ec0b18d1706de2eaa0b1d42f02c606146bf86830dba368c01c8dde830b2eac1be8d3a82c7058ca178d3b013235fc1bd8c7702f20d4c30582751825058e53e942f1a7607ec0088021164207ac58b8bab2c3e24446788019030a039406c8163087e108a0b1c41d1ae2058c1f183e71aea403c0ca93311ace304a0c2c9110032474c3cf83bb07ce0f9429140eda04a4062063cfab0d86252c40b906a8043031c0108b22818f031c0c2808c8043483c0768d8300420b4a076c0ed0812031c0468b23030b0d4c0c240ed81da50bc69e40ed80422eb4b4780c7011a0d4c1ef8b22818f00845d680c7001e11141bc8d3c818f061406383b3070200845d68ec704ea173a063c8a30765008601084452a4623f406380ed1645031e063875a81db34f41a980ed011906162228d3c818f02646c180d3001e031c1fe40ed802203b404788a3092a161c9a6821b26920a442cd823503c203ac0c240ed9a7a2c8c76383570f8e360410785bd1e8603b2222c445285e3602222c6b5277a483c6c19023175a360459183771a32242c1a88cf281db2c8c0f080ed011a0d4c8fa8d3c81db16f4076800f1b0607848fa83fc841f16f4076800f088a34f410784598b7a57ea222c0110b7a3194211802114fe039406c954b1ae6553c0c792cf175a35ec591815d088a360ca2b86830e3e37ea222c99907c635da21fc0eb201e41d220ec16b1f41102604c8bad226e34f41d98379001d0f7e04c8bad226e34f41bc814d18f1031e0638bad028e00840f788fd041600447c3871d040e47747fc80850ea5031e007837f226e360a010c02101162c8c69e83df018e360c27b83530119031e69e83df06fa2eb400880c687fb0dec69e43df801e34f41018572841f0dec6c14021841e015494980211ca231e21dbc5bd2d4103f606c80fc81db50bc69e801101da0ecc5d6968f088a38721d9c0ed175a0e046c0935306ae2c8cb4787050b9d03b68118d3d00220ecc24d8b2306a60d5c0468d810d4e37fc07643b389363b1a1c5c1470b990bce0de87b285830ee431342858ba62492035cec300d5097e07c851883d7542c47e414d9bfe3afa0a2c147211d04fe045868316be127a032cbf700c904d60b2812880cb097c0328584816f37fc060840c809b0e0ca1793bd03be07841058dff0a9202dc02681351bfe152402a83852c221c6ca90810902aa217c45f805706460a241a09204826b37fc2a48055050a0c94362961102a901366ff820b0a9202dc10293bd00aa00440c78135075601349f4848b0ac6015c32a813f2a424f8cac18145029905be75b82c11bd105362a4808700221d4c9c841459fbe102209fc74b114104d66ff93bd026a5844a179278826b063c6ff93bd041608142a480b716b209a409a804d21360a14a628bb91e0904d602a818f07ea0f341ff83c9298a1c343df84ca816f02dca17805507b2015c31d920f02a902de9de942f07ea100c1d783ab2c2237fc0838135280249e495a815504164baa026c039009a0fe46ff80b7027e00a443e90752d4e082c0c480850fba0e2c0b2871d02dd04fe1c2804d26620fe405b813f007237fc3a5952107f2051463992bc828b0f3c3a5871b010e013499883f9016e015401c818f080a0ee40a285d3067205520a2c0110fc2) (ReplayFast.packedGroup 6 0x18ec20186070c0617fc0088db902663fec8f7800d00521d6c03e813e82671524a62875b08bd03fe20183ff0c0e180c2dd85f30bfe00444e483d702660d042c580ff009a0514998813f834a403a099c5bb051d03fe5958607010616ec026878d2c96181c301808925c2493c5d4942b171102de69a8cef06922c7a035c3ab1bfe0fd4035959d0aca100c2fb80b7079a0cd41e385bd05e629dc9de864b06960d5c19792e11dd63bcc39f841514a502de03580ff05e60f246ff800d016e01ac07f91cd05e503fe05b80ff0e3a1c8c035959d02661b1c53b813f011e0cbc1ab93bd0c9504fe9de84a082670a4430640b781fe01ac2fb8dff2b3a03a405b813300220f5c2c1864d1da904ce2b28dff00220d0c295887881ff0ebc03585f71bfe0fd4008856501fe03a46dc81330f3e3b0c96d842301d615140f281e1063217e2099c06b2b3a37fc2fb80ff016e03a400883d704323b5207fc06b080637fcace8011026604fc07f8219064606f404c8c710aaa0e5489b84931e8104fe03585f707ea567400885651d0e04fc1e4841f1da904fe194801102660ebc08d875300d656742fb80110aca3a1c0aa913705221282099c06b2b3a0fd4099842307fe100c04c8a08826701ac1ff840307ea56742b2817702660f2420f8a08826717dc0088983026614cc4e881d102a904ce4c180110a8a4b6c19781330522192c1a9894482670784803406b826606d4035413388060ffc6ff81090aca1844a8e93e3075e0eac1fa8011027e3cf476183b3083e0fbc0da8f5107920f1c049816510be205424e8325064204ca0b2c49f1ec23d946fa8dbb0d6e03ec5058742827f37fc0da939080d715946ff92b50c2254749f183af0756100c1ff83f5002243840358c71059605ba035cec300d60fbc8b540ed8c7637fc403804507fe1e340da801107ea180c750800307bd02de10f8567112e515c308407580ea078400880b70ad219dc2cd8183027e0804105826d0a2a022c1cd40b780ea060c100820b03c209b428a808b00221b147d5849f0abe169c1e38dff0e0610941cd409387560e3203ac0ed212a09b428a808b0022126c03a80af266206240c5816502d6011407483cd0d8a39e480c859d1356024c05b83ab1b9657ec1c685f52446410c15e81d904f6103205bc09300ea062c02280af04da004483a80b71721024e03a818b008a02bc13683cd002241d41e48e79084a2e4407480ed07ee0fd405482db03164cc428a808b03b206ac37f40758022013c04983f7031a1b1403a807d014501d604580111fe222441eb80a907ce415c192886700e90636049804f01da00442af85a7079a1d447f8889127e20fac1f68453112e23a447c8e570d85024e027826d0022024c2de83cd066a02dc448409384922044027849b00221b1473c8753064a1a0c96782b1031a3ecc236809300b506360c6914d07ad0ac6362849b009e092496783250116004473c88110ea615a413685150a620e4c15888912ca21d7a158c08b002211b42aa4249809e03b484a8751079a0f240478249072e04f415842498ea201f40f38011049250f48074249879a1b142438569009e4064045801104da01f47508e79011e03a424d8515081a0e4c1248ddd0ba60e345da878081db03b418f832321861b1419a802f05ad03b616886570ad245b41368515011600440c4818b20ea017c0b280451d5a009c58b92cf01da166c822855485a30b440c5426d84da0f1c1e6875107e6022c2db85bd066a542c24d8b5f259e10841cdca030c960df40e0426d8d8a11541368325274109b63628455064a0c8c84a8e7907fe556c1f9950b0736022c3a883d708463e2c136439b88aa0ffc3628483009e0fcc0a3950b2032004403e83c90fa249741cd84f688ab1b140c580e90a06120c1f9901910fa134c1e487d108aa0c9a281c6c509060ffc24d950b09ef3afc28544e596fe0d2455444d78d3a2032265cfa91e69044e3158112898719e408444a584662342251c7370e6631aa24ec3c900ea0d042c590570f3e099a1a0c06128f10bd62c085dd0b7d0b461e686c4856307942dc8f5485170a441894265a8be39b4300424ba05e29e49a0903484130d0460b95d5229649ea0f4cffb04cd078e6ff8b1a833300a40cc897d005241d40ccc2f505f24d3424740e981d208cc1e6856d03c61b146ff92930792066410f8641005201f40f49075063a099442b926702d2417c76a41e989460b720ccc0e915fa03a410f874d03320f340f180e905a2190404586c5241e023c1e4907510fa087c25091d3056210820ccc07d011e41d443e80e90746483c1e6821f2406417c0cc820d02d20a7c1518f550495078e074856d079a01441d583c92526078c0478325019a21f40f4820922120324145849d0943192c9088944893b087c8e986fb0563217444f428b811e03241d1832100fa087c9018199099a4a24125c0e316c908260f481e301d20eac04783a3064a0c846ff8209049603245a0424b81d2032412583ab01d201446ff81e3011e0c94190820900fa07a494980cd079255bc183849506d60fdc27288571d21092e0748dff08020b72104c56d21261fb4b1183f3229507a60f180e900a2023c1d1832510fa4a4c03e8dff079a39e480c96432bf64b3caad95c11fc9078e57e80e9875603a2099ca591c6503a60f18133080215b40749293000e))))) (q (q (q (ReplayFast.packedGroup 6 0x4472e463b8022236a197c01f065d18e600889288c57007c5454629803e3f7a313c01f1ce1188600f8aba8c3b00447f040b9802202e2065c01f0195186600f8dc88c27007c5d4460f80224232306c0111ea5182e00f8b7a8c13007c70b4607803e26b2301c0111335180600f87888bff007c8c845fd803e42922d6c01f0b5917e600f8a0c8383007c0e045f78022499a2f9c01f222517be0088f488bd7007c50145dd8022363a2e9c0111b8d173e00f88fc8b9b004490e45cb803e24fa2d9c0110d591696008915e8b3b00445c8459b80223a9a2c3c01120f1161600f95848b07007c741457d803e25122bcc011136115de00f8e068ae700444bc4571802224422b3c01f11b10bfe00f82fe8acb007cb2f4557803e31c22a3c0111159151600888a88a7b004436f452f8022560a295c0111139148e00888988a43004444b45198022224228ac01f13fd144e008887e8a23004443c4507803e4dea281c01110e913de00f91c889cb007c8db44d3803e463a268c01f14ed12b6008883c8957007c2f544a78022208a24ec0111041035600f80d4842b007c10a4493803e27aa244c01f13e5120e00f8a4088ef007c43d4455803e21da229c01f141d113e00f8a10884b007c509441b803e27e2204c01f142d100e00f8a3087ff007c51e43f5803e28da1f0c01f13bd0f7e00f8a2c87af007c51d43bb803e28aa1d2c01f14bd0e6e00f8a148733007c4f24397803e27f21c9c01f144d0dd600f8a3e86db007c5264365803e290a19fc01f148d0ca600f8a648623007c4fb42f3803e2a0a168c01f14cd0b2e00f8a6e858b007c51a42bd803e278215bc01f14950ac600f8a3284ef007c4f8421f803e27b2101c01f13c5076600f89f483a3007c51241c3803e29420d8c01f140106ae00f89da82d7007c503412d803e2a4a090c01f14b5044e00f8a48820f007c4f34103803e29a2073c01f14d9038600f8a70818b007c53940b7803e27ba045c01f14d50226090859c80ab0f6c629401f840647cc05b801f00aa50b4062827680ab02dc02a801f00221aac9488089016e007c8f99293025a09da044c0e70b35007e02a80b7020647cc07092930116022470e82c508ee3c9c00f83f707b1040e10f91f300223944070808b011201542d585bd0b6a20f423b928101ce166c162867b03b2007c002902707f637b2062c103002203141d68b308207087c00885b5018b087c9498103276606ac98240b7a3e63944070808b00b606c406280b71ffe25fa062c21f23e6394402d808b038603140b58723003e2a3c089830911be0d92062c21f23e6394404589a701c2218422f835701121b2c02d941700224a4c38f87210dce007c5e583db0a1e1ff43f7896b020e55ec062887f1231070e0d8821f23e6394402d801103861c7c38c86e51f361b041dd88f88387087c94981c30b664d220e1ce5123e6016c0ec81b103a2007c9498ce71ca2070a0ecce51252614e49e3831103ba3fb498741d18022087c72887210836188c315932f261e0c4454a41b183624a4c1e841b1a3e6394402d81b12526516cac582b707ee1c842be41b19ca203848f9805b01160eb41588309016f07640d8837f03a202da158c21f23e6394402d801125263c9c8ba93c706ce0e7439086e5152e58e213bce5101c20224724422184ee369a10fce511a3508462b085be824f5784af290711b81042e817884c81c34a4c08382210562012402a935d043e084494995bd223647fc1ec871b0ac24fbc8ba810b1c6a407443880e11e5a12ac093844a85634a4c477422185620af494982111fda4934793822127de38d4a1e905702fa031425942bda3fe1c74ac5871b2b7a084479382b125264fbc49084ad08023cb2159d00522910ac6728929320650aa654c91b10fbd09ee8f584d084df17143dc87bd0f8a207c1f0930909624ae20c2c575030a394a136c321005d0926008800311260acc86c4219917200320ecc08b0112003c0ec8c511c020d2473241d9989210a462241d186f202246ad84291aad06c60458859036210a405b837b172506c62728b9a83570f9454a4027880e104404f849124aa12240d88027077a24c20c6c49b026505de5f1816f88120d3c1aa8cda82d7016c4d3942b123248d20b2c48524a105169d18132827f000c87b4133800643dc01440ff800643dc18a898681db0dd489d85a48107000c320406b846e0c7c8584063829e417a019c0110551006e02a806b000718ec303801b0006542425340038c0e006c041964b01da17cc30185ff00220f644e4804d011e00cc303860300062a3a019c64712760cfc18f8309007a016a00dc5f30bfe004407f8033026609a4595808f0512021c031858b0a8a006c29a801d11f6221482b401b8be617fc04480110b161514303924d0c4204fc2c58a7b25ea113c00d413f809a17cc0448011139203b43038003016219a2099c03301fe592c07686070be6180c2ff808900220f64836804d00c601040a3818102663a74071810c8267051c6e0863f0b160692019c62f0c0e03b401980ff0a9209bc9388e771f1500ce07f80ed0c0e17cc2ff808900222cac0478289010e018c2c581b51392013401980031fbe23ec95e888506d900ce13480ed006638441cc8133074a3b82099c7c30f264c2c72d40ff879e03b631d918d009a04cc07f807f01d2023c07641338756) (q (ReplayFast.packedGroup 6 0x126417088f707f6099210ec55d006a121c24284810766104400384cb0b5605642ab867d0439132e014857d07a2577ca6744999ce63d8c78e85f11eb101961e491d300fa01141e683e507ce0eb4071806521ce126431f80cd2b31130e1f9953a896718d43ab8fc68947188c2ef41fb8e521a6c45d81fb092e55743f286311565127e8bd904e88cf16a435186c6883b06c45cd8405885610bc5c9811b17390fe634180691b3a148c35f40cf819e022a1d9c0350cd50e5690c833e86b718bc2514343809a46fa029c14b00a50ce602682e085cb051c2bc42c18ad257220aac52902a90a1600a88c0846b08e41ad42318006268a116c0032a19084e01a851c814b007405241ffa44645ba02dcb6500b507ee3948212837b15744dc41b58d6212ca0aac53908cd049617f81ff03f619c2067c437020501de397863680d306d401ac069019e01dc01a80030d1e50140aa4069809a01a46ff80030e9904262688357065d01a601a8077280a000c067874f1bfe0eac084952100d20ee409281bd046a1df435486b30e160a0419d83d8837b00d403b83ab10d1049600180cf0e9e00d403b8dff075609a4391877d2135033e03b8963006901de01a8dff0006049426180cf037a4b2c03b41bd8006158c34793e280ef37fc0928003006a130c0678563037a548430892b510be14bc3a380771bfe049400180350986033c1e785630a92003424d8649010a01f4272822d0c5241d462a89070afa577442d4077800601dc2b192b5072906f6092868f0069033e0018b190a06132c7d480ce824b37fc17280351bfe4c8c2a440698ec608c419c4039a662023c192875e806b37fc0018035009a00e404c874c8073000c01a804d1bfe155201ac01b1bfe000c01a8125007201a4604870f298a156c0de81090ec64d64a8e83b91ea106f66ff803500d2000c00d80391812013401080c70d0202641bc85f280d3000c0344039824a00d400d8dff000600e41fc810924f21d8c16082850b3e5492092c035003637fc001812500720fe493c8763037a0f641a1808f1dda0c721a1cdff000649e40aa41bd9bfe000c93c81bc850b37fc00192790e1e53140dec8eb083a0f2c3a88154824b013400d8dff000611740108681018e0de42f9809906f60a32063cc0d05a101a61a19278806b013400d8dff0006049401a845d0042058c340842f05a201a40de837b05e501a600180c6806b37fc001803907f20424034841f006a127c362403587f237fc0018039021201a421180eb03ca3b0ca9084050ac6183401a87070a9904960268003076600e41fc81090f3e01a4aa5842308a240d40f081e709ea0a14092805a8767000c1d980c78d8a031c3b1849f8796127a1d9c0030ac62c640de83390caa17441d98f50837b000c33986f50a2e06f22e4cd911c2916ee9e3917b1fa111fe32986e51fa10d1627a951085eb062c03a83d4849f474c2be41b9818244c2055c0ab0f4616ec18a95dd1d9102ae2d785bb0f46000c17a831514f206e4127875100f205cc02783c7126e46b432b876908fe572438d872322625a7c01783e9054e02aa127c07d0796060cb6991ad0cae093c2ed82a70bb906e600181b903150bd62dd8003001a06e61e589148237046c3c981b8823706e408d8083079641d47ee41b98372020a116d57b09c906e6001861f0fee06e42d785bb0006172430f8019106e08b403c8133082108b600c83c7075e0bd4385864e8373190c1e383f32d8504ce01f809082371e5409987950372000c2e4874b0e36187c00c8079009e23ec08b811b010616ec1e38837045a0d123cac00303721d2439e87950c3e006409e88fa8f2b051c439479380f2020c1e683c7122d1e3e49c873e8f1b34842fc893d16851e26105808f1fe11e061d594828c4b0bbc43741fb83f605aa008c0112669007e00f8624804f00440134649803e1922035c01100d51b8600f86e08687007c1a14265802209923b7c011123d0ece00883b285a7004416944a1803e128210dc01f043501a6008806884630044118446d802211b2066c01f0199058e00f816283d7007c0f542c1803e0b023b6c0110f6d1dae00f8ed4818f0044063419b8022066a3b4c01111fd0bf600f82fc80db004403645d980221762326c0110c991d8e00f87e6866f007c19b475d802245e2023c011008d1d4e008881c8e9b007c44d473980221ce23a3c01f0f0112ce00884b281470044051474380221da237dc0110df51cfe008883088cf004423344278022109a345c0110d151cee008874c859b007c166454180221502338c01f0ce103ce00f80f28e6f00444aa4555803e1552254c0110951176e00885da837b007c0de452d803e14b2399c01f0f2906ee00f81ba834b00440d2471f8022492a38ac01f10cd02c600f80b0823f004408f45178022145a388c0110ed91c3e00f87428e13004445a41ed803e07b2383c01122d507c600881f08e07007c6e54007803e001a146c01f05191bfe00f943a8673007c19c4433802210ca37cc011201d1ba600f89fa8dbf004478b46db80221dba0fbc01f03ed1b6600f89708dab007c93046d3803e295a361c01f25f90afe00f82be8d83007c527464b803e192a356c0111d411aa600887528d4b00449824681803e3a6233cc01f20d9055600f81548cc7007c90646578022229a327c0112555191600888088c83) (ReplayFast.packedGroup 6 0x1c7404b83f71281005e00180170e0601bc07183c31e6902fe00181850de5025e784867d04f6177c7e88097226223541e18dce812f1a2422d8129089611f410b8aa70379024e04b8007031a0ae416a82cf027e05dc04b8093046615ac04c83f906424ef405f8049000e030411880e9080204748a581b31aaa2d02118c0030cf64ef420386f70dfa128428886fb094616cc2f7914e817f001c7028e0b06ba000c25084130eb20634707409382ee04fc16782310126034c285929d049615aca1780bf0705092e0018b8d1a4210bc2fc4093846204fc190809702ee0b54784856b059e012400382b9039603a40698003023a1bc404981c125b63b0c2cd411d8006384c08e841303161b82118c097000e06361fb83fb0395025e0bb8097031a034c1fd80030b9e0f8c3b0418d8006025c0c6817705aa3c24167800705721bac04c83fb0be608bc0d98ee31d6e00ec996422f9c1a38142a88dbe837b3b8c75b84691dea384c01d879b0751025e001818d004205dc16a8f09027e15ac1678049000e0ae42e786350df6034c20381bd0b923ae477b8ee5012e00ec13783a8837b000c1e5818b042e1ba20c6c003004205dc09f856b00920b5400383f701a610042f985cf0df60f1c2e481b307b905de0bb953b2ade063c09f856b00920304ace83210d2619446aa895a82ef04fc0bb8afd031a000c003818f0ad60b3c1908233088a000c0de8217031e1d14466908502f50636200817715fa0f620bbc049000e08340bb808f00fa0334060859c82ef001c0c5413f800e04fc117870c827f04fc0f78176827f05dc16a813f031a00149ea8003000e0fec2e790750845063609f80d305aa0b3c11886ef07f60632118c003027e0a32117c4012a4905de069800305aa04fc0bb8021045e1bbc1798231031e2cd2118c13f05aa05dc11786ef164e08cc6a08353183108be16a82cf027e05dc024800707f606340c78003004211cc315884f131a08ec119842d0c820b9c694835316290636001850b0b9e4a74639847282ef000c010800527aa0fe427f83fb0e1e173c21186e903c2401c1ab80c6827f001c69780072a490476234922682374a04385815681ff206408e8742810718d404640038006020a03cc53d099e0fcc306400381fe04fcb53831502ee2dac12e811b04964aa411883f3079a0eac07f93a30b6e16bc0c68079000618bc18d82b3071a1a4c75b8de91e1e36bc1178f10856708c409f84fd0669097611883c701fe04fc19a96a702ee46bc0b483cd2022062c1d593a30b4616bc0c680790006103412e850b0e7a1b5c3c7425d8c1a174c29c8302849708c41f9813f062a03fc1e690110ea2062c1e383ab075e168c2d7876f07d60fa408e919504961d72118c25d01fe04fc1188315130e43b40bb425dad4e03fa0bbc0ff274616dc08d813f06d6032c215817681ff584407f87490b6e04fc41b831516d61e3a07fc5b7023604fc07f418d823604fc895818d010616dc8a288f301fd092611c823b04ba3f42117c54f045d08b60398440844b1624873414595e6024203cd17300f204fc01480790106168c2d7818d028a046c01f8249027e000c03e96a7045a0c5415986e30956089450c878c856701e40c680030566001c0c1818105b2189a159c13f00f2046c0a2818d01065a9c12485a310fa218c3c6416f81960dac215816f12b1098673086ed1cc502ae1fd8eb080f301e42db918d00f302ac03c40ff8b5a041421582b281570eac09f80ff00f2003406983f7049204fc2008083045a55d418a83c7023602ac7798f051dd62ee41c68187082a0d3c9b3835916d62bb207fc18b027e0034003824900060b6413080ff1432274c39f808281ff051cb538249027e2d0c0038957299e00bc07f4481961a126c5cd43b395ba126c5b842df820e10242d6834d0d4e070a117c22f0ff5099611993bd23dd027604e9299245d087610e8325090207a6132821d006a07a424384850cf20ecc208807f013e18e20f4c21d03d2149c2b492bd10ca0994014807f06465a841e282fd2046565c3d441e984ca00a402081e909320b7c15f942f04290b7e1328041043a00a424c81e90d06406473c807f006a14acaa7874d01a62cf419286770e0e0b7c15388c50a423f4420583c90b19126624c81e92a9e126403f826503d21a0c01a874d01a615941704499808209940f4821d20321a0c0e08e6d29862544a17860083d30994197803509a20c8c1ab83510436192c19281e91f4a4ef40ac9023070a07042ab85eb226a0ddc36041e984ca0cbc268832506ae192c10d902300fe099410e9425051201049de84b503d109961328499011e483c2504499843a0c94240c29112ae15f2132c0750f9e08741e7857d0646425430d421d864a0874240814f04c9120601a8159090109961328035043a05642ab892d011e24b432985390a66157401a867b241e1d3c2f482d91f961762132c035043a05642408265241e07c4250448180ea392a132c035043a05642ab85fb0a62051c19185eb09a23cd490786f90c962864129834b06de1b0210ec55d006a0cbc10e82650caa49749128325023a1204268923f06ae4ef432544818aba169c2de88c30c3a15249df82da84cb09942de80290afa0c9457b4265843a173c197855d006a1344191810904360d641a8864b0b56408c9de83250bd607040ac84e90aae))) (q (ReplayFast.packedGroup 6 0x264282873309fe01a416684450a420b22166c2b508020ae404c85050e6618a427984ff277a0b34234802106f2031a166d1610076418215ac4ff050b01a46f683f905724ef42428285021304242444285856a50b49b586ab252207941fe407b9d760b348f340158316052c28c400b8016005403d8518817b0a1405e82dd05c20a8414f8661047608e42e644ab814a2a1406243bd81a640a2108c00f18ce10bc1ef41738e36144a0b3c18b027a052c9f88751241e059c10894cf011a0fbc18984951682032c299875d093a44c41da90a102e60ef41b5890510021fa45f0842d0bd9084631e823b03160c9418e84ab00d204f40a58751241e059c1f78b41042215fc3ae852f09660fbc5ef83772406447a299c0692ca114be944831f2ca114ae00b82dc8a47109c1fe43ef87de542c29183f91855148e046842f07f207421f7c49b011a542c1f78c01083710bc20443ef86fa0f460468b4f085e106a19ecf670db503ce08685411685019e34488828077087437b86fd0e0203cc033868d0cf603cc96d879f0d060c8c288803b1fa2180c211914f07de07940f3833d2cda496c41740f3a19e0ee4ad480eb079e0f4420f86550aba03ca033c21d0cf6019c1e7855d0c05019e38886fd043a108c0f080eb03ce079437b8683229e22bc28292db0f3e1c0404c84f308161a0c346970b12ca00ecaff80d100cd087610e867b0d1a0fec38091590e021bf437b84ff07f6148c1f9852a843b1c041fd83f30dfa1bdc27f8523043a14ae46583ce843b19ec346821c8a4719ec346868325f213443e6821d8c9a41641f28ded0819000e001821c83d3000c0f441098006042217ac00305e9093e001824e8423000c10841278006049a03ac00300e9148600186e0855b000c15644a18006128210dc00304350086001802082c7000c0b141eb800607aa046c00301191476001876a85fb000c17e4517800619fa007c003001d140e001874c89fb000c48044f780061552268c0031e69133e001870e8997000c2ba44b580062502259c0030e0512b6001888a8957000c76244a38006344224cc0030d811226001864a890f000c34044858006198a197c003065d0906001824088fb000c3d541c180060702234c0030be511860018ab88897000c2f54449800624b2222c0030b9d1106001857c882b000c4d0440d8006155a1f3c0032bc90f7600186ca8787000c5c643a9800625ca1aec00309ed0cd600184d08637000c8394319800616fa18ac0030e9d0c0e001848885f3000c57f42f38006348a173c003196d0b560018ae2859f000c69842cb800633aa159c003166d0a360018cfa8517000c165427b80062e72137c00319c909b60018d5884bb000c6a9423180063432117c003165107260018af4837b000c55541b3800635320d3c003199904b6001812c8243000c09041138006044a0c6c003194d06160018d8682ef000c663416f80062dda0b5c0031659057e0018c9a827f000c6c6411d800633fa07fc003161d02fe0018d448157000c5de40a780062ce2052c0031ab5025e0018cce8107000c6ca4065903205548e992db0149006e00d8083008a024c11383c910ca0eac1fb8401012e55bc032409780065314362876b0e1e03fc3864065aa46374a00dc01b025601940498227298a1b1499891e50625019600d94c5012601a42a98f09044e202c985878b0eaa487c783401ba98a1b1404180691e12024c1e483ab003610340328313011e01fc04b8e150392370a04bc003008a025c268818f2a460bf4a618460812f000c1f3847b0a8e196c38740658006020c034801b081a1b14049822704d2202cab780650ed5006ea6280690126089c1f980a723ca000c04186c5298a024c1138069008a0f2443283f3012e1344a91818f07560c4c04794c32b2e055c17e811706661a942e091e71e1249ac00d8f730be23bfa053cf09044e38548ef8e0f04f212ca04bd1d30c0626ec0aa80ff25f61efc210831920ea029a041c093044e1b14a6280828037006c7dc40938006396c0748f0700363c2431a86c5298a04b4049800725c1024e001818b042e2cda041c957051501be00b82d880cf019c8984017802e152c049403b895a177c7e840178466000c03782d51e12005c003803b01d209b404b8db51e2a09f404140978dda085c0c594c50d8a2cea01dc01705aa3c24049845b059e001c15c803b1c321bb4117403b802e0b54784809308b60b3c15c809701563af4774855100762f341d487b90f7a3e5c3e2881f01a60fec27c8ef9227e10a4216890902d502ae00182b905aa0b3c0498017012e3c2437680ab1d5e171c1fd84f910263b7440d815f038102ae16a8f09002e1bb415c82cf0126025c5e285c70b8a02aa04bc007092101be00b80070655005e04982cf00920b5400382b90ad60c84344867d01a6030403780170052127482f907505f20ff4040816e802f000c1678093009219f434483210ad6001c00b8449264e315417c964503ca079c9f68128802f024c00b804927e20b5415c82cf01a603040378689064220dcacd8d54802f0b3c0498321075602fc02483210182005c253833c802f0b5415c82cf0126034c060806f009219f434483210ad6001c04b8003106e128424e89830a22005a04bc1a7049501be00180490d120c842b58007031e4abc1c18385241e07740ef81e10e32) (q (ReplayFast.packedGroup 6 0xda4190852d25860a1c298942b04cd041e1fd800518e61032061c42f191902de59d959d166500ee01d8251020e098c0d5837d07f20c4201dc1d904a20a3c188959d04ee098c0d5829d092624143fe87ef10021fa4083832f00760ebc1d680b7043e08741b78398816f567413b8251020e0a74249826303560de41f082ad04fe02dc841905b00262da41cc83db04060ed403294f88077094414783112b3a0cbc13b8107053a124c13181ab03b20de41f089050ffe1de43fe87ef03da0ab413f80b7032a030c056801706de06dc1cc812b043a2a7c01d87ba843b0944083834b2712080a061d59d065e00d4156827f016e098c0d5841108160f6c10e905b0186235c9ea821f086a5642128c00507c20aac13f80b7277a0c4418182630c420a9c1cc913312160af41018617285e09440ec42a7a77a0a9a156c27f016e098c0d584db09c209dcace83108557063c13b42a78622098c1bb81aa853b00142a583e084ff09fc14e818f053a0134144831104c606ac19783e31d864b6c1bb839903524a7447395b3221a16ec4db83ad01a2102a14ec28906220a3e13181ab06fa041a0d1c4f32b3a00d40d1428989e6567401a832f03471a2c8cc81a284c7408c04c8263062109fe00283e084c7098c197828904c609fc083837107320dec1f0933f006a0ff411d82e08513041c1bd80d307c109fe083837b07c2034c0f0810706e20e6485582ed02a218ec1974263820e0dc41cc837b23620f8212cd4bb0fe5094634e872c849b0a24021828e847b170c36686d11f91035e40087e922160ed4210841f01ae1c8430241cb886e072a0d1c3e321b6233c2799297034656ec93141e79f42079c86740559f4256a41dc81e7086a015421041eb90722114398863508ad072e3f287ef082d071606081c482e7125c3f9955d107618d435c41458d3e4f3a037c06f05b904d628892e882630084694842d05a103ce070826d25b203a62168d32819b594404e40c9880e151420840818756133a031c043000a006c7c6404382e6005c031856b008601a406486b5026208cc19280cd01d212b40a2807d074621f4424808120f626040b4934d2126161c85782590cc208342f0871b0b4a0fb40088135039608248a584471a4203cc1aa8903060e3d842ca827a8397087423c414580860cec0a241bf8d6a4d2c1ac8e5482470f3c74e812281d305cc119804300c60c9406486b5002e03a40348029255e0b740df836b20be4d5424e41bf8d6a032c21783a882630c8403140c980c60c840b980c90261047608e834d056504c603181bf00860c940b980170ad601a401483a310fa072c040909520f64d345649093215e1ce4098821d2295072e0df80e91d3a018c0b981bf0052005c03481cb0cee0fbc07188c305b9072e03181bf02e6010c19280cd002e15ac07480690626038c16e83cb089217dc82384a0837f08cc0b9c005001e4bc4058c069021d018e03192f1298a018c97886c5000a003c1eb80b1031e072a058c06325e21b1400280b101d201a4a8a8c6b19260df490080248163018c074817303d6063c0df808f04fe54946048501000e4bc436280e90086565c0ab87d30e1602c20dfc06302e64bc4362831300c6010c11e852725e203a42a480e32a4a01f40df81830df2098c49a831f027a50dc849872323e107ae03192f10d8a00141ae41cb885e322a0b9c06325e21b140028c7a80cf07bc222406380ce03a4a9280e9002e018c033823302e600a402180cd047607bc22284cf2b320c64a6241738052126c0a695252a16084c0f540678e7605ca031c1730e760cac57e80e90a8627a4246849102e6010c047807d002226dc153829f109205a4aee95f500c608ec3d680670af617bc278831482e7005c03482dc82b30ddc24c40bb818202ea08ac005001d02760b9838480f73ee47724059801e0b142168c6e80a31484222400580d2001201cc48b0caa152481981f1049a0aac8c3401d803a0b94314400582b20014003807a800b01a403d82b900a200e4a6286c5000a081c83a93310bfa160c7fa831d0626216c131916d2176083428e400580720144362832b00f63c24a62801b2a4a0ae400285490a2e085c1618eb50a5a027481192011096125201cc07b1e120b0c02c807b00920ae4b158f09022a15ac32382c300a200e400283211d6a14b415c8de52a46469c28141159e120b0c15c805100f60124b158039000a0c842b5821721fa016414e882715f609446c44059a046160c75a40519e1201ec02482b9022a01642b092f1266216ac10b800500a20c8414e90231c4e15dc0e5839d06e60dfc581429d8572209c57d847f0539014615c8f0900f6045499892f1042e0ab4017800500a22bea142cd9904fa385203dcab500f501460029525265201420e5caaf0bce06f203dc0691e11014659385e700410016ace8285056a01a4a56800500f65674a8793bd00a2026415c86290d52042203dc00500d2026415c807a800b01a40e591e7056a01a4166832500090b3603482b503960ae46f6840f00d24ef415a80990dba452c70d8307285614ea0e5c099057218a42fe82b500d2072c2a284068397026415c82cd0e660ad40e5809905720b343998217154a0de458342cd856a01a4b8042c9805e006a15ac2b50572026427f8069059216149de82cd2af61c449ea42cd813213da164c2b50572) (ReplayFast.packedGroup 6 0x9c24485ad019605a49a680dd00ed036e0b4934d01ba522c0a793f10a461a448d58043065901b6013848900da0dac0b493b301b603761d683fd03c203ac07786f90311036e00280779c96010c25a406d820a009eace8173004e01b40d9807700420374a91909f0e361c6407080bf01b601c498340e184f6029436684df0fe60f0c3f4917d002609ba06dd52304f6567405281b305161a1480b82cf086a52d406d94af21261fd413787670f4a555c420837705ce003c81f823081bb009c03b80212b3a029403681b30d9a0a2c0b984fd01fe01cc06e940f027209ec0ef81950eea02fc342959f0f620b3c21a80db295e1fe4b0795d504dd0376013846080ef009c3bf95bf08c101b6013817309d654ecab7826d06b203fa013c1ab00da4b6403b9523213e542c38d80271a9e2e641bb8d0922fa05cc1a78ce0804f01dcab784d52a16548c013806d0d0a06ac395817301ba2e5c5cf869b086e165433380f081bb01b434292d9004e01dca85806908b603746a384371f723c1c77d844908a103760d5872b00da009c03b909f0e3a05cc2ca866701ba1a1438c871b069e0ddc66f942b1a0d037634d81f5156501de013806d25b21a140d5817300ee0374070813903c203a416f920681bb05cc0d5806d0d0a4b6401380772b3a03740798b0b16221b34034940f2a7604e455181dd03c2137c1bf95990fea2b343d2802916c203d456e8f0901f218cc13882ea81eb1e7c1f983d90b6216ec0bd40f397ca05ca06ec17300da1a145f28b0880ef01dc1ac8b0880ef199c2ca872b0d360d6435c8b0b107213740e5402781ba07bc03692d90d0a01dc0798d3f26de0eac8ce84f90e3a01a40f08027082103ce03681ab2b3a503c3bf8139172a07740f0837f01d2318403480f30b620eb42b740f398c256642dd847281d319dc34383fc80ef01b496c868502e61ad407a8077160e4dbc1d5919d09f21e5c38e81e1004f11ec01380192b3204cc26883d880ef0d640b9406d80da06ac0b980e91a5601dc69481ef0efe165a03bd52317261cac03b8d330b2a0d6434d8667160a1ae4ab7883f09d61ed485f8d2c80ef548c5c983290d6a542c03b8b05045a34b2074c06d2a4606ac39581730c2a10b40d8810301ba03a403b80e1011604e40a281df03865ad428a40e989d2040c39585950d36199c35c883f0f6a42fc04584eb1e09037616881ef0efe16b2036c06d01ba03a407040dd80da01dca9181ab2b3a05cca9d877f2a1604e4acf87b109aa07b40ee81df086a06e409880dd085a2e4c5828195295e1fe43bd95d512ba336c07b960e81bb06c4194837f295e0f7c3fa87a52baa070c2fc90b5215e0d9203bd5c501e501b603b81b926ea1c64275956f00d203748d78175078206d41f583e9023e01b420880d10a9106e6045842d1a5906d603484eb26ea101c38c83af0d59037603b80dd085a070c1a881b52ade13ac216808a836b10b401d40dd9a5a336c27583512ade2c1203bc07701ba336c1a7817281bb01dc0d5952317260dfc62f8069235e3eb41e080dd07561e5c22180d1037103767d6837f18be12c433783772326340a03bc61503561b3425881730b2a01a4a91872b2b3a10b423b81b108aa13840fd80770bce17942f183df04061fcc3fa87b50fe21f8c3ea84d7038646bc7d683b5040a1a5c34c85250f061e1c3d787c10f3a082c0da83db2552106497180dd05320ddc1d2865d08b613e41d08ec0836b102c06880c10369082e21a84e109621ad41cf83ab05820b44a5a866706ee11d414d8ed8840b18544074203aa4606c40d586b5295e10d47d680ca83f71b3441688290f6a264ca578f31038506aeace84ab2b3a05cc0d5950b1aba427c38e871b00320d3c67490ed07e23bb405192f283eb10dc3f287ef2972416c1da83db083d06aeace80c5162607d403981ab1aba1d14a07877f26ea2e846a08d5103f635240ae877502fe10dc3898fce83f756740fd41abab3a06aa0fdc6850955079633381fa83b3005c7fa41bf8b623d9c15d9110836f1124ad5417f82ba04bc0bf41ab86b22c4a0b9c1b71802548c5a281ab036e3004ace8c07037e13e45fd866703ca2ffc046872f081210b45fc868517fa1a6c0b990be837f07945ff81d9036e3004ace8c07037e06ac204808d2ade2adc216833717f22fec3428667025e4f4c5fe41e5836e3004046840925b210b45fc41d9836e3004ace8c07037e02340ec8b4509d20cdc5fd41d9836e3004ace8c07037e034c8ed8bfb09ba13b45ff41bf800a2f1a0d5c1ab06261024046842f281e30020d5c1ab16860fe418941ab811a10240df83132b8a023420481ab037f10bc60041ab83562d1400291b1178d06ae5ff959d180e1b3404681bf17f610240d58ab703ea06542168bf90d0a2ff40ae90bf04be1dd20dfc313036e1dfc60041b7883602320d5c3ef062506a630b872b0d9e1e9c8d24107a53a237cad8409b837e253c9a54037806e2582024d55f0cee0c5201cc04d080d00de01b81dd071200dc0ce818f0352079438e8741000a0b1c78283fb0846103201bc039001a0124102849b006d012601c800d043214b410596f106d100e6811803909a617fc04d8106807300e42c180490aee041ea89836880730cc41c28719031e041c9de81ab12ea335c90786ff09ca134c2c281a100720a420d5c5fd070a0e0c38d81dd073a)))) (q (q (ReplayFast.packedGroup 6 0x62c2d385b10006053419582172a4a013c4a140658096062c001867509224b145ac84ef0cea252c2d385bd0b6201a4001832b0af6150c4589059037e5772025c5bd0b6201a4001800d11ee012c0ec83250a563eac03281430d52232202dc17b06a6016a032c5bd00960c947d58069001a14ac2d881d911ee000c03281410d522e3a032c5bd001a012c192894b029a01a4295831f0b62076400180650d420bdc9038213097d019600181371ecd013e1af85ba809700140018e4a805f37fc0c1807d030202ec37c4003804e01a400185a7005e1af435d806f08e23b3c254402f8abe000c2d380271296012c4288fab079a01942de942f00d201bc1528737075e1aa43a2802e8097009c03483c700960444037404b879a000c03285bd07f250bc0138069078e022ca9d940f240e1d1402586a7021601bc78495070b06494c02786d51685022e017806580ea062a025c0031296009c034953b240e1a841f981be805f00042208353065d000e1d58003079a00bc0c5821725c200ea017c0690006009c170804b07ce00bc265831f00ca483c1c283831c4e509438c83be80cb157c18f84ad099620dc01383cd02cd012e0348003004e0b8426583cd01bd00be0348003004e0b8426583cd01be408c00c400380d2009c00b802f05b20f341d58003034206da001c027002e0f342af83c700d2012c01783f707560b64032808b064e5674001408b86464b5c0c5959d277a0422027cd971b52367c3e48daa804f0f3400680272662013c2de8093078e157c002800f06ba103497d82d30eda14d4108834b0b95009e01383cd001a16f404983c70abe001420692fb05a60ebc06a85350115009e002800f01320f34479800d0b7a024c1e3855f081a0eac1d792fb02aa0b4c21984870ae614d4013842f14c1024e0c7959d000a024c1ff83df2a4602ce1be80248127548c04983c7000a0094007842d2b3a02bc1be8c74815f11ec1f980a5884219b420f4093800a003c216818f078e0f3462f847b08024b82016ce8f005a3b42045d2e1003d01b60728cb127264f4c65c4055a3a61032029c08d023a0d641a781c8800f001c470403d991607f41eb402b99260df46354027801e0ffc01d82b107ae07941624019800a126c71b80d30056126c0028e37004e220441b8019007a3e049d9903908ba0b5c2b68227063e0c942568092807b00ac24d80051c6e20dc01381bb007a0b5c192831f047612b400d83d524e20c7201ec151028216e47be84a7053e1c54964831f047614dc18c83f307b100ae24d8837000a38dc01e93b31bfe0264013801901a60d1416b845108d608ec3494027800a054c013820100a645b405790750b3a41a44594027800a12e471b4019800a0c1471b84b9000a38dc41b8fb706164a3c0348fad235e57741e0871f05c20c7c11c8661039e44c4b1991708003006403680050002009c217814d001d009e0a683de800300641ee80270166049401589030a1e1ff43f7806d006a05cc244841d000210bc23b8455018a022c86e94af00aa0f6c08180cf1dda1e7c21d80c706ca0eac7848e8f1dc217942f182430f0900060138489082602cc20e801907ba049401589030a1e1ff43f7806d006a001405281b321ba52bc02a831b07563b840008f08816700ac00c806d004e001424480b3085e003c05281b308fa12e426c86cd004220043fe87e90fde015405f831b03aa004cae784b7076a09bc11883db290a107a059c41307ba0a2c1ef80c501161b6425c86cd05a202cc1b2849b0c2e07dc28787fd0f421fbc02a8103019e573c25b90b30eb2075c17440b381161b343cf91d32a7e0f6c1da8103019e26fc25b81d304b100ae002802b0166032c1ef81b101a6379a065c0b301960064013817300e6035c24d841c81af10bc07f40b38032038401380b301ae122403680cb02e601cc00c842f0a1203fcb1082411d1d035e01380dc81670ddc1d2801909ce009c03680db09120f8c0f395b08057032c00c8027006a00140158f0901ae0a2c244842907c602cc77940e1814a10bc06240d781f6032e00c80d7019610146d6849b0051035e065800507be06c40cf80d309ea45945b040cb8032032c06280d71585037686a848881b713bc78240d7804e122440087730516009c17f806d006a0f8c25d81e70a12031c08180d702fe070cb10803a8197009c17f801900da00d40b98489085e435425d850907c60294173802101c6079c96d937701b216c405f853d100218143b9826f02fe588407f4019804e122401380e700da05cc00c807100e62c340c5857101b90066013800518ce01b4065801902c6036c58688d1029a355c070948b1a85038617f817f0ee21f943f7894906ee352c4738d0a81b715c406d818b01bb04f40a586a881b7021406d81e11b6618ea06dc6df07965a84362867707f90066036801925964fc421383cb0dbd006601388d1291601b43448027000a319c01a88d10ae20eac00c81c5102a08d431c91b88197009c240817901e6039a01ec16d02e21c7c01e406d80da032c13d802704ba09b4002800f091200d423083a9291605a49a680db017e037401081c5120a1ff43f780e101a203a40d983e30a123b0c385913081d324143fe877703ea0294a6c851081c3008413d80350426102c0d183db20b606ca065c06d000a003c069875b08c101b6036842f000a) (q (ReplayFast.packedGroup 6 0x63c023801301ca13e4019959d197603741738365000a00bc6ff91db07562dc42088017238a13842168cb3097632b2009c04700660b9c1b280130d0a01c2009c033008e567465d80dd05ce32c40098b710766503c2ac8cb903ca32ca009c0331962011c173836500262b740368cb325b201c62168cac80db00cc023959d197613a4658845b00e200bc045806d217e10dc2de87f3012e4e32009c033008e567465d802f011655bc91584eb192a32cc85f95cb002501c603880e50256011c019802f0116548c5b8812f26622b72038c073006601c409580eb01ba011c017808b09f2467447683ab03c219f41ec83cf00fe22ac6ff869107fa032418583c480e701c4019812b01d62b7402384f9042e011c017808b050610fc4554071825600cc06e802f011608cc3448330808f011c0398071285e00cc02380db06c901ce023803300e6037c65d4073a85e0384023c033196a03cca1780c5241e2b844858351193100ce0398033018a011c07480c701260e040028c3b0196131c382834b1931031e0398033018a011c07480c7019700140398033018a011c0748c3b005e0e1c045404780e6032c019804715c101ce039959d00663344a91837d16f101ce07380ef019e0e0406580d501ce00cc017808b11560dc403940cf8196033a077c0e7005e022ca91922b06960df45b640e7ab3a032c573802f011648ac1a58c9e819700cc06580e72b3a0d5c66840e78066039a065c0330196039e1ab80c481970df401983572a462de2039c07301e103160658cc88127039c66540338066024c217802f0116228c0628ae107f22b9ca0780cf86fa2a72062c0c5069200bc045874508ce16f40ed86c507f2327c0028c3306e20df40788b6d033a127a062c02f0116001461d823307f2332c1a48c9906c6033a049c3f9000a03bc19f80c5005e022c04988f5007600141c9802f011609d41a4837481270fe404940ef805e022c0ed8745000a0e4c2de82332032209204bc6650d8900ce01980972b3a05dc06fd59d006a00bc0458a9b01ea03ba019c03306fa05bc08a91b1019f0dc4078403386fa05bc01982d50dd60014017808b02ee0314038819b0692057a019c02f0116033c0af86eb0066039c91581768067033c0af86a7005e022c37580052a1605dc062811525ca00ca067c02f01160ccc04780cf0696069a067c5bd05ea493412640c5818a037c1b640c581e6033c07b80c505cd03de21780f30a29033e067810101e703cc07b93bd031e332a07bd42f01c103ce811818f01ee03cc5ba40f786ee03c2079d42f00e103c607980f701ce3294078952316dd03c607b8cab01e203cc07b80e7031e329207bc0f31952567465280f581d2011a079c0f3031a3294217848281e756740c78cab01e2503c5b740f186fa3282077c3f9019503ae01794050115036e21782e6808f011c21781a705aa038406d40e981c2039c07482e7022a02640b7836f031a1c141a5815e81d310bc02340e7808e01c406f40e1808e01c49de80df885e025a023c2b700e20db49de836501320e5c2868035005e022c0028393237e0dbc241804706960dd2038c07101be00141c940df80e20adc06f836506fa033c1cb40df81be483c01d40df805e022c286803504660e141a183512ca21c6c068851306e901c6038842f034d01ce1849469169a094c383407180e601c421782d501b70d5c173407181b601c206ec005186d036e01788f5011503560028ac6819f143401a802f2382022a039d02300e301c4217816e80e301c4217837d05cd01c6038842f06ee0632038c02f01161434067804d806a08cc1c28a190e320e0c0ee8367278e0c3c0f181f1052100be134802f241e00bc9de808b01b600bc06a902301ba063c1ca804d00de50bc03980711e12037c1c283830e3207740ef81e101c20b84073925301961654074963d1bd60c940d7828481d300bc02680030815039e11c823b00e20a941518367278e0c3c1908fd111aa09f4b1e40e180e2005c07091f70aba128a070c00504c20b249218dd880e7044c03982d481bf0db40398ae681bb0e5c0398a9c8197032c0d340db805e483c5b040d783fa07e401d40d5800a00bc067818f1875033e002800f085e0e4a063c37d16e900be01780010116031c06a849b019d035601780c701aa00a41ca8dac81ab031c017800101aa022c1a38c992c3e131a063c0d50002001404580c707260d4c01d814d0936024a063c42f018d03560638001011603541aa80ca81ab0004017808b06aa3322067c35315c1032e21782b6818f000404580c706aa069a063c005001e044c00080c702de126c46e40c786fa053404b40c586fa05ba017c001000a022c01780c506aa30fa062c0bb011500be045802f01771d14025917f20321c9a017d59d011602ecadf802f00060eb400d80e306821332017d5bf03de56740628449130e56aca92802f096a533a062d15b01c502fe0028e4a81770004572808a81270e5c1be836c8117022c5ec80932a462cfa049c0930002022c0c78bd88127022c5ec959d06fa2f72045c44f009f10bc046404b8b7a012c021802900fa013c04580a30661022e025804f1f5616f4014950b0796010c0028003083e1034032c02f0661013e02585bd0796010c00285b100061af435d9009209217540cc8a5480971f5c034806f0b7a003482480650096) (ReplayFast.packedGroup 6 0x12c00e8033000a089c2429023277a00e419781c10896103419a83510076116c132403b800a103402b8227088a19f40f88a1902b100e69de855d000600ec01c83e50b3207c201dd0230aba0f2c3df82d307c619f4285402b803a009c01980570aba012c0028283044e063c1e5802b05fa4a04052847b07f60b82015d59d087e13e41074027803a023c0bc80030796012c01b8449049e5674106956f233a07bc14a84eb2b56196200ec269000a009c45b801d044e00ec030802b00d209e4026848f0b02253402583cb081646bc26891d301461eec023402b80d200ec01f8005004e22dc00e8227005609e4026d2431dc900ae13482db00020014247894d098a42ec00c840d004a56741aa802a808f2324033403fa41e22da01dc03b000a490a01dc027044e4502013c04504d20f2403488b7003a089c01380610716483c000803f05c200ecace964306aa117a01fc2690002001411281ff05c21314012836f22fa0d5462d403b800a0b8402a40278006038a00ed1e304d600fc134822700060f2c034804b000a00a400e80c1093a009c093855d00c9009e00280031d3a490c744401d840e01f401f801d09ca15dc3229213081a08340c7898118990086000803300420d4c01d4021885e011c01082b3285e013a010c04f008e0084a17812c8043013ca17801301b2013c0268115008e035c019818502ba014c48582f3004e02ac4c480830972200c010813f09c6065c09d402781b2035c2868193087a1d9407e80ad004d013e0148001022a00cc1a9803b25c2005c57b404d808e143402683352916014a026c033009629e40714047808e0eac0264047808e045415c86b500ed0136027803b0a1a0cbc02381150d6a008423080532916242c11782f910a601340b588030379013e1ac8032808f00cc2178359007500f607180338066013c01e902307a100ce0238033009e0744046842f185500ce0198059007a0ddc1cd890b095e109202cc04f011a0014517804f007a011c0468441085e0cdc036801300e6036402c4073835a06440ca819318422fc41f186e706ce45ec96d95b1221a433c7618369089a46540509131075a0344109406da2660ddc5f84059808e06b4027808d066e061c2178567006600f40468617000a141c1bb8bf1121601645f38c2102b6583c36683d30ff212f202cc0d9011a185c283929d05260f4c0ad890b17cd013e0c7803d80b2011c0868b43009e00f4034806f02720a940ee93c706790166027940f0079013e01984fb000100f6023803d1596013c305403d800a011c01e8bcf108606748bd933f006a0164468403d811a0014036803c80e302f4009406d806a011c046842f0c1206748bd93c70c320166a34897f04922612023c047029a1522023c03306260d5c9de80008067023401d8047031e0004019959d158a0df41544033800a2ac2013c027006a086c0198339121608e41c2806f18e61c6c054925304ae21b2026c42f006a08bc1bb80a70512545c0b58853218d00ce029842f0135009e00280330686010c0078269006a51b4013810e806709a40028035009a016400185bd099601b4007840d085e469c205803307ca05e40f88a61061a14fa036c233009901660268233000a003c01a810e809b0014148800304d213248108d9a806f002c6ff808d000a043c00180768017001408a800b2b3a01340058459280a00cc08a80050016567404c80250026185c02c8169006e10bc1ef83d7080624141b787fd07761e843579147047e02d201bc013000a0454ace8099006a3c2430b83f5191600dc03680710d2a50b45c54071800a567464583f51256249c08a835b006a3c2404c80130c2e1ae42c785930b22093411f902d0f4a1c5c11e8c83171613cc874406dab3a20e43d0902d047e4b345c54037a69a023c37586b71e0e000c0f885c11b5a4ccc770400b806600dc47a800a80b3181c21790cc801700cc0028037022a002c1ff80c3000a31b4047820d245611bc32f8c4f18160d2c649400b802600cc0028115004a00dca02806d011e185c395807107be10bc633820d266248ac983909f2ade002c6d9814b1886318c38e880509d61a7c9e7805880e30014059406d98fa0df46304037800a00045ea837d09360092019c18f006600dc0468005009b2f3c01ec42f08a500de01b9137007900de01b803d8066045401d818f000a10bc5694037a59e00cc08a8033031e00f4036804d000a00dc0388024806f051c01b407199161e2463f869b0e56004c30b878918fe501463b8107279e320a036c033007a01c400280130c2e00cc21783d70f120ac434d88f5004a07cc3969405020e0b1201ec0130066063c036803d00e3001421783fe807b004c0c7803300da00f4002842f077500f6009800500e2023c3c48377004a051c0a49489202a00f426a879922c900f636787350c2e022c0fe803d080601cc333922103d5022e39a8617012a1ff4910842f00e71b4c1eb4071811e3f8a036c08f1fc61e24036800518ad01b6026806d00e2312467e8cf9035101c606c86cf0e56185c0028c8b124e31fc67c84d713261fac3d294051a3e402c63b8247048a0a5c33392b3221624342c98439085a0e42036c00507e901360028c8c8067483c0c7803b00660234023c42f157d00ce0c7803506860134037838324b207842948539005f0ff41974013808e))) (q (ReplayFast.packedGroup 6 0x60038027046600cc000804b099618f2003c0010096009c119823b09960f9c3078166800300048118007285e0002003c0090026010402180011bfe11b40c78007070a4ef41a1807f03c6594438c854702861c2400887530719001e02080430446024415780330602017c02e845b000e0c8c34781650a7e17d43788462800f010c1808a91000e09cc376851f106a1f0404083a106c1004e0048001288a004c192920f101600ca009c0890066038c04480132c9a006c1ea401380660004033895700360062004c001204600046ff82b9002600240218063241e0c9c9de942f00de231c260880b005247bc03080cd0ad226dc0329244801300046ff806f001200049078dff00de00f4019880b002e006636483d510aa593403640178002483c019880b04760e0c0ee942f277a004c0c7801b1ff648fc03c850b0ec1004e0008dff0026483c01e806f002e010c014807f010e0c9cb28809d253601ca00bcdff000201bc00b800980120d0a00bc001241e00f4009964d1b9d004e9658001277a015c0338383007601140ee81df0026010c119823b047201b47c58017064219f47e8804f226204a416083d4802f004c0218001241e08cc019805700ce01b49de92cb1bfe3c2423186ed2c7a09f46da40138002019c02b8049241e37fc40589d90762014c0194001806e006400b800111ee00f436286c9064a202c0198023005500060098043006e08cc00c803d002e37fc36483d520322154b2680710001004e01b803d1bfe01bc00b80191016594419883271a4a00cc33b955103c601fc94d8013061601ca00bc037003237fc00b88f725961b14192880b05c2261420080331cda54ec0154017803200dc36290192d4219dc01c8043002e085c0009209077a00ba000c233000200cc00b8dff029a016c03b8bc9010600842524039803200dc01e8dff00de053440582e1064e00cc069955100fe4a6c026824a806f006401b86c5064a006401b846d12ae0a441f7403780324cc40c583ef0086479200cc08b006e00641198026803300cc000801901da00841a9835506fa02da01bc1790116524c01b803901c6524c6ff895700fa021403d804700b1022e044803d1bfe009c4ad806d00dd00f6126803c8113009c0219445004e00e6021818b064a16846ff852b027a006c18e83d52c9a00e4392403785c600da005c2e30015020e17180ba80430b8c010407b85c60892009c625002501deb728012800f001c73a407585f6004a039c2e31c4101b6330801280cf335c0094065800e119202cc2e32445015e713801280ab2ecc009405390de004a028d1190025013e12d801280930bbc00940458542004a01dc29f002500e61788012804f001c72d40119ce6001e0348007044e009c4ab80030021009e84c802700920232013c027044e001c0018290804f09a484c401d885e2712008c00524860884003c01d004e001c0bc801100ea001404783c90076023401b91d3007100460138007030604f40c0814702f20074113803b0c4e002c034801105c63c24a1b8669246620ac757403b804e001c0c1813d0302089c03483170021001e0038005001e00ec00180b0807700740198045031e001c002800f004e01040349523007648cc03d87970bae16f408d4045800e00140078035008a0126001810e808b089c05f403baa4601a439984e5013e1e02003c027008200740198dff2382089c03f80070076055c08b94c3031e011400183c9075a02bc126804d0092212c17e4049ab3a24cca838ffb0412099a022c027008200740198dff2382089c03f80070076530ca2f818f0a1a48cc15c8023008a175c1e583a6808b48cc1138e6b079e01ec11584150f220f143ec862c8047012c0118b570499001e113802700820074019807f005637fc8e0803b008a000c1e483ad021e01241a1800707ee1efc0f4404982ae045c10a841526da1a940aa82be808b089c92f403b9bfe0eac31c80c1038a232416d402b9bfe470402592cb029a50bc86183b71cf240641268157284a530c024803b023201bc1b3802a80734d5c2294027807201a4013803f800a043c0074023879e01a46928161004659a405c879e8073009c03180390ad2011401f959d003a0eac0278179041a571c998807d10fa41d484f950b006e36cc26680890e3a4b5c0e381cc809f00e401f802700c60074113803300fe231c2b483ab2b3a47bc026c0690db6130c73c901922222d5a01cc03f031e009c00e803902f20834ae39331010a01f443e90751b6645b41f78037038e048a01cc01d0572009c114878b0eaa1e443ec8227007e018c019807f010e231c019818f0a1a0ae40348227246600e41e7807b082a10c49b6841302fa011eb28886c807f007401f83c9008e023c90783ef011e00740bc824f006d011e01f83ab075a0f24022802700c60074019804d04ca12141d6803307560994034822702120eb497d86fb008e14d41f18134809b007401980692382089c01388c7007e0eac1e4804500c650bc73c803b008e0cbc244805106921724146812108560b2a023cd6b05c100fe00e82b9044e51b201dc7db04aa17ec82740398d6a48cc03483cf0b1601ec827851b0b822392015c6251c41009e1138331004e00ac025801d00660a0c113803b0e160f2c01c810925f647e201cc2830e16001401c81e3081900ee013802b0aba) (q (ReplayFast.packedGroup 3 0xc0bc8269006a009c02182370502062c80888f30ea20c942d5800100aa01d400b93d50049006e001800b0046062c192801b07b1002e047800280030004005401f8002007a007c001001d009600081a4804700043af40218002009200ec00114c1006600086c2801b0004006401780020142009c001191900260008c5680070004002801100124a04009959d0b6a01a4784800304d2009c7708043050236b400b83250642083c708845b0059005e7478027008636b41348f0b002e3844a688bc2802f009c0218dad0062001403585c1071d004e00080050c260074007401180960026034803f00030004003c043004d) (ReplayFast.packedGroup 2 0x6063c00040038002483c00080050006004400f9023277a242c00c40038006483c0004003800a000c00093bd000e000c0028011085e007400080052046008448583770011001e21780128007001400740018002001c00640018006006c000959d041a548c00580150b6a16ac01240018036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39034 : (runProg 6 (evenMask 217) (s39034,get4 s39034 0) p39034).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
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
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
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
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h44 h88 h90 h92 h94 h100 h102 h104 h108
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6381 u24 24) u44 44) u88 88) u108 108)
  have u95 := (R (R (R (R Z6382 u24 24) u44 44) u88 88) u108 108)
  have u47 := (R (R (R (R Z6383 u24 24) u44 44) u88 88) u108 108)
  have u111 := (R (R (R (R Z6384 u24 24) u44 44) u88 88) u108 108)
  have u28 := (R (R (R (R (R Z7507 u24 24) u44 44) u88 88) u92 92) u108 108)
  have u30 := (R (R (R (R (R Z7517 u24 24) u44 44) u88 88) u94 94) u108 108)
  have u40 := (R (R (R (R (R Z7547 u24 24) u44 44) u88 88) u104 104) u108 108)
  have good : Claims4 f s39034 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z785 79),Z4757,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1968 102),Z5264,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2792,Z7049,Z2792,Z2792⟩⟩,⟨⟨(R u100 Z180 100),Z4020,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1000,Z4887,Z1000,Z1000⟩,⟨Z2172,Z5405,Z2172,Z2172⟩,⟨Z3003,Z7291,Z3003,Z3003⟩⟩,⟨⟨Z390,Z4236,Z390,Z390⟩,⟨(R Z1257 u26 26),Z5000,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u102 Z2389 102),Z5652,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3220,(R (R Z7555 u24 24) u88 88),Z3220,Z3220⟩⟩,⟨⟨Z593,Z4526,Z593,Z593⟩,⟨Z1606,Z5124,Z1606,Z1606⟩,⟨(R u113 Z2624 113),Z5850,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3814,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4781,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z2025 u104 104) u111 111),Z5303,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u127 Z2841 127),Z7133,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4072,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1053,Z4909,Z1053,Z1053⟩,⟨Z2229,Z5443,Z2229,Z2229⟩,⟨(R u127 Z3045 127),Z7375,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4288,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1323 90),Z5038,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u49 Z2514 49),Z5704,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3254 127),(R (R Z7626 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4634,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5147,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2678,(R (R Z6779 u24 24) u88 88),Z2678,Z2678⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z922,Z4801,Z922,Z922⟩,⟨Z2112,Z5326,Z2112,Z2112⟩,⟨(R (R Z2908 u88 88) u104 104),Z7187,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u102 Z283 102),Z4120,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u30 Z1084 30),Z4934,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2327,Z5491,Z2327,Z2327⟩,⟨(R Z3119 u92 92),Z7449,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u90 Z491 90),Z4356,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R (R Z1390 u92 92) u95 95),Z5060,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u113 Z2538 113),Z5737,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3294 127),(R (R Z7782 u44 44) u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z710,Z4696,Z710,Z710⟩,⟨(R u100 Z1800 100),Z5192,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2700,Z6884,Z2700,Z2700⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3958,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z965,Z4845,Z965,Z965⟩,⟨Z2143,Z5366,Z2143,Z2143⟩,⟨(R u113 Z2958 113),(R (R Z7213 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4174,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1128 u88 88) u94 94),Z4962,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2358,Z5603,Z2358,Z2358⟩,⟨(R u127 Z3163 127),(R (R (R (R Z7526 u24 24) u44 44) u88 88) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4466,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1493,Z5082,Z1493,Z1493⟩,⟨(R u113 Z2571 113),Z5820,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3372,(R (R Z7843 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z744 79),Z4736,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1896 u38 38),Z5236,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2753,Z6944,Z2753,Z2753⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3765,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z789 79),Z4765,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5285,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u102 Z2796 102),Z7078,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z184,Z4034,Z184,Z184⟩,⟨(R (R Z1018 u88 88) u92 92),Z4894,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R Z2183 u108 108),Z5412,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u90 Z3007 90),(R (R Z7310 u24 24) u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4248,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1262 90),Z5006,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u102 Z2394 102),Z5658,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R Z3227 u94 94),(R (R (R (R Z7559 u24 24) u44 44) u88 88) u108 108),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4536,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u95 95),Z5131,(R (R (R Z1656 u88 88) u94 94) u95 95),(R (R (R Z1656 u88 88) u94 94) u95 95)⟩,⟨(R u113 Z2635 113),Z5863,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3488⟩⟩,⟨⟨⟨Z35,Z3829,Z35,Z35⟩,⟨(R Z885 u26 26),Z4786,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u40 Z2038 40),Z5308,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u127 Z2850 127),Z7146,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4092,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1063,Z4917,Z1063,Z1063⟩,⟨(R (R Z2237 u108 108) u111 111),Z5452,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u127 Z3056 127),Z7395,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z455,Z4298,Z455,Z455⟩,⟨(R (R (R u90 Z1336 90) u92 92) u94 94),Z5044,(R (R (R u90 Z1336 90) u92 92) u94 94),(R (R (R u90 Z1336 90) u92 92) u94 94)⟩,⟨(R u113 Z2526 113),Z5725,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3265 63),(R (R Z7743 u44 44) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4644,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1737 u38 38),Z5173,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2682,(R (R Z6797 u24 24) u88 88),Z2682,Z2682⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z938,Z4810,Z938,Z938⟩,⟨Z2119,Z5348,Z2119,Z2119⟩,⟨Z2912,(R (R Z7197 u44 44) u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u102 Z288 102),Z4130,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u30 Z1094 30),Z4939,(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨Z2339,Z5504,Z2339,Z2339⟩,⟨(R (R Z3123 u92 92) u108 108),(R (R Z7482 u44 44) u108 108),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨Z498,Z4426,Z498,Z498⟩,⟨(R u28 Z1400 28),Z5066,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R u49 Z2543 49),Z5742,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3298 127),(R (R Z7789 u44 44) u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z719,Z4712,Z719,Z719⟩,⟨(R u100 Z1848 100),Z5200,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2717 49),Z6902,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3980,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z970,Z4853,Z970,Z970⟩,⟨Z2153,Z5370,Z2153,Z2153⟩,⟨Z2979,Z7254,Z2979,Z2979⟩⟩,⟨⟨(R u79 Z340 79),Z4184,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1153 u24 24) u31 31),Z4979,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2367,Z5607,Z2367,Z2367⟩,⟨Z3175,(R (R Z7530 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z544 79),Z4482,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5086,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2575 113),Z5833,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3412,(R (R Z7847 u44 44) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4743,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R u102 Z1905 102),Z5244,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2776 u38 38),(R (R Z6955 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3793,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z793 79),Z4769,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R u102 Z1976 102) u104 104),Z5291,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2801,(R (R (R (R Z7090 u24 24) u44 44) u88 88) u108 108),Z2801,Z2801⟩⟩,⟨⟨Z188,Z4042,Z188,Z188⟩,⟨(R (R Z1022 u88 88) u92 92),Z4900,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R Z2188 u108 108),Z5416,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u90 Z3011 90),(R (R Z7316 u24 24) u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u1 Z414 1),Z4262,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1268 90),Z5010,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u111 111),Z5662,(R (R (R Z2501 u104 104) u108 108) u111 111),(R (R (R Z2501 u104 104) u108 108) u111 111)⟩,⟨(R u63 Z3233 63),(R (R Z7563 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z618,Z4544,Z618,Z618⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5137,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2652,Z5870,Z2652,Z2652⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3845,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z889 u26 26),Z4792,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),Z5312,(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨Z2860,Z7159,Z2860,Z2860⟩⟩,⟨⟨Z261,Z4104,Z261,Z261⟩,⟨Z1071,Z4921,Z1071,Z1071⟩,⟨Z2295,Z5458,Z2295,Z2295⟩,⟨(R u127 Z3063 127),(R (R Z7403 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z474,Z4308,Z474,Z474⟩,⟨(R (R (R u90 Z1340 90) u92 92) u94 94),Z5051,(R (R (R u90 Z1340 90) u92 92) u94 94),(R (R (R u90 Z1340 90) u92 92) u94 94)⟩,⟨(R u113 Z2530 113),Z5729,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3270 63),Z7758,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z689,Z4660,Z689,Z689⟩,⟨(R u102 Z1755 102),Z5177,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u100 Z2687 100),(R (R Z6803 u24 24) u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z950,Z4827,Z950,Z950⟩,⟨Z2130,Z5352,Z2130,Z2130⟩,⟨(R u113 Z2940 113),(R (R Z7202 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u102 Z292 102),Z4142,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1109,Z4945,Z1109,Z1109⟩,⟨(R Z2345 u111 111),Z5508,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3136 63),(R (R (R (R Z7496 u24 24) u44 44) u88 88) u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4448,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u28 Z1404 28),Z5070,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u49 Z2547 49),Z5746,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3317,Z7804,Z3317,Z3317⟩⟩,⟨⟨(R Z723 u94 94),Z4722,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5205,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u113 Z2732 113),(R (R Z6912 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3665⟩⟩,⟨⟨⟨Z141,Z4000,Z141,Z141⟩,⟨(R u28 Z978 28),Z4857,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z2157 u44 44),Z5393,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2991 u26 26),Z7281,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z346 79),Z4192,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1168,Z4986,Z1168,Z1168⟩,⟨Z2380,Z5634,Z2380,Z2380⟩,⟨(R u30 Z3197 30),(R (R Z7538 u24 24) u88 88),(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R u79 Z555 79),Z4496,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u30 Z1504 30),Z5091,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2594,Z5839,Z2594,Z2594⟩,Z3432⟩,⟨⟨(R u15 Z761 15),Z4747,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1923,Z5254,Z1923,Z1923⟩,⟨Z2781,(R (R Z6996 u44 44) u108 108),Z2781,Z2781⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3800,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4776,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2003 u47 47),Z5297,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u63 Z2826 63),(R (R Z7094 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z221 65),Z4056,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1046,Z4904,Z1046,Z1046⟩,⟨(R (R Z2210 u44 44) u47 47),Z5439,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u63 Z3023 63),(R (R Z7357 u44 44) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4270,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1277,Z5032,Z1277,Z1277⟩,⟨(R (R (R Z2505 u104 104) u108 108) u111 111),Z5690,(R (R (R Z2505 u104 104) u108 108) u111 111),(R (R (R Z2505 u104 104) u108 108) u111 111)⟩,⟨(R u127 Z3248 127),(R (R Z7592 u44 44) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4552,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5143,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2670 u36 36),(R (R Z6734 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3858,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z907 90),Z4796,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z2086,Z5320,Z2086,Z2086⟩,⟨Z2886,(R (R Z7174 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨Z276,Z4112,Z276,Z276⟩,⟨Z1076,Z4929,Z1076,Z1076⟩,⟨(R Z2317 u47 47),Z5462,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R Z3092 u44 44),(R (R Z7408 u24 24) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z485 u26 26),Z4326,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1381,Z5055,Z1381,Z1381⟩,⟨(R u113 Z2534 113),Z5733,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3274 63),(R (R Z7762 u44 44) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z702,Z4676,Z702,Z702⟩,⟨(R u100 Z1796 100),Z5188,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2691,Z6870,Z2691,Z2691⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z961,Z4834,Z961,Z961⟩,⟨Z2135,Z5360,Z2135,Z2135⟩,⟨(R u113 Z2952 113),(R (R Z7209 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4160,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1124 u88 88) u94 94),Z4951,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2351,Z5596,Z2351,Z2351⟩,⟨(R u127 Z3152 127),(R (R Z7500 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z512,Z4458,Z512,Z512⟩,⟨(R u28 Z1414 28),Z5076,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u49 Z2551 49),Z5750,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3326,(R (R Z7833 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z735 15),Z4732,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z5218,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R u113 Z2743 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3694⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4006,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u28 Z985 28),Z4882,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2168,Z5400,Z2168,Z2168⟩,⟨Z2997,(R (R Z7286 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u40 Z360 40),Z4212,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R (R Z1179 u88 88) u95 95),Z4990,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u102 Z2385 102),Z5639,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3211,(R (R Z7545 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z565,Z4510,Z565,Z565⟩,⟨(R u30 Z1514 30),Z5100,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u49 Z2610 49),Z5846,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3452⟩,⟨⟨(R u15 Z765 15),Z4751,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1958 102),Z5260,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2788,(R (R Z7030 u44 44) u108 108),Z2788,Z2788⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z786 79),Z4760,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1969 102),Z5265,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2793 102),(R (R Z7054 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z181,Z4024,Z181,Z181⟩,⟨Z1006,Z4888,Z1006,Z1006⟩,⟨Z2179,Z5408,Z2179,Z2179⟩,⟨(R u90 Z3004 90),(R (R Z7293 u24 24) u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z400 u88 88),Z4240,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1259 u26 26),Z5001,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2390,Z5655,Z2390,Z2390⟩,⟨Z3224,(R (R Z7556 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨Z602,Z4528,Z602,Z602⟩,⟨(R (R (R (R Z1653 u88 88) u92 92) u94 94) u95 95),Z5125,(R (R (R (R Z1653 u88 88) u92 92) u94 94) u95 95),(R (R (R (R Z1653 u88 88) u92 92) u94 94) u95 95)⟩,⟨(R u113 Z2632 113),Z5851,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3816,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4782,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z2027 u104 104) u111 111),Z5304,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u127 Z2846 127),Z7134,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4076,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1057,Z4910,Z1057,Z1057⟩,⟨Z2230,Z5447,Z2230,Z2230⟩,⟨(R u127 Z3049 127),(R (R Z7389 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4292,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1324 90),Z5039,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2515 49),Z5705,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3257 127),Z7735,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4636,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5165,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u100 Z2679 100),Z6783,(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z924,Z4802,Z924,Z924⟩,⟨Z2113,Z5341,Z2113,Z2113⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7188 u24 24) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z285,Z4122,Z285,Z285⟩,⟨(R u30 Z1085 30),Z4935,(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨Z2328,Z5492,Z2328,Z2328⟩,⟨(R (R Z3120 u92 92) u108 108),Z7475,(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u90 Z495 90),Z4360,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R (R Z1392 u92 92) u95 95),Z5061,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u113 Z2539 113),Z5739,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3295 127),Z7783,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z712,Z4700,Z712,Z712⟩,⟨(R u100 Z1801 100),Z5195,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2705 49),(R (R Z6887 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3974,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z966,Z4848,Z966,Z966⟩,⟨Z2144,Z5367,Z2144,Z2144⟩,⟨Z2961,(R (R Z7214 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z331 79),Z4176,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1129,Z4963,Z1129,Z1129⟩,⟨Z2360,Z5604,Z2360,Z2360⟩,⟨(R u127 Z3164 127),(R (R Z7527 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4468,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1494 u94 94) u95 95),Z5083,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2572 113),Z5821,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3380,(R (R Z7844 u44 44) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z747 79),Z4738,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1899 102),Z5239,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2755,Z6945,Z2755,Z2755⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3769,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z790 79),Z4766,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5288,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2797,(R (R Z7082 u24 24) u88 88),Z2797,Z2797⟩⟩,⟨⟨(R u100 Z185 100),Z4036,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1019 u88 88),Z4896,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R Z2184 u108 108),Z5413,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3008,(R (R Z7311 u24 24) u88 88),Z3008,Z3008⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4250,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1264 90),Z5007,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2397,Z5659,Z2397,Z2397⟩,⟨(R Z3228 u94 94),(R (R (R (R Z7560 u24 24) u44 44) u88 88) u108 108),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4538,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R (R (R Z1657 u88 88) u92 92) u95 95),Z5134,(R (R (R Z1657 u88 88) u92 92) u95 95),(R (R (R Z1657 u88 88) u92 92) u95 95)⟩,⟨(R u113 Z2636 113),Z5865,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z886 u26 26),Z4787,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u40 Z2039 40),Z5309,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u127 Z2852 127),(R (R Z7147 u44 44) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z244,Z4096,Z244,Z244⟩,⟨Z1064,Z4918,Z1064,Z1064⟩,⟨(R (R Z2238 u108 108) u111 111),Z5453,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u127 Z3057 127),Z7396,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z459,Z4299,Z459,Z459⟩,⟨(R (R (R u90 Z1337 90) u92 92) u94 94),Z5047,(R (R (R u90 Z1337 90) u92 92) u94 94),(R (R (R u90 Z1337 90) u92 92) u94 94)⟩,⟨(R u113 Z2527 113),Z5726,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3266 63),Z7747,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z669,Z4648,Z669,Z669⟩,⟨(R u102 (R u100 Z1749 100) 102),Z5174,(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨(R u100 Z2683 100),(R (R Z6798 u24 24) u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z941,Z4811,Z941,Z941⟩,⟨Z2121,Z5349,Z2121,Z2121⟩,⟨(R u49 Z2920 49),Z7198,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u102 Z289 102),Z4132,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1095,Z4940,Z1095,Z1095⟩,⟨(R Z2342 u111 111),Z5505,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3124,Z7484,Z3124,Z3124⟩⟩,⟨⟨(R u90 Z499 90),Z4428,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u28 Z1401 28),Z5067,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u49 Z2544 49),Z5743,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3299 127),(R (R Z7790 u44 44) u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4714,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u100 Z1854 100),Z5201,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2719 49),(R (R Z6903 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3984,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u28 Z972 28),Z4854,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2154,Z5371,Z2154,Z2154⟩,⟨(R Z2988 u26 26),Z7255,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z341 79),Z4186,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1154 u24 24) u31 31),Z4980,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u102 Z2376 102),Z5629,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3177,(R (R (R (R Z7534 u24 24) u44 44) u88 88) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z545 79),Z4484,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1499 u95 95),Z5087,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2576 113),Z5834,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3417,(R (R Z7848 u44 44) u108 108),Z3417,Z3417⟩⟩,⟨⟨Z758,Z4744,Z758,Z758⟩,⟨(R u102 Z1906 102),Z5245,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2777 u38 38),(R (R Z6956 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3794,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z794 79),Z4771,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1977,Z5294,Z1977,Z1977⟩,⟨Z2806,(R (R Z7091 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z200 1),Z4044,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1023,Z4901,Z1023,Z1023⟩,⟨Z2189,Z5417,Z2189,Z2189⟩,⟨Z3012,(R (R Z7317 u24 24) u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u1 Z415 1),Z4264,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1271 90),Z5011,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R (R (R Z2502 u104 104) u108 108) u111 111),Z5683,(R (R (R Z2502 u104 104) u108 108) u111 111),(R (R (R Z2502 u104 104) u108 108) u111 111)⟩,⟨(R u63 Z3237 63),(R (R Z7564 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4546,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5140,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2658,Z5871,Z2658,Z2658⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3847,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z901 90),Z4793,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),Z5314,(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u40 Z2862 40),(R (R Z7163 u44 44) u108 108),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R Z270 u38 38),Z4106,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1072,Z4924,Z1072,Z1072⟩,⟨Z2300,Z5459,Z2300,Z2300⟩,⟨Z3068,(R (R Z7405 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R Z482 u26 26),Z4310,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1341,Z5052,Z1341,Z1341⟩,⟨(R u113 Z2531 113),Z5730,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3271 63),(R (R Z7759 u44 44) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u30 Z690 30),Z4664,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u102 Z1756 102),Z5183,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2688,(R (R Z6804 u24 24) u88 88),Z2688,Z2688⟩,Z3561⟩⟩,⟨⟨⟨Z87,Z3882,Z87,Z87⟩,⟨Z951,Z4830,Z951,Z951⟩,⟨Z2131,Z5355,Z2131,Z2131⟩,⟨(R u113 Z2943 113),(R (R Z7205 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u102 Z293 102),Z4144,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1112,Z4948,Z1112,Z1112⟩,⟨(R Z2347 u111 111),Z5587,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3138 63),(R (R Z7497 u24 24) u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u90 Z504 90),Z4452,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u28 Z1411 28),Z5071,(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨(R u49 Z2548 49),Z5747,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3318,(R (R Z7809 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z727 15),Z4724,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5206,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2733 113),Z6913,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3668⟩⟩,⟨⟨⟨Z158,Z4002,Z158,Z158⟩,⟨(R u28 Z979 28),Z4858,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z2159 u44 44),Z5394,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2992,(R (R Z7283 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨Z349,Z4204,Z349,Z349⟩,⟨Z1171,Z4987,Z1171,Z1171⟩,⟨(R u102 Z2382 102),Z5635,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3198,(R (R (R (R Z7541 u24 24) u44 44) u88 88) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z556 79),Z4500,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u30 Z1508 30),Z5095,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u49 Z2596 49),Z5840,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3434⟩,⟨⟨(R u15 Z762 15),Z4748,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1955 102),Z5255,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u102 Z2782 102),(R (R Z7022 u44 44) u108 108),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3810,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4778,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2015,Z5299,Z2015,Z2015⟩,⟨(R u127 Z2834 127),Z7103,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4058,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1048,Z4905,Z1048,Z1048⟩,⟨(R (R Z2211 u44 44) u47 47),Z5440,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u63 Z3024 63),Z7359,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4272,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1280,Z5033,Z1280,Z1280⟩,⟨(R u49 Z2509 49),Z5692,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3249 127),Z7599,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4624,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5144,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2671 u36 36),(R (R Z6750 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z908 90),Z4797,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2095,Z5323,Z2095,Z2095⟩,⟨Z2896,Z7178,Z2896,Z2896⟩⟩,⟨⟨(R u102 Z277 102),Z4114,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u30 Z1081 30),Z4930,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R Z2318 u47 47),Z5463,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3099,(R (R Z7409 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨Z486,Z4328,Z486,Z486⟩,⟨Z1382,Z5056,Z1382,Z1382⟩,⟨(R u113 Z2535 113),Z5734,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3291 127),Z7765,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z704,Z4680,Z704,Z704⟩,⟨(R u100 Z1797 100),Z5189,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u100 Z2692 100),(R (R Z6874 u44 44) u108 108),(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3886,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z962,Z4835,Z962,Z962⟩,⟨Z2136,Z5361,Z2136,Z2136⟩,⟨(R u113 Z2953 113),(R (R (R (R Z7210 u24 24) u44 44) u88 88) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4164,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1125 u88 88),Z4953,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2352,Z5600,Z2352,Z2352⟩,⟨(R u127 Z3153 127),(R (R Z7522 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4460,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1447,Z5077,Z1447,Z1447⟩,⟨(R u113 Z2568 113),Z5751,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3352,(R (R Z7834 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z4733,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1871,Z5219,Z1871,Z1871⟩,⟨(R u113 Z2744 113),Z6936,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3701⟩⟩,⟨⟨⟨Z175,Z4007,Z175,Z175⟩,⟨Z986,Z4884,Z986,Z986⟩,⟨Z2169,Z5401,Z2169,Z2169⟩,⟨(R u90 Z2998 90),Z7287,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u40 Z366 40),Z4224,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R (R Z1180 u88 88) u95 95),Z4991,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2386,Z5647,Z2386,Z2386⟩,⟨Z3214,(R (R (R (R Z7552 u24 24) u44 44) u88 88) u108 108),Z3214,Z3214⟩⟩,⟨⟨(R u28 Z568 28),Z4512,(R u28 Z568 28),(R u28 Z568 28)⟩,⟨(R u30 Z1515 30),Z5116,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u113 Z2621 113),Z5847,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3458⟩,⟨⟨(R u15 Z766 15),Z4752,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1959 102),Z5261,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u102 Z2789 102),(R (R Z7039 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z787 79),Z4761,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1970 102),Z5266,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2794,(R (R Z7068 u24 24) u88 88),Z2794,Z2794⟩⟩,⟨⟨(R u100 Z182 100),Z4028,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1012,Z4890,Z1012,Z1012⟩,⟨Z2181,Z5409,Z2181,Z2181⟩,⟨Z3005,Z7305,Z3005,Z3005⟩⟩,⟨⟨(R Z401 u104 104),Z4244,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1260 u26 26),Z5004,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u102 Z2391 102),Z5656,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R Z3225 u94 94),(R (R (R (R Z7557 u24 24) u44 44) u88 88) u108 108),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z612 u92 92),Z4532,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u95 95),Z5127,(R (R (R (R Z1654 u88 88) u92 92) u94 94) u95 95),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u95 95)⟩,⟨(R u113 Z2633 113),Z5852,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3817,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4783,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2028 u104 104) u111 111),Z5306,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u127 Z2847 127),Z7139,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4078,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1058,Z4914,Z1058,Z1058⟩,⟨Z2235,Z5450,Z2235,Z2235⟩,⟨(R u127 Z3050 127),Z7392,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4296,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1334 90),Z5040,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u49 Z2524 49),Z5706,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 (R (R Z3263 u95 95) u111 111) 127),(R (R Z7736 u44 44) u108 108),(R u127 (R (R Z3263 u95 95) u111 111) 127),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4638,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5168,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2680,(R (R Z6793 u24 24) u88 88),Z2680,Z2680⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z934,Z4806,Z934,Z934⟩,⟨Z2115,Z5344,Z2115,Z2115⟩,⟨(R (R Z2910 u88 88) u104 104),Z7192,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u102 Z286 102),Z4124,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1086,Z4936,Z1086,Z1086⟩,⟨Z2329,Z5493,Z2329,Z2329⟩,⟨(R (R Z3121 u92 92) u108 108),(R (R Z7480 u44 44) u108 108),(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨Z496,Z4366,Z496,Z496⟩,⟨(R Z1393 u95 95),Z5062,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2540 113),Z5740,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3296 127),Z7786,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z715,Z4708,Z715,Z715⟩,⟨Z1817,Z5196,Z1817,Z1817⟩,⟨(R u49 Z2706 49),Z6891,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3976,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z967,Z4851,Z967,Z967⟩,⟨Z2145,Z5368,Z2145,Z2145⟩,⟨Z2965,(R (R Z7222 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z334 79),Z4178,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1150 u24 24) u31 31),Z4964,(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨Z2361,Z5605,Z2361,Z2361⟩,⟨(R u127 Z3165 127),(R (R Z7528 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4470,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5084,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2573 113),Z5822,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3392,(R (R Z7845 u44 44) u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z748 79),Z4739,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1900 102),Z5240,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2764,(R (R Z6949 u24 24) u88 88),Z2764,Z2764⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3771,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z791 79),Z4767,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5289,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u102 Z2798 102),(R (R Z7085 u24 24) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u100 Z186 100),Z4038,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1020 u92 92),Z4897,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R Z2186 u108 108),Z5414,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u90 Z3009 90),(R (R Z7312 u24 24) u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4252,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1265 90),Z5008,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2454,Z5660,Z2454,Z2454⟩,⟨(R Z3229 u94 94),(R (R Z7561 u24 24) u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4540,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨Z1659,Z5135,Z1659,Z1659⟩,⟨Z2645,Z5866,Z2645,Z2645⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3831,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z887,Z4788,Z887,Z887⟩,⟨(R u40 Z2040 40),Z5310,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2855,Z7148,Z2855,Z2855⟩⟩,⟨⟨Z247,Z4098,Z247,Z247⟩,⟨Z1069,Z4919,Z1069,Z1069⟩,⟨(R (R Z2240 u108 108) u111 111),Z5456,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u127 Z3061 127),(R (R Z7398 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z466,Z4300,Z466,Z466⟩,⟨(R (R u90 Z1338 90) u92 92),Z5048,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R u113 Z2528 113),Z5727,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3267 63),(R (R Z7754 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z671,Z4652,Z671,Z671⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5175,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨Z2684,(R (R (R (R Z6801 u24 24) u44 44) u88 88) u108 108),Z2684,Z2684⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3878,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z948,Z4812,Z948,Z948⟩,⟨Z2122,Z5350,Z2122,Z2122⟩,⟨(R u49 Z2921 49),Z7200,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z290,Z4138,Z290,Z290⟩,⟨(R u30 Z1096 30),Z4941,(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨(R Z2343 u111 111),Z5506,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3127 63),(R (R Z7491 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z500,Z4440,Z500,Z500⟩,⟨(R u28 Z1402 28),Z5068,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u49 Z2545 49),Z5744,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3300 127),Z7793,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4716,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u100 Z1860 100),Z5202,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2727 113),Z6907,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3986,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z973,Z4855,Z973,Z973⟩,⟨Z2155,Z5372,Z2155,Z2155⟩,⟨(R Z2989 u26 26),(R (R Z7267 u44 44) u108 108),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z343 79),Z4188,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1155 u31 31),Z4983,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2378,Z5630,Z2378,Z2378⟩,⟨(R u30 Z3195 30),(R (R Z7535 u24 24) u88 88),(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u79 Z550 79),Z4488,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u30 Z1502 30),Z5089,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u113 Z2577 113),Z5835,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3418⟩,⟨⟨(R u15 Z759 15),Z4745,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1907 102),Z5246,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R Z2778 u38 38),(R (R Z6957 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3795,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z810,Z4772,Z810,Z810⟩,⟨(R u40 Z1978 40),Z5295,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z2814 63),(R (R Z7092 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z201 1),Z4048,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1025,Z4902,Z1025,Z1025⟩,⟨Z2205,Z5432,Z2205,Z2205⟩,⟨Z3018,(R (R Z7318 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z426 1),Z4266,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1273,Z5029,Z1273,Z1273⟩,⟨(R (R Z2503 u108 108) u111 111),Z5686,(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,⟨(R u63 Z3238 63),(R (R Z7565 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4548,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5141,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2665,Z5872,Z2665,Z2665⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3848,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z904 90),Z4794,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z2083,Z5315,Z2083,Z2083⟩,⟨(R u40 Z2871 40),(R (R Z7164 u44 44) u108 108),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R Z272 u38 38),Z4108,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1074,Z4925,Z1074,Z1074⟩,⟨Z2312,Z5460,Z2312,Z2312⟩,⟨Z3071,(R (R (R (R Z7406 u24 24) u44 44) u88 88) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R Z483 u26 26),Z4312,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u28 Z1343 28),Z5053,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u113 Z2532 113),Z5731,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3272 63),(R (R Z7760 u44 44) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u30 Z691 30),Z4668,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1765,Z5186,Z1765,Z1765⟩,⟨(R u100 Z2689 100),(R (R Z6805 u24 24) u88 88),(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3613⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,⟨Z952,Z4831,Z952,Z952⟩,⟨Z2133,Z5356,Z2133,Z2133⟩,⟨(R u113 Z2946 113),(R (R Z7206 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z294,Z4146,Z294,Z294⟩,⟨Z1121,Z4949,Z1121,Z1121⟩,⟨Z2348,Z5594,Z2348,Z2348⟩,⟨(R u63 Z3140 63),(R (R Z7498 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u90 Z505 90),Z4454,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u28 Z1412 28),Z5072,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u49 Z2549 49),Z5748,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3320,(R (R Z7810 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z731 15),Z4728,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5207,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u113 Z2738 113),Z6916,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3684⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4004,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z980,Z4876,Z980,Z980⟩,⟨Z2161,Z5396,Z2161,Z2161⟩,⟨Z2994,(R (R Z7284 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨Z353,Z4208,Z353,Z353⟩,⟨(R (R Z1176 u88 88) u95 95),Z4988,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u102 Z2383 102),Z5636,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3208,(R (R Z7542 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z557 79),Z4504,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u30 Z1509 30),Z5098,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u49 Z2597 49),Z5843,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3439⟩,⟨⟨(R u15 Z763 15),Z4749,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1956 102),Z5256,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2783,(R (R Z7027 u44 44) u108 108),Z2783,Z2783⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3811,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4779,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2016,Z5300,Z2016,Z2016⟩,⟨(R u127 Z2837 127),Z7128,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4060,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1051,Z4906,Z1051,Z1051⟩,⟨(R (R Z2212 u44 44) u47 47),Z5441,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u63 Z3025 63),Z7360,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4282,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1287,Z5034,Z1287,Z1287⟩,⟨(R u49 Z2510 49),Z5702,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3250 127),(R (R Z7623 u44 44) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4628,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5145,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2672 u36 36),(R (R Z6759 u44 44) u108 108),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z913,Z4798,Z913,Z913⟩,⟨Z2108,Z5324,Z2108,Z2108⟩,⟨(R Z2906 u104 104),Z7184,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z281,Z4116,Z281,Z281⟩,⟨Z1082,Z4932,Z1082,Z1082⟩,⟨(R Z2319 u47 47),Z5481,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3108,(R (R Z7410 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u90 Z488 90),Z4340,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R Z1388 u92 92) u95 95),Z5057,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u113 Z2536 113),Z5735,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3292 127),Z7766,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z706,Z4684,Z706,Z706⟩,⟨(R u100 Z1798 100),Z5190,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u100 Z2693 100),(R (R Z6875 u44 44) u108 108),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3926,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z963,Z4836,Z963,Z963⟩,⟨Z2141,Z5362,Z2141,Z2141⟩,⟨(R u113 Z2955 113),(R (R Z7211 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4168,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1126 u88 88) u94 94),Z4955,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2354,Z5601,Z2354,Z2354⟩,⟨(R u127 Z3154 127),(R (R Z7523 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4462,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u30 Z1452 30),Z5080,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u113 Z2569 113),Z5752,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3357,(R (R Z7836 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z742 79),Z4734,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1892 u38 38),Z5221,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2745 113),Z6940,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4008,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u28 Z990 28),Z4885,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2170,Z5402,Z2170,Z2170⟩,⟨(R u90 Z3001 90),Z7288,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R Z374 u24 24),Z4228,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1181 u95 95),Z4995,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2387,Z5648,Z2387,Z2387⟩,⟨Z3215,(R (R Z7553 u24 24) u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u28 Z579 28),Z4522,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u30 Z1516 30),Z5120,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u113 Z2622 113),Z5848,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3460⟩,⟨⟨(R u15 Z767 15),Z4753,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1960 102),Z5262,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2790,Z7043,Z2790,Z2790⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3764,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z788 79),Z4764,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5267,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u102 Z2795 102),(R (R Z7077 u44 44) u108 108),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u100 Z183 100),Z4032,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R (R Z1017 u88 88) u92 92),Z4892,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2182,Z5411,Z2182,Z2182⟩,⟨(R u90 Z3006 90),(R (R Z7307 u24 24) u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4246,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1261,Z5005,Z1261,Z1261⟩,⟨(R u102 Z2392 102),Z5657,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R Z3226 u94 94),(R (R (R (R Z7558 u24 24) u44 44) u88 88) u108 108),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z613 u108 108),Z4534,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u95 95),Z5130,(R (R (R Z1655 u92 92) u94 94) u95 95),(R (R (R Z1655 u92 92) u94 94) u95 95)⟩,⟨(R u113 Z2634 113),Z5860,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z864,Z4784,Z864,Z864⟩,⟨(R Z2029 u111 111),Z5307,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z2849 127),Z7144,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4080,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1059,Z4916,Z1059,Z1059⟩,⟨(R (R Z2236 u108 108) u111 111),Z5451,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u127 Z3051 127),Z7393,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4297,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R u90 Z1335 90) u92 92) u94 94),Z5041,(R (R (R u90 Z1335 90) u92 92) u94 94),(R (R (R u90 Z1335 90) u92 92) u94 94)⟩,⟨(R u113 Z2525 113),Z5707,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3264,Z7740,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z659 79),Z4640,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1736 u36 36),Z5169,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2681 100),(R (R Z6796 u24 24) u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z935,Z4809,Z935,Z935⟩,⟨Z2116,Z5345,Z2116,Z2116⟩,⟨(R (R Z2911 u88 88) u104 104),Z7196,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z287,Z4126,Z287,Z287⟩,⟨(R u30 Z1093 30),Z4937,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2331,Z5503,Z2331,Z2331⟩,⟨(R (R Z3122 u92 92) u108 108),(R (R Z7481 u44 44) u108 108),(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R u90 Z497 90),Z4368,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u28 Z1399 28),Z5065,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u49 Z2542 49),Z5741,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3297 127),(R (R Z7788 u44 44) u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4710,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u100 Z1847 100),Z5197,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2707 49),(R (R Z6896 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3978,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z969,Z4852,Z969,Z969⟩,⟨Z2146,Z5369,Z2146,Z2146⟩,⟨Z2977,(R (R Z7252 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z335 79),Z4180,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1151 u24 24) u31 31),Z4965,(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨Z2364,Z5606,Z2364,Z2364⟩,⟨(R u127 Z3166 127),(R (R Z7529 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4472,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5085,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2574 113),Z5828,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3395,(R (R Z7846 u44 44) u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z751 79),Z4740,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1901 102),Z5243,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2768,(R (R (R (R Z6954 u24 24) u44 44) u88 88) u108 108),Z2768,Z2768⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z792 79),Z4768,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1975 102),Z5290,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2799 102),(R (R Z7087 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u100 Z187 100),Z4040,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R (R Z1021 u88 88) u92 92),Z4899,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2187,Z5415,Z2187,Z2187⟩,⟨(R u90 Z3010 90),(R (R (R (R Z7315 u24 24) u44 44) u88 88) u108 108),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z406,Z4254,Z406,Z406⟩,⟨(R u90 Z1267 90),Z5009,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R Z2477 u44 44) u47 47),Z5661,(R (R Z2477 u44 44) u47 47),(R (R Z2477 u44 44) u47 47)⟩,⟨(R u63 Z3232 63),(R (R Z7562 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4542,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5136,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2647,Z5869,Z2647,Z2647⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3842,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z888 u26 26),Z4791,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u40 Z2050 40),Z5311,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2859,(R (R Z7158 u44 44) u108 108),Z2859,Z2859⟩⟩,⟨⟨Z258,Z4100,Z258,Z258⟩,⟨Z1070,Z4920,Z1070,Z1070⟩,⟨(R Z2241 u111 111),Z5457,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3062 127),(R (R Z7401 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z472,Z4306,Z472,Z472⟩,⟨(R (R u90 Z1339 90) u94 94),Z5050,(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨(R u113 Z2529 113),Z5728,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3269 63),Z7755,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u30 Z688 30),Z4656,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5176,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u100 Z2685 100),(R (R Z6802 u24 24) u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z949,Z4826,Z949,Z949⟩,⟨Z2125,Z5351,Z2125,Z2125⟩,⟨(R u49 Z2932 49),Z7201,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z291 102),Z4140,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1108,Z4944,Z1108,Z1108⟩,⟨(R Z2344 u111 111),Z5507,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3128 63),(R (R Z7493 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u90 Z501 90),Z4444,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u28 Z1403 28),Z5069,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u49 Z2546 49),Z5745,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3316,(R (R Z7803 u44 44) u108 108),Z3316,Z3316⟩⟩,⟨⟨(R Z722 u94 94),Z4720,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z5204,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u113 Z2731 113),Z6911,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3663⟩⟩,⟨⟨⟨Z139,Z3998,Z139,Z139⟩,⟨Z974,Z4856,Z974,Z974⟩,⟨Z2156,Z5392,Z2156,Z2156⟩,⟨(R Z2990 u26 26),(R (R Z7278 u44 44) u108 108),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z344 79),Z4190,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1167,Z4984,Z1167,Z1167⟩,⟨(R u102 Z2379 102),Z5631,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u30 Z3196 30),(R (R Z7537 u24 24) u88 88),(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u79 Z551 79),Z4492,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u30 Z1503 30),Z5090,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2593,Z5836,Z2593,Z2593⟩,Z3420⟩,⟨⟨(R u15 Z760 15),Z4746,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1913,Z5247,Z1913,Z1913⟩,⟨(R Z2779 u38 38),(R (R Z6958 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4773,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z1980 40),Z5296,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u63 Z2815 63),(R (R Z7093 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z213 1),Z4052,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1038,Z4903,Z1038,Z1038⟩,⟨Z2209,Z5436,Z2209,Z2209⟩,⟨(R u63 Z3019 63),(R (R Z7319 u24 24) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4268,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1274,Z5030,Z1274,Z1274⟩,⟨(R (R Z2504 u104 104) u111 111),Z5689,(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,⟨(R u63 (R (R Z3247 u31 31) u47 47) 63),(R (R Z7566 u24 24) u88 88),(R u63 (R (R Z3247 u31 31) u47 47) 63),(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4550,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5142,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2668 u36 36),(R (R Z6717 u24 24) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z905 90),Z4795,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2084,Z5316,Z2084,Z2084⟩,⟨(R Z2881 u24 24),(R (R Z7165 u44 44) u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z275,Z4110,Z275,Z275⟩,⟨Z1075,Z4926,Z1075,Z1075⟩,⟨(R Z2316 u47 47),Z5461,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u28 Z3086 28),(R (R Z7407 u24 24) u88 88),(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨(R Z484 u26 26),Z4322,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1361,Z5054,Z1361,Z1361⟩,⟨(R u113 Z2533 113),Z5732,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3273 63),(R (R Z7761 u44 44) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z693,Z4672,Z693,Z693⟩,⟨(R Z1788 u36 36),Z5187,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2690 100),Z6844,(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3884,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z960,Z4832,Z960,Z960⟩,⟨Z2134,Z5359,Z2134,Z2134⟩,⟨(R u113 Z2947 113),(R (R Z7207 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z300,Z4148,Z300,Z300⟩,⟨(R (R Z1123 u88 88) u94 94),Z4950,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2349,Z5595,Z2349,Z2349⟩,⟨(R u127 Z3151 127),(R (R Z7499 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z507,Z4456,Z507,Z507⟩,⟨(R u28 Z1413 28),Z5075,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u49 Z2550 49),Z5749,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3324,(R (R Z7811 u44 44) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z732 15),Z4730,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z5215,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u113 Z2739 113),(R (R Z6918 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3690⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4005,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u28 Z984 28),Z4881,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z2162 u44 44),Z5399,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u90 Z2995 90),(R (R Z7285 u44 44) u108 108),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u40 Z357 40),Z4210,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R (R Z1177 u88 88) u95 95),Z4989,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2384,Z5637,Z2384,Z2384⟩,⟨Z3209,(R (R Z7543 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨Z562,Z4508,Z562,Z562⟩,⟨(R u30 Z1510 30),Z5099,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u49 Z2598 49),Z5844,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3451⟩,⟨⟨(R u15 Z764 15),Z4750,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1957 102),Z5257,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2787 102),(R (R Z7029 u44 44) u108 108),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3813,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4780,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z2024 u104 104) u111 111),Z5302,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u127 Z2840 127),(R (R Z7132 u44 44) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4070,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1052,Z4908,Z1052,Z1052⟩,⟨(R (R Z2214 u44 44) u47 47),Z5442,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u63 Z3037 63),(R (R Z7365 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4284,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1322 90),Z5035,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u49 Z2511 49),Z5703,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3253 127),(R (R Z7624 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4632,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1712,Z5146,Z1712,Z1712⟩,⟨(R Z2673 u36 36),(R (R Z6765 u24 24) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z917,Z4800,Z917,Z917⟩,⟨Z2110,Z5325,Z2110,Z2110⟩,⟨(R Z2907 u88 88),Z7186,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u102 Z282 102),Z4118,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1083,Z4933,Z1083,Z1083⟩,⟨Z2326,Z5490,Z2326,Z2326⟩,⟨(R Z3118 u108 108),(R (R Z7448 u44 44) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z489,Z4344,Z489,Z489⟩,⟨(R (R Z1389 u92 92) u95 95),Z5058,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u113 Z2537 113),Z5736,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3293 127),Z7770,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z708,Z4692,Z708,Z708⟩,⟨(R u100 Z1799 100),Z5191,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2695,Z6880,Z2695,Z2695⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3950,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z964,Z4838,Z964,Z964⟩,⟨Z2142,Z5365,Z2142,Z2142⟩,⟨(R u113 Z2956 113),(R (R Z7212 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4172,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1127 u94 94),Z4959,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2355,Z5602,Z2355,Z2355⟩,⟨(R u127 Z3162 127),(R (R Z7525 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4464,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1490,Z5081,Z1490,Z1490⟩,⟨(R u113 Z2570 113),Z5819,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3359,Z7839,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z743 79),Z4735,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1894 u38 38),Z5235,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2750,Z6942,Z2750,Z2750⟩,Z3706⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4018,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z999,Z4886,Z999,Z999⟩,⟨Z2171,Z5404,Z2171,Z2171⟩,⟨Z3002,Z7290,Z3002,Z3002⟩⟩,⟨⟨Z380,Z4232,Z380,Z380⟩,⟨(R Z1256 u26 26),Z4999,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u102 Z2388 102),Z5650,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3217,(R (R Z7554 u24 24) u88 88),Z3217,Z3217⟩⟩,⟨⟨(R Z587 u44 44),Z4524,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u30 Z1520 30),Z5123,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u113 Z2623 113),Z5849,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3462⟩,⟨⟨(R u15 Z768 15),Z4756,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1967 102),Z5263,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2791 102),(R (R Z7048 u44 44) u108 108),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3759⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39034 ok39034)
