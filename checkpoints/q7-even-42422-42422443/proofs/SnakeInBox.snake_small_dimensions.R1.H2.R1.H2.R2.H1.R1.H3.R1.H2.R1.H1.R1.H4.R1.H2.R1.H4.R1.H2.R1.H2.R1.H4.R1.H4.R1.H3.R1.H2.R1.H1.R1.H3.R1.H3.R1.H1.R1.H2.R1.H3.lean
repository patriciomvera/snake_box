import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s35769 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658034785) (lf 8560235080896750436360) (lf 57349)) (node (lf 85837127663781805736280076) (lf 113260637044780) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11658900736126696767532) (lf 1135023662652096552) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 12987084341976450596896) (lf 860288694903832612) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 9739988966106397196292) (lf 3457327) (lf 8560027921910960783380) (lf 9739988966106397196292)) (node (lf 417827) (lf 1117005970372755534) (lf 417827) (lf 417827)) (node (lf 6107553867) (lf 131953610063926) (lf 6107553867) (lf 6107553867)) (node (lf 13282196226605860028456) (lf 14093639762) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 44531361882121) (lf 3408225) (lf 8117477209723059650596) (lf 44531361882121)) (node (lf 11142328850567594852366) (lf 83569326489624) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438020456222141603906) (lf 105012756471820) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8255332435) (lf 990899682979577924) (lf 8255332435) (lf 8255332435))) (node (node (lf 3691192343) (lf 1135014318145765392) (lf 111063291478076) (lf 3691192343)) (node (lf 135801968320663) (lf 116558702215196) (lf 135801968320663) (lf 135801968320663)) (node (lf 136353804877976) (lf 1004400582834143244) (lf 136353804877976) (lf 136353804877976)) (node (lf 8389615675) (lf 6125057697579801018376) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1597579) (lf 3285391) (lf 90169349013516) (lf 1597579)) (node (lf 8117288054694580748428) (lf 927848737299611694) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 516151) (lf 864793387331960876) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 1004423674189283364) (lf 1925315) (lf 1925315))) (node (node (lf 5033287691) (lf 3391803) (lf 8560090972305744085012) (lf 5033287691)) (node (lf 56627600613383) (lf 136352529055840) (lf 56627600613383) (lf 56627600613383)) (node (lf 6241738821) (lf 9298239979323086733370) (lf 6241738821) (lf 6241738821)) (node (lf 1925291) (lf 891817741525762098) (lf 1925291) (lf 1925291))) (node (node (lf 936828446616682632) (lf 3457393) (lf 97867675353126) (lf 936828446616682632)) (node (lf 11289920815357025861650) (lf 7822239225953552613400) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8929206034056095482002) (lf 860277697908342792) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724918087124272316500) (lf 1044943972181205062) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 18143619751945) (lf 1116982327987077144) (lf 134153975529546) (lf 18143619751945)) (node (lf 66524279021593) (lf 95660598984744) (lf 66524279021593) (lf 66524279021593)) (node (lf 120410684874907) (lf 1004417075508805644) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025499227619420) (lf 7231871349203642138632) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 10000343173) (lf 3195157) (lf 107761535320076) (lf 10000343173)) (node (lf 1826977) (lf 13087752250) (lf 1826977) (lf 1826977)) (node (lf 1153027620231119008) (lf 113256140750892) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638241445) (lf 1099000915765919782) (lf 15638241445) (lf 15638241445))) (node (node (lf 1946263563) (lf 3293509) (lf 6272640672762163413028) (lf 1946263563)) (node (lf 57727112241189) (lf 9664036880) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912858267791) (lf 116562057658446) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211023) (lf 891813887665029176) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161207443) (lf 3375485) (lf 8560226090190170095654) (lf 14161207443)) (node (lf 16443138213) (lf 136349643374616) (lf 16443138213) (lf 16443138213)) (node (lf 121510330785989) (lf 882780300131205128) (lf 121510330785989) (lf 121510330785989)) (node (lf 7986667575) (lf 990907379560972370) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805780617) (lf 89620667432988) (lf 9002893914660080746552) (lf 10805780617)) (node (lf 33539064422427) (lf 12214255656) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510321749) (lf 860280997248581652) (lf 6510321749) (lf 6510321749)) (node (lf 16980353213) (lf 101164197019656) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 9597689991) (lf 3522847) (lf 7453367388276404027404) (lf 9597689991)) (node (lf 2214797329) (lf 13826023502) (lf 2214797329) (lf 2214797329)) (node (lf 1026937276495052932) (lf 954858784957300782) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257863) (lf 12617244732) (lf 15638257863) (lf 15638257863))) (node (node (lf 3154255887) (lf 3195219) (lf 120957285662756) (lf 3154255887)) (node (lf 129205167055019) (lf 7822347307946563190800) (lf 129205167055019) (lf 129205167055019)) (node (lf 62127843434513) (lf 16912449632) (lf 62127843434513) (lf 62127843434513)) (node (lf 1657395039200723048) (lf 1004411581171810364) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10537312403) (lf 107212047712272) (lf 107764085456946) (lf 10537312403)) (node (lf 1098981675118133396) (lf 1116978477548273692) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1761367) (lf 1098983321566609416) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259417144) (lf 8117197971152999383048) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12550627467) (lf 116559171977256) (lf 8560235113882099269700) (lf 12550627467)) (node (lf 7010609527555859234970) (lf 1080969471201902632) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1135028616763703452) (lf 909808494965243924) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2056439) (lf 8117414143935113560072) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8657838145) (lf 9003056017858387312648) (lf 77978150488493595035746308)) (node (lf 121506572230797) (lf 119857706909740) (lf 121506572230797) (lf 121506572230797)) (node (lf 139101174472891) (lf 136347495694376) (lf 139101174472891) (lf 139101174472891)) (node (lf 942187) (lf 882810541331480612) (lf 942187) (lf 942187))) (node (node (lf 9740061028098951421956) (lf 3195187) (lf 9002758786880050085908) (lf 9740061028098951421956)) (node (lf 1466531) (lf 116561319559252) (lf 1466531) (lf 1466531)) (node (lf 58829979607051) (lf 9298239977124063477814) (lf 58829979607051) (lf 58829979607051)) (node (lf 1117024664621465828) (lf 14967079004) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10035389081661512728588) (lf 3514795) (lf 8117504231320823922724) (lf 10035389081661512728588)) (node (lf 131403384971407) (lf 819738698689380376) (lf 131403384971407) (lf 131403384971407)) (node (lf 102158438020456222074355730) (lf 1564767) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662547) (lf 1044942872669577284) (lf 16443662547) (lf 16443662547))) (node (node (lf 10268893331) (lf 107212584583192) (lf 134153036005436) (lf 10268893331)) (node (lf 9076653869361651826838) (lf 136349911810076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 846753702135431180) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 6936714436824497684488) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1089541) (lf 3178761) (lf 7748371178268217606156) (lf 1089541)) (node (lf 8117414157133615890572) (lf 1080971124630487086) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564855) (lf 1080966172666970156) (lf 1564855) (lf 1564855)) (node (lf 1597603) (lf 12819152934) (lf 1597603) (lf 1597603))) (node (node (lf 9597722763) (lf 3326269) (lf 8560136008302017871892) (lf 9597722763)) (node (lf 88859811084653856798556166) (lf 702640709391581200) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436383245) (lf 119859653066816) (lf 5436383245) (lf 5436383245)) (node (lf 16846250155) (lf 936846585403932722) (lf 16846250155) (lf 16846250155))) (node (node (lf 1204243) (lf 3178869) (lf 108862791794726) (lf 1204243)) (node (lf 12550824083) (lf 9297978751853001097240) (lf 12550824083) (lf 12550824083)) (node (lf 51132995624981) (lf 1004393985495842824) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712114419) (lf 1004417079669555274) (lf 16712114419) (lf 16712114419))) (node (node (lf 10330428900450345598984) (lf 89620667007004) (lf 134154378182736) (lf 10330428900450345598984)) (node (lf 12416639129) (lf 360488) (lf 12416639129) (lf 12416639129)) (node (lf 8191345281055680184474) (lf 990868890009985036) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245789) (lf 8560036922513145774088) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 11074117765) (lf 3375385) (lf 115458116829196) (lf 11074117765)) (node (lf 1826971) (lf 102265520914490) (lf 1826971) (lf 1826971)) (node (lf 614467) (lf 131948912312364) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 882798991828877354) (lf 16443547845) (lf 16443547845))) (node (node (lf 3020136461) (lf 3342663) (lf 7674593222366639472676) (lf 3020136461)) (node (lf 31338833158153) (lf 1080943082922672144) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405532684431) (lf 138552290541646) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194347) (lf 936849883938816056) (lf 16175194347) (lf 16175194347))) (node (node (lf 7748434236364146507923) (lf 3506557) (lf 9003056034351061729318) (lf 7748434236364146507923)) (node (lf 16443220153) (lf 85764860084252) (lf 16443220153) (lf 16443220153)) (node (lf 134704470319253) (lf 1004411577682149384) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130743) (lf 1098993770618060882) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 1116982328255512604) (lf 8560226100085774745656) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 1080963973643681832) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321693) (lf 14966489108) (lf 6510321693) (lf 6510321693)) (node (lf 1056863) (lf 111059801817096) (lf 1056863) (lf 1056863)))) (node (node (node (lf 11208351879) (lf 3309861) (lf 9002893890470824935436) (lf 11208351879)) (node (lf 6509830161) (lf 14631329882) (lf 6509830161) (lf 6509830161)) (node (lf 12027664488512300269574) (lf 9298276001523035996206) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781959) (lf 14966882372) (lf 16577781959) (lf 16577781959))) (node (node (lf 5301985295) (lf 3359063) (lf 8117396144929766834212) (lf 5301985295)) (node (lf 1053944578863022218) (lf 702645107706527768) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62128917192721) (lf 1080977167783559246) (lf 62128917192721) (lf 62128917192721)) (node (lf 1657395039200673872) (lf 990895278490615868) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 10537345173) (lf 878301992559493136) (lf 127555295051826) (lf 10537345173)) (node (lf 30239992635415) (lf 7084369465202851627036) (lf 30239992635415) (lf 30239992635415)) (node (lf 16577650899) (lf 666609717040283660) (lf 16577650899) (lf 16577650899)) (node (lf 16712130745) (lf 6272559592575707807752) (lf 16712130745) (lf 16712130745))) (node (node (lf 1286173) (lf 10939531304) (lf 9003056050843736145988) (lf 1286173)) (node (lf 9224227823600260169882) (lf 14227767336) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 945837291984273428) (lf 1826911) (lf 1826911)) (node (lf 2023663) (lf 8117450172732132589576) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1335429) (lf 17249018097) (lf 6567707499954620760076) (lf 1335429)) (node (lf 103914654638221) (lf 131952334995500) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953559197) (lf 1135002771930857516) (lf 12953559197) (lf 12953559197)) (node (lf 1990885) (lf 1004411579561197604) (lf 1990885) (lf 1990885))) (node (node (lf 684626317392527492) (lf 3359031) (lf 103364025614356) (lf 684626317392527492)) (node (lf 88255274378863047984037892) (lf 117660831187030) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1053962173398212802) (lf 9150449853951027707962) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136355549880548) (lf 16376127604) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 114908697059469) (lf 3309923) (lf 8560235096289913225252) (lf 114908697059469)) (node (lf 1071961176664260750) (lf 83569326522392) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 120410819158163) (lf 115461539487826) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315731) (lf 1004413780866187334) (lf 16846315731) (lf 16846315731))) (node (node (lf 12282159251) (lf 878301993096364056) (lf 120959433146436) (lf 12282159251)) (node (lf 35737953558553) (lf 9298113862040845713436) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608357357961242) (lf 1004410478438940684) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 7748371176069194350600) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 4630585349) (lf 3326217) (lf 6272640659568023879692) (lf 4630585349)) (node (lf 221199) (lf 927848737836482614) (lf 221199) (lf 221199)) (node (lf 11806492703664705601592) (lf 1116998268757737516) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047258181) (lf 882796792805621798) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476787339) (lf 3440961) (lf 9002893894868871446548) (lf 11476787339)) (node (lf 127005875298439) (lf 79167790317584) (lf 127005875298439) (lf 127005875298439)) (node (lf 1495245659191197708) (lf 138551351017536) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 138554573144292) (lf 990896933328093234) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 5570207763) (lf 3252619) (lf 134151559610406) (lf 5570207763)) (node (lf 12685090995) (lf 864774697781821464) (lf 12685090995) (lf 12685090995)) (node (lf 64327672045637) (lf 14966390792) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712114405) (lf 1004423676739420234) (lf 16712114405) (lf 16712114405))) (node (node (lf 101715094462601) (lf 878301993364799516) (lf 134155183489116) (lf 101715094462601)) (node (lf 12953526425) (lf 138546786959400) (lf 12953526425) (lf 12953526425)) (node (lf 1810525) (lf 1044940126306500620) (lf 1810525) (lf 1810525)) (node (lf 17249050869) (lf 6789167505832317108232) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 13221798021) (lf 3391773) (lf 7231952416195958210572) (lf 13221798021)) (node (lf 1564815) (lf 13087801408) (lf 1564815) (lf 1564815)) (node (lf 1663171) (lf 1135043453861691436) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 945860936517435434) (lf 7449944167) (lf 7449944167))) (node (node (lf 702640716170477700) (lf 3391821) (lf 8560054952304818077732) (lf 702640716170477700)) (node (lf 1400875) (lf 864770299735310352) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125265038) (lf 131955623329876) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943823) (lf 990893079467360312) (lf 16040943823) (lf 16040943823))) (node (node (lf 10182728842672787832836) (lf 3441023) (lf 108863060230186) (lf 10182728842672787832836)) (node (lf 12684927125) (lf 10469310492) (lf 12684927125) (lf 12684927125)) (node (lf 16443416773) (lf 936823495659749384) (lf 16443416773) (lf 16443416773)) (node (lf 16577781943) (lf 1099000919389798492) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107127819) (lf 100066497314856) (lf 9003002001051137835064) (lf 6107127819)) (node (lf 138001394393267) (lf 12482723880) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718556701) (lf 1004403881905946644) (lf 68725718556701) (lf 68725718556701)) (node (lf 974943) (lf 134149546344456) (lf 974943) (lf 974943)))) (node (node (node (lf 13356032135) (lf 3162411) (lf 9002956940865608237068) (lf 13356032135)) (node (lf 12953329821) (lf 16644595832) (lf 12953329821) (lf 12953329821)) (node (lf 127008023109831) (lf 105565330604086) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 13557555274) (lf 1908841) (lf 1908841))) (node (node (lf 13892722831) (lf 3490135) (lf 8117414159328276348964) (lf 13892722831)) (node (lf 33538124898317) (lf 9150287705672744402968) (lf 33538124898317) (lf 33538124898317)) (node (lf 14027440272) (lf 1080980466318442580) (lf 14027440272) (lf 14027440272)) (node (lf 17248952553) (lf 909834889686761540) (lf 17248952553) (lf 17248952553))) (node (node (lf 14295441557) (lf 13087408144) (lf 111063023042616) (lf 14295441557)) (node (lf 101717107957927) (lf 837755299040804892) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577650839) (lf 1004392886252634124) (lf 16577650839) (lf 16577650839)) (node (lf 136905641238713) (lf 7231790284410349322248) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 33537319477269) (lf 136352529055784) (lf 8117513262709334491216) (lf 33537319477269)) (node (lf 68723839311931) (lf 16107044904) (lf 68723839311931) (lf 68723839311931)) (node (lf 778319) (lf 1004423673115541524) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 8117459179931387346952) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1335431) (lf 3162371) (lf 8117234002149041668108) (lf 1335431)) (node (lf 121506572181645) (lf 878301994572759086) (lf 121506572181645) (lf 121506572181645)) (node (lf 1135012671898730652) (lf 954863182198259756) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990887) (lf 1004417077119418404) (lf 1990887) (lf 1990887))) (node (node (lf 83572548509828) (lf 3522871) (lf 115458653700116) (lf 83572548509828)) (node (lf 1368103) (lf 1135026965952036954) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 12483035194) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7181262891) (lf 1004406082942500914) (lf 7181262891) (lf 7181262891))) (node (node (lf 114909770817677) (lf 3309929) (lf 9003056033251550101540) (lf 114909770817677)) (node (lf 63225878470707) (lf 9297942723055982067736) (lf 63225878470707) (lf 63225878470707)) (node (lf 8929206034056162730178) (lf 1004379691844468744) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 66528306159701) (lf 1004418178912763974) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14429905047) (lf 927848735823216664) (lf 120959567364166) (lf 14429905047)) (node (lf 66524279136281) (lf 1134992876326617116) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733439131) (lf 909832137485139980) (lf 121510733439131) (lf 121510733439131)) (node (lf 2072701) (lf 6272640657369000624136) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483200005) (lf 3457297) (lf 93467883945996) (lf 2483200005)) (node (lf 1319067) (lf 1116999922186387510) (lf 1319067) (lf 1319067)) (node (lf 869299194305118368) (lf 786476) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 6778560549) (lf 936839988334166054) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624500363) (lf 3547567) (lf 8560235087493820203028) (lf 13624500363)) (node (lf 1035927981061849222) (lf 79171279978512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912858300615) (lf 1116998268757999680) (lf 114912858300615) (lf 114912858300615)) (node (lf 16913350884) (lf 882810542673657912) (lf 16913350884) (lf 16913350884))) (node (node (lf 10403094675) (lf 3506553) (lf 7748515307749944885286) (lf 10403094675)) (node (lf 12685041829) (lf 113259898847256) (lf 12685041829) (lf 12685041829)) (node (lf 14832804051) (lf 1004403881100640264) (lf 14832804051) (lf 14832804051)) (node (lf 9298276040563618513108) (lf 1004418179583852624) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 101715094446217) (lf 927848736091652124) (lf 9002857885863061717048) (lf 101715094446217)) (node (lf 1116998273120780440) (lf 95663954444328) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6241869909) (lf 738671709124853780) (lf 6241869909) (lf 6241869909)) (node (lf 141304224522429) (lf 8117333079141820743688) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1543577607) (lf 3408159) (lf 8560117989505461846028) (lf 1543577607)) (node (lf 2214830105) (lf 105564055797824) (lf 2214830105) (lf 2214830105)) (node (lf 125358554259650) (lf 113261375242286) (lf 125358554259650) (lf 125358554259650)) (node (lf 7449927719) (lf 12819300408) (lf 7449927719) (lf 7449927719))) (node (node (lf 85771370446980) (lf 3457359) (lf 107763145932836) (lf 85771370446980)) (node (lf 90068884532267570048622626) (lf 9664462864) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 7583965263) (lf 14630518874) (lf 7583965263) (lf 7583965263)) (node (lf 16040714415) (lf 882810542942093372) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182981046451145187332) (lf 878285499884830736) (lf 127554758180906) (lf 10182981046451145187332)) (node (lf 846777896962130068) (lf 1134992876326158364) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 121510330671253) (lf 990896930509520904) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528440393833) (lf 76974940848136) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12550643867) (lf 107215269134376) (lf 7674755369545411149892) (lf 12550643867)) (node (lf 102816351084699) (lf 1135009369000722472) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053766813) (lf 891817739512496148) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105591) (lf 7674674271766769500168) (lf 2105591) (lf 2105591)))) (node (node (node (lf 22541666164743) (lf 3457325) (lf 7453223277486374420500) (lf 22541666164743)) (node (lf 864779649611399312) (lf 981897981551394894) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1035941177349128326) (lf 9150449851752004452406) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 108807751488355205487820840) (lf 13960208464) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13892706439) (lf 3473755) (lf 8560172045895129923620) (lf 13892706439)) (node (lf 25841409253391) (lf 864774695634141208) (lf 25841409253391) (lf 25841409253391)) (node (lf 16107839632) (lf 1117024657037197408) (lf 16107839632) (lf 16107839632)) (node (lf 1153054011731804368) (lf 1004417079266902084) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14295408773) (lf 89619862126608) (lf 127555697705016) (lf 14295408773)) (node (lf 135802102669479) (lf 864776896805077020) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711868569) (lf 12818939916) (lf 16711868569) (lf 16711868569)) (node (lf 16712016057) (lf 7748299118475156291592) (lf 16712016057) (lf 16712016057))) (node (node (lf 51131384569869) (lf 107214866432044) (lf 9003002015344788996178) (lf 51131384569869)) (node (lf 35738221912093) (lf 113256140750888) (lf 35738221912093) (lf 35738221912093)) (node (lf 12987084341976450695248) (lf 12819136548) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8658067569) (lf 9002920909869565952008) (lf 8658067569) (lf 8658067569)))))) (node (node (node (node (node (lf 155653) (lf 8658034753) (lf 9002956938666584981512) (lf 155653)) (node (lf 86322065875085) (lf 113262784528428) (lf 86322065875085) (lf 86322065875085)) (node (lf 11658900734477227884572) (lf 117654187327528) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 843877) (lf 828752497765449764) (lf 843877) (lf 843877))) (node (node (lf 9740061023700435124228) (lf 3506479) (lf 91269397528596) (lf 9740061023700435124228)) (node (lf 1351843) (lf 1135020368882270286) (lf 1351843) (lf 1351843)) (node (lf 7181295691) (lf 136351656640566) (lf 7181295691) (lf 7181295691)) (node (lf 136905372803303) (lf 14966997074) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10035172900632860393480) (lf 3440993) (lf 8560199067492894195748) (lf 10035172900632860393480)) (node (lf 11142328850567594819598) (lf 1080947480969150488) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102157552558725185994768402) (lf 105013293342740) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7718199347) (lf 990899676537126980) (lf 7718199347) (lf 7718199347))) (node (node (lf 5838675991) (lf 734172511369134104) (lf 114361826410556) (lf 5838675991)) (node (lf 7010591510958326464662) (lf 119857237147676) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136353804877976) (lf 860288693293219852) (lf 136353804877976) (lf 136353804877976)) (node (lf 8255135803) (lf 6272631650169745866760) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1335443) (lf 3293443) (lf 6789140486433576091660) (lf 1335443)) (node (lf 8117414157133615939732) (lf 954870335063883822) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516143) (lf 12482723884) (lf 516143) (lf 516143)) (node (lf 1925283) (lf 1044940127917113380) (lf 1925283) (lf 1925283))) (node (node (lf 2885902347) (lf 3506491) (lf 7231952420594004721684) (lf 2885902347)) (node (lf 30239724199943) (lf 138549404860512) (lf 30239724199943) (lf 30239724199943)) (node (lf 5033730061) (lf 9298276008120105762874) (lf 5033730061) (lf 5033730061)) (node (lf 16040943819) (lf 1004411580500721714) (lf 16040943819) (lf 16040943819))) (node (node (lf 936836693155233932) (lf 3482023) (lf 101166210285606) (lf 936836693155233932)) (node (lf 12550856883) (lf 819738701508034584) (lf 12550856883) (lf 12550856883)) (node (lf 1744981) (lf 738665112055087112) (lf 1744981) (lf 1744981)) (node (lf 13724936101522781798484) (lf 1098987173548294214) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 31337759285257) (lf 1116999920173121560) (lf 115462680232016) (lf 31337759285257)) (node (lf 11511056563710617518104) (lf 100059182366760) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 138003407855771) (lf 945860934504169484) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658288700) (lf 7453232278088559411208) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11074084997) (lf 3277077) (lf 108861046964236) (lf 11074084997)) (node (lf 1269911) (lf 927843788759089210) (lf 1269911) (lf 1269911)) (node (lf 1597507) (lf 116554675683372) (lf 1597507) (lf 1597507)) (node (lf 2007269) (lf 12819185706) (lf 2007269) (lf 2007269))) (node (node (lf 24740957921293) (lf 3342661) (lf 91270471270436) (lf 24740957921293)) (node (lf 31338833174537) (lf 927820693310373904) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405532717255) (lf 13825212494) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584210991) (lf 1004411580903374904) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013756563) (lf 3391869) (lf 8560235097389424853030) (lf 12013756563)) (node (lf 16443138197) (lf 9150539907251877609496) (lf 16443138197) (lf 16443138197)) (node (lf 134705007206611) (lf 1004410478170505224) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130803) (lf 990907373118521426) (lf 16712130803) (lf 16712130803))) (node (node (lf 12416458905) (lf 107212853477404) (lf 8117459206319666413624) (lf 12416458905)) (node (lf 67624059232299) (lf 954863182198259752) (lf 67624059232299) (lf 67624059232299)) (node (lf 68725987057749) (lf 765693306889125908) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513900345000124) (lf 103363220307976) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10134560903) (lf 3178789) (lf 7674728317161321299980) (lf 10134560903)) (node (lf 4362346521) (lf 14228414548) (lf 4362346521) (lf 4362346521)) (node (lf 1630279) (lf 8855392014166615818286) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 14966816828) (lf 15638257831) (lf 15638257831))) (node (node (lf 5301739535) (lf 3277139) (lf 127554355527716) (lf 5301739535)) (node (lf 837765199679471754) (lf 954842292282884112) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7584096337) (lf 136355548954736) (lf 7584096337) (lf 7584096337)) (node (lf 1657386792662138960) (lf 1004413780195098684) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 117108525670547) (lf 89619861700624) (lf 111062620389426) (lf 117108525670547)) (node (lf 1098981675520786580) (lf 95667980976156) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 12618104422856248672278) (lf 1098953083654496264) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905775554793) (lf 8559919828922833928200) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14698111115) (lf 116561319460904) (lf 9002956971651933814852) (lf 14698111115)) (node (lf 9224227824150620029098) (lf 1116998268757737512) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138553297944732) (lf 1004413777510744084) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056431) (lf 8560136001704948105224) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1106053) (lf 17249050873) (lf 6051198665889813790732) (lf 1106053)) (node (lf 121508719730843) (lf 119859854393388) (lf 121508719730843) (lf 121508719730843)) (node (lf 12685107357) (lf 138546787385384) (lf 12685107357) (lf 12685107357)) (node (lf 106994141370981130044981282) (lf 882795693293994020) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 84122371432583) (lf 3227955) (lf 93468420816916) (lf 84122371432583)) (node (lf 1351717) (lf 1080980471888609364) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 105565599039546) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131957033582820) (lf 15570821224) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 10035389081661512728584) (lf 3539297) (lf 8560226089090658467876) (lf 10035389081661512728584)) (node (lf 131403384938639) (lf 837753097467297816) (lf 131403384938639) (lf 131403384938639)) (node (lf 120410953392339) (lf 107764958093380) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662515) (lf 1098986074036666436) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268893319) (lf 89620398571544) (lf 111063828348996) (lf 10268893319)) (node (lf 9076653868811560468630) (lf 138548935098396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398278219) (lf 1004406080392364044) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 7231862342004387381256) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 872488965) (lf 3211529) (lf 8117306059743079727116) (lf 872488965)) (node (lf 270359) (lf 878304194132918326) (lf 270359) (lf 270359)) (node (lf 1564847) (lf 1116994970222805036) (lf 1564847) (lf 1564847)) (node (lf 8929278100447367282850) (lf 14966636582) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10403029131) (lf 3350935) (lf 7748515297854340235284) (lf 10403029131)) (node (lf 88859811120682653817520134) (lf 7084252365015470014480) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6241787917) (lf 12885688384) (lf 6241787917) (lf 6241787917)) (node (lf 15772246187) (lf 1004417078058942514) (lf 15772246187) (lf 15772246187))) (node (node (lf 1543675923) (lf 3277173) (lf 114360350015526) (lf 1543675923)) (node (lf 16308986035) (lf 7084387477402337886232) (lf 16308986035) (lf 16308986035)) (node (lf 64327135158341) (lf 860280996443275272) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980549875) (lf 945866978798223434) (lf 16980549875) (lf 16980549875))) (node (node (lf 10330428900450345582600) (lf 107212853051420) (lf 120960372670546) (lf 10330428900450345582600)) (node (lf 16711622839) (lf 116553870049320) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675162) (lf 990896930777956364) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599005) (lf 9002758780282980319240) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 13221601413) (lf 3424537) (lf 120955675049996) (lf 13221601413)) (node (lf 1237135) (lf 107214866743354) (lf 1237135) (lf 1237135)) (node (lf 680003) (lf 136347495694380) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 1004410480452206634) (lf 16443547813) (lf 16443547813))) (node (node (lf 80999653353768227677749252) (lf 3162443) (lf 8117315080136474017828) (lf 80999653353768227677749252)) (node (lf 57728185999397) (lf 102264245534736) (lf 57728185999397) (lf 57728185999397)) (node (lf 8781650092566125297862) (lf 117661971955796) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194343) (lf 945860937456959544) (lf 16175194343) (lf 16175194343))) (node (node (lf 1220629) (lf 3359103) (lf 101166478721066) (lf 1220629)) (node (lf 12416491669) (lf 819740897712603164) (lf 12416491669) (lf 12416491669)) (node (lf 14832804037) (lf 909832137216704520) (lf 14832804037) (lf 14832804037)) (node (lf 16577880279) (lf 1099000918718709842) (lf 16577880279) (lf 16577880279))) (node (node (lf 3959660571) (lf 1135014318951071772) (lf 8117513249515194957880) (lf 3959660571)) (node (lf 94905178124558541550600218) (lf 1116992771199516712) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057693) (lf 860285395295158292) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007727) (lf 114358336749576) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13355835527) (lf 3326245) (lf 7674755338759085572108) (lf 13355835527)) (node (lf 6510092321) (lf 1335392) (lf 6510092321) (lf 6510092321)) (node (lf 12027736546106338197510) (lf 7084387493895012302902) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577781927) (lf 13289119814) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956875) (lf 3408215) (lf 8560118002699601379364) (lf 9731956875)) (node (lf 8633913991695749628042) (lf 7084252369413516525592) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12396716473473078771728) (lf 9150666037728258162766) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175194345) (lf 891820491177246788) (lf 16175194345) (lf 16175194345))) (node (node (lf 117108525703317) (lf 837759150552727568) (lf 103366441533496) (lf 117108525703317)) (node (lf 65424633258023) (lf 9150404801462079504412) (lf 65424633258023) (lf 65424633258023)) (node (lf 14430134423) (lf 1004384090159480844) (lf 14430134423) (lf 14430134423)) (node (lf 141303956283625) (lf 81372987424776) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15944730714125) (lf 13087014952) (lf 8117513257211776352326) (lf 15944730714125)) (node (lf 1548349) (lf 14362001448) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 1004418175557320724) (lf 794719) (lf 794719)) (node (lf 2023647) (lf 8560172030501967134728) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 1597573) (lf 17249018049) (lf 6936642381429482881036) (lf 1597573)) (node (lf 121506840682637) (lf 131954482479148) (lf 121506840682637) (lf 121506840682637)) (node (lf 16980123837) (lf 837769590141796396) (lf 16980123837) (lf 16980123837)) (node (lf 1876163) (lf 909817291058266148) (lf 1876163) (lf 1876163))) (node (node (lf 79174032212100) (lf 3424567) (lf 107762072190996) (lf 79174032212100)) (node (lf 10773348921001831055364) (lf 1080981571400237142) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 981897982089117834) (lf 113262180548666) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1925227) (lf 16375513183) (lf 1925227) (lf 1925227))) (node (node (lf 114908697059465) (lf 3342691) (lf 9002956954059747770404) (lf 114908697059465)) (node (lf 1071961176664227982) (lf 1116976278525018136) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133605361377491) (lf 120959097626716) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315699) (lf 936857580520210502) (lf 16846315699) (lf 16846315699))) (node (node (lf 14429642899) (lf 864780748853870616) (lf 127556503011396) (lf 14429642899)) (node (lf 66524816023607) (lf 963856088607408156) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357895706) (lf 891817738975625228) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250171) (lf 8117306057544056471560) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1409392645) (lf 3293453) (lf 91268860657676) (lf 1409392645)) (node (lf 778263) (lf 981891933365026870) (lf 778263) (lf 778263)) (node (lf 96718788228421268288241696) (lf 1135012667535654956) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047258149) (lf 1004410480183771174) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624270987) (lf 3473729) (lf 8117459186528457113620) (lf 13624270987)) (node (lf 819750800901554310) (lf 9664004112) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695823) (lf 927847082797678656) (lf 1695823) (lf 1695823)) (node (lf 138554573144292) (lf 990889780932476978) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 3422740499) (lf 3375481) (lf 7674674288259443916838) (lf 3422740499)) (node (lf 12416606373) (lf 8855301930079440338968) (lf 12416606373) (lf 12416606373)) (node (lf 51132995510293) (lf 860285394489851912) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712114389) (lf 1044946171204460618) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268893321) (lf 837759151358033948) (lf 134155988795496) (lf 10268893321)) (node (lf 16711688377) (lf 864786790262095912) (lf 16711688377) (lf 16711688377)) (node (lf 53332555817045) (lf 1044912086343999500) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224719069) (lf 6936741458422261956616) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 7231862348606289805445) (lf 3440925) (lf 7674674273965792755724) (lf 7231862348606289805445)) (node (lf 1826959) (lf 927847087293972544) (lf 1826959) (lf 1826959)) (node (lf 1728707) (lf 7822239238048180518958) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 990896932791222314) (lf 7986815079) (lf 7986815079))) (node (node (lf 702640716170477700) (lf 3490125) (lf 97867541135396) (lf 702640716170477700)) (node (lf 32438747504683) (lf 113259361976336) (lf 32438747504683) (lf 32438747504683)) (node (lf 8781650092016033906830) (lf 136353669906516) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943791) (lf 1044940129259290680) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182981046451145187346) (lf 3506559) (lf 111062083518506) (lf 10182981046451145187346)) (node (lf 16443220133) (lf 954848888546983964) (lf 16443220133) (lf 16443220133)) (node (lf 14295802005) (lf 945860934235734024) (lf 14295802005) (lf 14295802005)) (node (lf 16577650871) (lf 5460866824533992112136) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107389979) (lf 107214597963816) (lf 8560280145480326545468) (lf 6107389979)) (node (lf 103916399583387) (lf 954865381221548072) (lf 103916399583387) (lf 103916399583387)) (node (lf 8389369885) (lf 882810540257738772) (lf 8389369885) (lf 8389369885)) (node (lf 909407) (lf 7748434226463977652232) (lf 909407) (lf 909407)))) (node (node (node (lf 7305658333200028598407) (lf 3244331) (lf 8560280119092047478796) (lf 7305658333200028598407)) (node (lf 10805780625) (lf 16913031292) (lf 10805780625) (lf 10805780625)) (node (lf 118211393151111) (lf 7822284278442500816950) (lf 118211393151111) (lf 118211393151111)) (node (lf 66527500754985) (lf 13556768842) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11745222795) (lf 3539287) (lf 8560136017098110894116) (lf 11745222795)) (node (lf 33538124849165) (lf 9297861658262689251352) (lf 33538124849165) (lf 33538124849165)) (node (lf 131955422773392) (lf 1135023662652194900) (lf 131955422773392) (lf 131955422773392)) (node (lf 16175145169) (lf 909834883244310596) (lf 16175145169) (lf 16175145169))) (node (node (lf 10537312389) (lf 927848735286345744) (lf 114361557975096) (lf 10537312389)) (node (lf 101717107957911) (lf 9150422815860589019164) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798001593970114710) (lf 1004393985764278284) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114361) (lf 7305577260705321746440) (lf 16712114361) (lf 16712114361))) (node (node (lf 33537050976269) (lf 100066497314860) (lf 8560280156475442823248) (lf 33537050976269)) (node (lf 33539064438813) (lf 16643981352) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827035) (lf 1044916484390510612) (lf 1827035) (lf 1827035)) (node (lf 9445859000902036996286) (lf 9002902895471056437256) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 8559955859918876213260) (lf 1597575)) (node (lf 121508719730837) (lf 878304193596047406) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564735) (lf 981884780365135916) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 945846088077295652) (lf 1892547) (lf 1892547))) (node (node (lf 1138699) (lf 3211577) (lf 120956211920916) (lf 1138699)) (node (lf 30239724216359) (lf 131952334995552) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436432453) (lf 138550948364346) (lf 5436432453) (lf 5436432453)) (node (lf 1958123) (lf 882810542271004722) (lf 1958123) (lf 1958123))) (node (node (lf 114909770817673) (lf 3342697) (lf 93469628776486) (lf 114909770817673)) (node (lf 11289668611578869858322) (lf 6863008534118911098904) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8043744303020015894674) (lf 860268901815189512) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727597867093) (lf 990900782491205702) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7896026202252887867526) (lf 981891931351760920) (lf 114362765934666) (lf 7896026202252887867526)) (node (lf 35737953443865) (lf 9150666010240467468316) (lf 35737953443865) (lf 35737953443865)) (node (lf 138003542139083) (lf 909804096918732812) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732084797) (lf 91268592222216) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 4630683653) (lf 3490065) (lf 97865930522636) (lf 4630683653)) (node (lf 1319063) (lf 1135014320695902262) (lf 1319063) (lf 1319063)) (node (lf 1153027620231151800) (lf 16107044908) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1908965) (lf 1004418176765280294) (lf 1908965) (lf 1908965))) (node (node (lf 7453250302387237781643) (lf 3178821) (lf 9002956945263654748180) (lf 7453250302387237781643)) (node (lf 8486322024707295297670) (lf 1080943082922639376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405666967755) (lf 1135012667535917120) (lf 131405666967755) (lf 131405666967755)) (node (lf 16913400036) (lf 882806688410271800) (lf 16913400036) (lf 16913400036))) (node (node (lf 12013707411) (lf 3539321) (lf 8560172046994641551398) (lf 12013707411)) (node (lf 12685041813) (lf 116558433779736) (lf 12685041813) (lf 12685041813)) (node (lf 14295916741) (lf 860290892048072712) (lf 14295916741) (lf 14295916741)) (node (lf 2023543) (lf 990906273606893648) (lf 2023543) (lf 2023543))) (node (node (lf 10268876937) (lf 954870333855924252) (lf 7674728341350577111096) (lf 10268876937)) (node (lf 1531963) (lf 1135002771930857512) (lf 1531963) (lf 1531963)) (node (lf 8389369947) (lf 1004392886789505044) (lf 8389369947) (lf 8389369947)) (node (lf 16980549853) (lf 8560054936911655288840) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 2617319431) (lf 3440927) (lf 9002839847275296391180) (lf 2617319431)) (node (lf 2214830097) (lf 1080969474624847936) (lf 2214830097) (lf 2214830097)) (node (lf 116561454579844) (lf 116559910174766) (lf 116561454579844) (lf 116561454579844)) (node (lf 6912794663) (lf 12348809272) (lf 6912794663) (lf 6912794663))) (node (node (lf 85771571798148) (lf 3178833) (lf 108862657576996) (lf 85771571798148)) (node (lf 90068884478223274941366282) (lf 131951059927056) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465169) (lf 138553095848026) (lf 5436465169) (lf 5436465169)) (node (lf 8855513644349823500462) (lf 882808887433527356) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 86321931657363) (lf 734172510832263184) (lf 134151828045866) (lf 86321931657363)) (node (lf 1098981675520901284) (lf 10469343260) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 134705007206549) (lf 990866691188293640) (lf 134705007206549) (lf 134705007206549)) (node (lf 70926621122665) (lf 6789032397843495747592) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14698127515) (lf 1335336) (lf 8117477227315245695044) (lf 14698127515)) (node (lf 138001260109995) (lf 12885426216) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053717661) (lf 891794096455729172) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105583) (lf 7748461248061741924360) (lf 2105583) (lf 2105583)))) (node (node (node (lf 22541666164741) (lf 3506477) (lf 7674584206371291693076) (lf 22541666164741)) (node (lf 303139) (lf 113260637192270) (lf 303139) (lf 303139)) (node (lf 1035945575395639430) (lf 9298023804341949300790) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282160193960349040680) (lf 13959422032) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13892968591) (lf 3490139) (lf 9002893903664964468772) (lf 13892968591)) (node (lf 61026049810471) (lf 10200875032) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728595) (lf 1135039055815114848) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 945863686705791044) (lf 1990771) (lf 1990771))) (node (node (lf 7822122132367603810436) (lf 107212048171024) (lf 134152767569976) (lf 7822122132367603810436)) (node (lf 100617327796375) (lf 9150449837458353291292) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711852185) (lf 9396019212) (lf 16711852185) (lf 16711852185)) (node (lf 9445854497302812360888) (lf 8117233999950018412552) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85835946946058649289785356) (lf 105564055535660) (lf 9003056058540317540434) (lf 85835946946058649289785356)) (node (lf 68723839311917) (lf 1135020364117164072) (lf 68723839311917) (lf 68723839311917)) (node (lf 12986944728738600452128) (lf 11006631972) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8658067553) (lf 7748569334452799012872) (lf 8658067553) (lf 8658067553)))))) (node (node (node (node (node (lf 155655) (lf 8657969249) (lf 8560280116893024223240) (lf 155655)) (node (lf 121506572230805) (lf 116561319460908) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953559227) (lf 119853210615848) (lf 12953559227) (lf 12953559227)) (node (lf 942181) (lf 1004403882979688484) (lf 942181) (lf 942181))) (node (node (lf 9740061028098481635332) (lf 3522863) (lf 7231871355800711905300) (lf 9740061028098481635332)) (node (lf 1368227) (lf 981901280086278228) (lf 1368227) (lf 1368227)) (node (lf 5302214667) (lf 9150539923744552026166) (lf 5302214667) (lf 5302214667)) (node (lf 136905372803301) (lf 14765514844) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 82209907356971112272592904) (lf 3473761) (lf 9002920925262728740900) (lf 82209907356971112272592904)) (node (lf 96218744414351) (lf 1116976278524985368) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438002440724053245970) (lf 105014367084580) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577896691) (lf 1004423676336767044) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838659591) (lf 878287699444989976) (lf 120958896275516) (lf 5838659591)) (node (lf 9076653869361651925158) (lf 10469769244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16644751512) (lf 1004403881369075724) (lf 16644751512) (lf 16644751512)) (node (lf 16980599027) (lf 90169080578056) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1597587) (lf 3326211) (lf 6936714439023520940044) (lf 1597587)) (node (lf 8117414157133615939724) (lf 963877534318641198) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1581247) (lf 954865381221548076) (lf 1581247) (lf 1581247)) (node (lf 1990851) (lf 1044925280483532836) (lf 1990851) (lf 1990851))) (node (node (lf 5033385995) (lf 3522875) (lf 7748461254658811691028) (lf 5033385995)) (node (lf 56628540203047) (lf 1117024662070427760) (lf 56628540203047) (lf 56628540203047)) (node (lf 6241738765) (lf 113262583201856) (lf 6241738765) (lf 6241738765)) (node (lf 16040943787) (lf 909832140035276850) (lf 16040943787) (lf 16040943787))) (node (node (lf 936836693155233928) (lf 3506545) (lf 103365233573926) (lf 936836693155233928)) (node (lf 12282388627) (lf 8855256894083166552088) (lf 12282388627) (lf 12282388627)) (node (lf 51132995625029) (lf 1004392885984198664) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724936103172250566740) (lf 1099000917913403462) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10330428900450345598996) (lf 89620666974236) (lf 120960238452816) (lf 10330428900450345598996)) (node (lf 11511308765289750265880) (lf 102258474057768) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 138003407790235) (lf 945832893937762316) (lf 138003407790235) (lf 138003407790235)) (node (lf 14020102025499227422780) (lf 7674593206973476683784) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 13221568645) (lf 3293461) (lf 111060070252556) (lf 13221568645)) (node (lf 1269903) (lf 927848738104918074) (lf 1269903) (lf 1269903)) (node (lf 565315) (lf 1080980466318344236) (lf 565315) (lf 565315)) (node (lf 1876165) (lf 11409285162) (lf 1876165) (lf 1876165))) (node (node (lf 1946296333) (lf 3162439) (lf 6789149506826970382372) (lf 1946296333)) (node (lf 57728185999399) (lf 954842291477250064) (lf 57728185999399) (lf 57728185999399)) (node (lf 113813078204559) (lf 131955220676686) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449960527) (lf 909832140437930040) (lf 7449960527) (lf 7449960527))) (node (node (lf 14161240211) (lf 3416479) (lf 9002956955159259398182) (lf 14161240211)) (node (lf 12685090981) (lf 1116976278525444120) (lf 12685090981) (lf 12685090981)) (node (lf 121510330785941) (lf 891817738707189768) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130791) (lf 1004423677276291154) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416393353) (lf 1080953531236483100) (lf 7674755362948341383224) (lf 12416393353)) (node (lf 32439015923739) (lf 963870381587218472) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555767837) (lf 12819005460) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056891) (lf 107761266884616) (lf 1056891) (lf 1056891)))) (node (node (node (lf 11208302727) (lf 3195173) (lf 7748515293456293724172) (lf 11208302727)) (node (lf 6509830169) (lf 14228676692) (lf 6509830169) (lf 6509830169)) (node (lf 56630687883271) (lf 9150539919346505515054) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040911047) (lf 13154902084) (lf 16040911047) (lf 16040911047))) (node (node (lf 3154239499) (lf 3293523) (lf 134151425392676) (lf 3154239499)) (node (lf 1053944579064422562) (lf 8855391997673941401616) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 6510223377) (lf 954876377143345230) (lf 6510223377) (lf 6510223377)) (node (lf 1657395039200723024) (lf 936852082962071612) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 14295408787) (lf 107212047745040) (lf 114361155321906) (lf 14295408787)) (node (lf 1499191) (lf 9297942725255005323292) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248573974) (lf 1099000913752653832) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130805) (lf 9002641686692668473352) (lf 16712130805) (lf 16712130805))) (node (node (lf 14698373275) (lf 117660831105064) (lf 8560280149878373056580) (lf 14698373275)) (node (lf 9224227824150620029082) (lf 1135012667535654952) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1135028616763703452) (lf 936830092729516052) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2056415) (lf 9002857859474782650376) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 1138821) (lf 17249050865) (lf 6272559594774731063308) (lf 1138821)) (node (lf 88521223348365) (lf 10939531308) (lf 88521223348365) (lf 88521223348365)) (node (lf 16980091067) (lf 11677319212) (lf 16980091067) (lf 16980091067)) (node (lf 1892581) (lf 1004410480049553444) (lf 1892581) (lf 1892581))) (node (node (lf 84122371432581) (lf 3277107) (lf 8560054943508725055508) (lf 84122371432581)) (node (lf 10773096719422698307588) (lf 1135023667417153620) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 129207314800843) (lf 7822284280641524072506) (lf 129207314800843) (lf 129207314800843)) (node (lf 136355080093924) (lf 15570108511) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 10035389081661512712200) (lf 3162467) (lf 9002947946860493013028) (lf 10035389081661512712200)) (node (lf 855780147877691534) (lf 864774695634173976) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 118211795902611) (lf 122608834625599) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880275) (lf 1099000917779185732) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282175639) (lf 107212584615960) (lf 114362363281476) (lf 12282175639)) (node (lf 1515577) (lf 8043735265026314502172) (lf 1515577) (lf 1515577)) (node (lf 50033349713947) (lf 882810539720867852) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846315739) (lf 7453223270889304653832) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1409359877) (lf 3260681) (lf 8560027917512914272268) (lf 1409359877)) (node (lf 270351) (lf 864791194952532022) (lf 270351) (lf 270351)) (node (lf 1581121) (lf 12885426220) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 1004400584578973734) (lf 1876069) (lf 1876069))) (node (node (lf 11476770955) (lf 3375425) (lf 8117450179329202356244) (lf 11476770955)) (node (lf 100617059360903) (lf 85771570872336) (lf 100617059360903) (lf 100617059360903)) (node (lf 6241689613) (lf 131954281152576) (lf 6241689613) (lf 6241689613)) (node (lf 16980517099) (lf 945860937054306354) (lf 16980517099) (lf 16980517099))) (node (node (lf 1812111379) (lf 3309941) (lf 120957419880486) (lf 1812111379)) (node (lf 102816619585683) (lf 102264782405656) (lf 102816619585683) (lf 102816619585683)) (node (lf 46734814781461) (lf 12818907144) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662549) (lf 1004418179181199434) (lf 16443662549) (lf 16443662549))) (node (node (lf 101715094462613) (lf 878297595318222876) (lf 134154512400466) (lf 101715094462613)) (node (lf 106115288719513) (lf 6442811432) (lf 106115288719513) (lf 106115288719513)) (node (lf 9224371956933029609626) (lf 990868890211549196) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980598973) (lf 93467615510536) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 11074183301) (lf 3490073) (lf 127552744914956) (lf 11074183301)) (node (lf 1564823) (lf 1080966176089964602) (lf 1564823) (lf 1564823)) (node (lf 1614019) (lf 138546787385388) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 891817740988891178) (lf 15369543845) (lf 15369543845))) (node (node (lf 86321394720907) (lf 3260747) (lf 8560036937906308562980) (lf 86321394720907)) (node (lf 57727112224777) (lf 105562780467216) (lf 57727112224777) (lf 57727112224777)) (node (lf 8191291231262545068174) (lf 119860995244116) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194319) (lf 1004418177973239864) (lf 16175194319) (lf 16175194319))) (node (node (lf 46730922074131) (lf 3383707) (lf 103365502009386) (lf 46730922074131)) (node (lf 16443187365) (lf 837755296490520604) (lf 16443187365) (lf 16443187365)) (node (lf 16443482325) (lf 909801897895477256) (lf 16443482325) (lf 16443482325)) (node (lf 16577880247) (lf 1044956066809110620) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107144219) (lf 10939105320) (lf 9002956965054864048184) (lf 6107144219)) (node (lf 103916399648939) (lf 1135007169977434152) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389369941) (lf 801722103908155412) (lf 8389369941) (lf 8389369941)) (node (lf 1007711) (lf 120955406614536) (lf 1007711) (lf 1007711)))) (node (node (node (lf 11208417415) (lf 3162407) (lf 8117477196528920117260) (lf 11208417415)) (node (lf 10805813401) (lf 1597536) (lf 10805813401) (lf 10805813401)) (node (lf 12027736550504384708614) (lf 7822257256844736544822) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 13288333382) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956871) (lf 3424599) (lf 7453331372673524531236) (lf 9731956871)) (node (lf 33538124898341) (lf 85772107743256) (lf 33538124898341) (lf 33538124898341)) (node (lf 132505178595473) (lf 963886874932985940) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194321) (lf 891820484734795844) (lf 16175194321) (lf 16175194321))) (node (node (lf 10268876933) (lf 878304191582781456) (lf 107764488110136) (lf 10268876933)) (node (lf 93696104730989123407855638) (lf 102265050841116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577650887) (lf 860277698176778252) (lf 16577650887) (lf 16577650887)) (node (lf 17249018101) (lf 6567707497755597504520) (lf 17249018101) (lf 17249018101))) (node (node (lf 33537051025429) (lf 131954482479144) (lf 8117504252211544850506) (lf 33537051025429)) (node (lf 35738222026797) (lf 14630469672) (lf 35738222026797) (lf 35738222026797)) (node (lf 778331) (lf 990896931314827284) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 9002893888271801679880) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 1138823) (lf 17248952513) (lf 7231790286609372577804) (lf 1138823)) (node (lf 121508719763613) (lf 136350381572140) (lf 121508719763613) (lf 121508719763613)) (node (lf 139101174472861) (lf 864791188308672556) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876131) (lf 1004413778584485924) (lf 1876131) (lf 1876131))) (node (node (lf 83572078723204) (lf 3473719) (lf 111060607123476) (lf 83572078723204)) (node (lf 10773348923200854310916) (lf 119859854442586) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1053955576127045770) (lf 116560715481146) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8255266891) (lf 16376389748) (lf 8255266891) (lf 8255266891))) (node (node (lf 88520417976457) (lf 3178857) (lf 8560280132286187012132) (lf 88520417976457)) (node (lf 8781505959233624260750) (lf 1134990677302935576) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120410953375891) (lf 860264503768612872) (lf 120410953375891) (lf 120410953375891)) (node (lf 16309182643) (lf 945864786217418822) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282159239) (lf 878307490654584856) (lf 134153572876356) (lf 12282159239)) (node (lf 31339772715033) (lf 981870487116922908) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510733439179) (lf 891789698409218060) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846119099) (lf 8560027915313891016712) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 2483134469) (lf 3375377) (lf 6789149493632830849036) (lf 2483134469)) (node (lf 778255) (lf 107214598307894) (lf 778255) (lf 778255)) (node (lf 11806492703664705601568) (lf 13825065004) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852564549) (lf 1004411579695415334) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476885643) (lf 3506497) (lf 8560199058696801173524) (lf 11476885643)) (node (lf 1035927981531652258) (lf 927820693310341136) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 100949364644900102929465358) (lf 954868680561950784) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16108044516) (lf 1044940128856637490) (lf 16108044516) (lf 16108044516))) (node (node (lf 5570453523) (lf 3424633) (lf 8560118003799113007142) (lf 5570453523)) (node (lf 12416606357) (lf 9150449835259330035736) (lf 12416606357) (lf 12416606357)) (node (lf 64327672045589) (lf 860288693024784392) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980549861) (lf 1099000918181838922) (lf 16980549861) (lf 16980549861))) (node (node (lf 12416393367) (lf 864780749122306076) (lf 7231970454783723536440) (lf 12416393367)) (node (lf 16711622809) (lf 11677319208) (lf 16711622809) (lf 16711622809)) (node (lf 6510321755) (lf 1098983321835044876) (lf 6510321755) (lf 6510321755)) (node (lf 17249050845) (lf 7231889363602151653384) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1105927) (lf 3490077) (lf 7748461250260765179916) (lf 1105927)) (node (lf 8191210140627507527822) (lf 963875884313002048) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1613893) (lf 7822257252446690033710) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 12819251250) (lf 7047274567) (lf 7047274567))) (node (node (lf 79174300680324) (lf 3359055) (lf 101166076067876) (lf 79174300680324)) (node (lf 32438613270539) (lf 116557896908816) (lf 32438613270539) (lf 32438613270539)) (node (lf 1712209) (lf 138552693194836) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 1044936275599810616) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182981044251920580612) (lf 3539327) (lf 114360618450986) (lf 10182981044251920580612)) (node (lf 16443220117) (lf 981870486713860124) (lf 16443220117) (lf 16443220117)) (node (lf 16443416725) (lf 945830694914506760) (lf 16443416725) (lf 16443416725)) (node (lf 9150697582724241866934) (lf 6051162634893771505672) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537361555) (lf 102265520603176) (lf 9003002003250161090620) (lf 10537361555)) (node (lf 138001394393259) (lf 102261024309288) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103053766869) (lf 882786897200971796) (lf 139103053766869) (lf 139103053766869)) (node (lf 115457138689183988937637950) (lf 8117369107938839773192) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1122313) (lf 3375405) (lf 9003001976861882023948) (lf 1122313)) (node (lf 12953329817) (lf 954876383787122766) (lf 12953329817) (lf 12953329817)) (node (lf 1035945575865442498) (lf 864791190456238134) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66528037642281) (lf 14966931530) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13892706443) (lf 3359067) (lf 7748515306650433257508) (lf 13892706443)) (node (lf 1351112876580225036) (lf 83565836828696) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 131955422773392) (lf 1135024762163822678) (lf 131955422773392) (lf 131955422773392)) (node (lf 17248952529) (lf 1004413780731969604) (lf 17248952529) (lf 17248952529))) (node (node (lf 117108525670533) (lf 963877532305375248) (lf 115461069619256) (lf 117108525670533)) (node (lf 135802102669491) (lf 105563585773596) (lf 135802102669491) (lf 135802102669491)) (node (lf 16711868629) (lf 860280996711710732) (lf 16711868629) (lf 16711868629)) (node (lf 17249018089) (lf 7453151213295266594824) (lf 17249018089) (lf 17249018089))) (node (node (lf 51129237020685) (lf 107214597963820) (lf 9003002014245277368400) (lf 51129237020685)) (node (lf 68723570860077) (lf 16912449576) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827031) (lf 1099000914557960212) (lf 1827031) (lf 1827031)) (node (lf 2105473) (lf 8117477194329896861704) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 9002677717688710758412) (lf 1204363)) (node (lf 121508719730829) (lf 11678277678) (lf 121508719730829) (lf 121508719730829)) (node (lf 532543) (lf 100062001020972) (lf 532543) (lf 532543)) (node (lf 1892515) (lf 1004418176631062564) (lf 1892515) (lf 1892515))) (node (node (lf 2885787659) (lf 3277113) (lf 127553281785876) (lf 2885787659)) (node (lf 30239321546759) (lf 131954482479200) (lf 30239321546759) (lf 30239321546759)) (node (lf 6241787979) (lf 963872581281824826) (lf 6241787979) (lf 6241787979)) (node (lf 2056427) (lf 882803389875388466) (lf 2056427) (lf 2056427))) (node (node (lf 720655664502898824) (lf 3285391) (lf 6936741474914936373286) (lf 720655664502898824)) (node (lf 11289920815357227327522) (lf 7084369463003828371480) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8929188018558074372242) (lf 666607518017028104) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724936103172250681444) (lf 990900776048754758) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1253401) (lf 107212585041944) (lf 115462277578826) (lf 1253401)) (node (lf 66524816023593) (lf 9298239962830412316700) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733373595) (lf 1004413776973873164) (lf 121510733373595) (lf 121510733373595)) (node (lf 70926889558077) (lf 6789149491433807593480) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 4630814725) (lf 3522833) (lf 101164465455116) (lf 4630814725)) (node (lf 1319055) (lf 864793393975787578) (lf 1319055) (lf 1319055)) (node (lf 9445602264933595545760) (lf 16643981356) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16443580645) (lf 1004423674323501094) (lf 16443580645) (lf 16443580645))) (node (node (lf 1155085) (lf 3195205) (lf 8560280123490093989908) (lf 1155085)) (node (lf 31338833174565) (lf 1116971880478474256) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912858300559) (lf 9150666030031676768320) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 1004410481391730744) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 3187075) (lf 9002893904764476096550) (lf 14161191059)) (node (lf 16443220147) (lf 10201333784) (lf 16443220147) (lf 16443220147)) (node (lf 16443416787) (lf 1004406080123928584) (lf 16443416787) (lf 16443416787)) (node (lf 8121147479) (lf 1044949469739343952) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416393365) (lf 963877533110681628) (lf 7748515317645549535288) (lf 12416393365)) (node (lf 33539064487979) (lf 837769590141796392) (lf 33539064487979) (lf 33539064487979)) (node (lf 6241869853) (lf 747678908379611156) (lf 6241869853) (lf 6241869853)) (node (lf 16980549821) (lf 9002776794681489833992) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 4764803079) (lf 3473695) (lf 8560136003903971360780) (lf 4764803079)) (node (lf 4362346525) (lf 1116998271643877440) (lf 4362346525) (lf 4362346525)) (node (lf 125357547602052) (lf 11677728814) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040927463) (lf 14966784056) (lf 16040927463) (lf 16040927463))) (node (node (lf 1171471) (lf 3211601) (lf 111061680865316) (lf 1171471)) (node (lf 90068884532266470469812234) (lf 136349106503696) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62128917192783) (lf 16107044960) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 1004410481660166204) (lf 1974385) (lf 1974385))) (node (node (lf 10268876947) (lf 878287698908119056) (lf 101167015591986) (lf 10268876947)) (node (lf 1098981675520901268) (lf 954848888547016732) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 134704470204565) (lf 1044909887320743944) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528306077753) (lf 6936606350433440595976) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550627475) (lf 1597480) (lf 8117504248913009967172) (lf 12550627475)) (node (lf 138001260109979) (lf 954868679756480552) (lf 138001260109979) (lf 138001260109979)) (node (lf 138553297944788) (lf 1004411578487455764) (lf 138553297944788) (lf 138553297944788)) (node (lf 2105567) (lf 8117396129536604045320) (lf 2105567) (lf 2105567)))) (node (node (node (lf 22541666230281) (lf 3359023) (lf 7748371182666264117268) (lf 22541666230281)) (node (lf 319523) (lf 113262784675918) (lf 319523) (lf 319523)) (node (lf 8486466157489704943750) (lf 116560447045686) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196222757368004648) (lf 14966980688) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 7600842263877932630150) (lf 3318163) (lf 7748524313849688014884) (lf 7600842263877932630150)) (node (lf 61026049810447) (lf 927825091356852248) (lf 61026049810447) (lf 61026049810447)) (node (lf 50033618231379) (lf 1135043453861691488) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852679251) (lf 945863680263340100) (lf 7852679251) (lf 7852679251))) (node (node (lf 1237015) (lf 1080971122617221136) (lf 107764756545596) (lf 1237015)) (node (lf 135801968418983) (lf 9298023790048298139676) (lf 135801968418983) (lf 135801968418983)) (node (lf 16644751572) (lf 14966423564) (lf 16644751572) (lf 16644751572)) (node (lf 2056315) (lf 8559955857719852957704) (lf 2056315) (lf 2056315))) (node (node (lf 85837127537679366701088780) (lf 1335340) (lf 9003056064037875679324) (lf 85837127537679366701088780)) (node (lf 68723839311901) (lf 116554675683368) (lf 68723839311901) (lf 68723839311901)) (node (lf 12987084341976450695200) (lf 14966620196) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067521) (lf 8560226073697495678984) (lf 8658067521) (lf 8658067521)))))) (node (node (node (node (node (lf 155659) (lf 8657969217) (lf 9003001974662858768392) (lf 155659)) (node (lf 103914386186381) (lf 117660831105068) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557187741) (lf 131948912312360) (lf 106115557187741) (lf 106115557187741)) (node (lf 942183) (lf 1004406082002976804) (lf 942183) (lf 942183))) (node (node (lf 9740061028098951421958) (lf 3162419) (lf 7748380189865518874644) (lf 9740061028098951421958)) (node (lf 1400995) (lf 116559172075604) (lf 1400995) (lf 1400995)) (node (lf 7181393995) (lf 1116992771199860790) (lf 7181393995) (lf 7181393995)) (node (lf 1117024664621465828) (lf 14764728412) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10035389073414974177288) (lf 3490145) (lf 7748569349845961801764) (lf 10035389073414974177288)) (node (lf 131403384971431) (lf 1134990677302902808) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438020455122562727954) (lf 122606687084582) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846332147) (lf 1044942878508122180) (lf 16846332147) (lf 16846332147))) (node (node (lf 5838921751) (lf 89620398538776) (lf 127555966140476) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 131951865233436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16644735128) (lf 860290892316508172) (lf 16644735128) (lf 16644735128)) (node (lf 16980599019) (lf 6789140484234552836104) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7674584201973245181964) (lf 7158066364012550996100)) (node (lf 8117414155484147122316) (lf 981891932828155950) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564859) (lf 102261024309292) (lf 1564859) (lf 1564859)) (node (lf 1990819) (lf 1099000915631702052) (lf 1990819) (lf 1990819))) (node (node (lf 5033517067) (lf 3277117) (lf 9002839851673342902292) (lf 5033517067)) (node (lf 88859811120685952419553314) (lf 684626310882066448) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 6241787973) (lf 116561118134336) (lf 6241787973) (lf 6241787973)) (node (lf 16846250187) (lf 936853737799548978) (lf 16846250187) (lf 16846250187))) (node (node (lf 936836693155217544) (lf 3539313) (lf 107763280150566) (lf 936836693155217544)) (node (lf 16308953267) (lf 9150404799263056248856) (lf 16308953267) (lf 16308953267)) (node (lf 64327672045651) (lf 747672311309844488) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028083) (lf 936859779543466058) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10330428896601853558792) (lf 107212853018652) (lf 127557308317776) (lf 10330428896601853558792)) (node (lf 12953526455) (lf 105557411594280) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029675210) (lf 1004418175020449804) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599029) (lf 8117315064743311228936) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 10000375941) (lf 3326229) (lf 114358605185036) (lf 10000375941)) (node (lf 1564827) (lf 981891933633462330) (lf 1564827) (lf 1564827)) (node (lf 581699) (lf 117654187327532) (lf 581699) (lf 581699)) (node (lf 1876133) (lf 882810541734133802) (lf 1876133) (lf 1876133))) (node (node (lf 3020038157) (lf 3211591) (lf 6936723459416915230756) (lf 3020038157)) (node (lf 57727112241161) (lf 79171280011280) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532717199) (lf 136353267253326) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449731119) (lf 1004413779926663224) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161436819) (lf 3441021) (lf 8560280133385698639910) (lf 14161436819)) (node (lf 12685090965) (lf 9298239960631389061144) (lf 12685090965) (lf 12685090965)) (node (lf 117112149942421) (lf 891787499385962504) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130775) (lf 1044950569250971730) (lf 16712130775) (lf 16712130775))) (node (node (lf 6789122479188201341064) (lf 1080971123422527516) (lf 8117504242315940200504) (lf 6789122479188201341064)) (node (lf 67623924949035) (lf 100062001020968) (lf 67623924949035) (lf 67623924949035)) (node (lf 8389402717) (lf 9932890132) (lf 8389402717) (lf 8389402717)) (node (lf 1056879) (lf 108860778528776) (lf 1056879) (lf 1056879)))) (node (node (node (lf 13355786375) (lf 3260709) (lf 8117450174931155845132) (lf 13355786375)) (node (lf 4362346513) (lf 14362894422) (lf 4362346513) (lf 4362346513)) (node (lf 12027736550504854511682) (lf 9298239972726016966702) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911015) (lf 13154115652) (lf 16040911015) (lf 16040911015))) (node (node (lf 3154239495) (lf 3342675) (lf 7674674287159932289060) (lf 3154239495)) (node (lf 1053937981793255562) (lf 702645107438092312) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7583965201) (lf 8855392031758801862734) (lf 7583965201) (lf 7583965201)) (node (lf 13577380161132323209296) (lf 1004418178241675324) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 86321931657349) (lf 819744752043212816) (lf 120958225186866) (lf 86321931657349)) (node (lf 31339772796967) (lf 6863008536317934354460) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430134471) (lf 860268902083624972) (lf 14430134471) (lf 14430134471)) (node (lf 16712130793) (lf 6051198663690790535176) (lf 16712130793) (lf 16712130793))) (node (node (lf 8043618171440365453450) (lf 119859854393384) (lf 9003002007648207601732) (lf 8043618171440365453450)) (node (lf 9224227824150619963546) (lf 13825065000) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138553297895580) (lf 1004417076045676564) (lf 138553297895580) (lf 138553297895580)) (node (lf 2056383) (lf 7748515291257270468616) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 1204357) (lf 17249050817) (lf 81373255860236) (lf 1204357)) (node (lf 121506840682645) (lf 13087014956) (lf 121506840682645) (lf 121506840682645)) (node (lf 139100906021021) (lf 95663954444332) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925349) (lf 891802892548751396) (lf 1925349) (lf 1925349))) (node (node (lf 684626317392527492) (lf 3309875) (lf 101165002326036) (lf 684626317392527492)) (node (lf 10773348923201055662114) (lf 981902379597906006) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 120410416439435) (lf 864793389479493690) (lf 120410416439435) (lf 120410416439435)) (node (lf 136355549880550) (lf 15571083368) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 79724190736521) (lf 3260771) (lf 8117513238520078680100) (lf 79724190736521)) (node (lf 1071961176664260774) (lf 10200907800) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605361361107) (lf 108864469721158) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880243) (lf 909835982755938374) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429659287) (lf 819744752580083736) (lf 115461874925636) (lf 14429659287)) (node (lf 35737953558569) (lf 954848889352650780) (lf 35737953558569) (lf 35737953558569)) (node (lf 67626072629275) (lf 882782499154460684) (lf 67626072629275) (lf 67626072629275)) (node (lf 16846315707) (lf 7674584199774221926408) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2483101701) (lf 3293449) (lf 9002749775282748817420) (lf 2483101701)) (node (lf 778273) (lf 13087719478) (lf 778273) (lf 778273)) (node (lf 11806208975238779568160) (lf 954868679756480556) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852597349) (lf 1004403883113906214) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624254603) (lf 3408193) (lf 8560172037099036901396) (lf 13624254603)) (node (lf 127005875364007) (lf 7822122127965194256400) (lf 127005875364007) (lf 127005875364007)) (node (lf 1495239061718728716) (lf 136352327729216) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 16980517093) (lf 1004418177570586674) (lf 16980517093) (lf 16980517093))) (node (node (lf 3422724115) (lf 3342709) (lf 127554489745446) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 105563317338136) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135158293) (lf 9127583752) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980582645) (lf 990902975072010314) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268893333) (lf 819744752848519196) (lf 127558113624156) (lf 10268893333)) (node (lf 136901614297241) (lf 136347495268392) (lf 136901614297241) (lf 136901614297241)) (node (lf 9224371956382669815962) (lf 1004423672578670604) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067049149) (lf 6567806576947399835656) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 13221666949) (lf 3375389) (lf 134149814779916) (lf 13221666949)) (node (lf 1826967) (lf 12886237248) (lf 1826967) (lf 1826967)) (node (lf 1630403) (lf 1117024657037197356) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 936842187357421610) (lf 1892455) (lf 1892455))) (node (node (lf 86321394720901) (lf 3342667) (lf 93469494558756) (lf 86321394720901)) (node (lf 57728185999369) (lf 7600923328666862616592) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092566125297806) (lf 14227865684) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194287) (lf 990896933730746424) (lf 16175194287) (lf 16175194287))) (node (node (lf 46731190542357) (lf 3408255) (lf 107763548586026) (lf 46731190542357)) (node (lf 16443187349) (lf 864776894657396764) (lf 16443187349) (lf 16443187349)) (node (lf 14832803989) (lf 1004413776705437704) (lf 14832803989) (lf 14832803989)) (node (lf 16577781975) (lf 1098999268176199772) (lf 16577781975) (lf 16577781975))) (node (node (lf 3959644171) (lf 13086588968) (lf 8560280143281303289912) (lf 3959644171)) (node (lf 103916399648923) (lf 864793387331960872) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241820701) (lf 828743701672427540) (lf 6241820701) (lf 6241820701)) (node (lf 974959) (lf 127552476479496) (lf 974959) (lf 974959)))) (node (node (node (lf 13355901063) (lf 3211559) (lf 8117504218126684389388) (lf 13355901063)) (node (lf 10805813393) (lf 16107724912) (lf 10805813393) (lf 10805813393)) (node (lf 98531217821735768159698950) (lf 9297996782744185028662) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266164902) (lf 14966898758) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11745239183) (lf 3473751) (lf 7674692301558441803812) (lf 11745239183)) (node (lf 24741897609229) (lf 702645111196188696) (lf 24741897609229) (lf 24741897609229)) (node (lf 16107839694) (lf 981901273442500692) (lf 16107839694) (lf 16107839694)) (node (lf 132507192074449) (lf 1004411581708681284) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 117108257235077) (lf 864780748316999696) (lf 108863999754296) (lf 117108257235077)) (node (lf 93696104730989123407757334) (lf 7822257242551085383708) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430036119) (lf 738667311078342668) (lf 14430036119) (lf 14430036119)) (node (lf 16712114409) (lf 6936642379230459625480) (lf 16712114409) (lf 16712114409))) (node (node (lf 18143888187405) (lf 136347495456808) (lf 9003056054142271029322) (lf 18143888187405)) (node (lf 35738222026781) (lf 786472) (lf 35738222026781) (lf 35738222026781)) (node (lf 778327) (lf 990873288258060308) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 7453376393276635529224) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 1204359) (lf 1157563659344281792) (lf 7748299120674179547148) (lf 1204359)) (node (lf 103914386137229) (lf 138549404860460) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091037) (lf 12214255660) (lf 16980091037) (lf 16980091037)) (node (lf 1925351) (lf 936838888822538276) (lf 1925351) (lf 1925351))) (node (node (lf 83572548509830) (lf 3506487) (lf 114359142055956) (lf 83572548509830)) (node (lf 125355399856260) (lf 1080983770423492698) (lf 125355399856260) (lf 125355399856260)) (node (lf 1053962173196812426) (lf 119859250413626) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255266859) (lf 860290894866645042) (lf 8255266859) (lf 8255266859))) (node (node (lf 114908697043081) (lf 3211625) (lf 9003001990056021557284) (lf 114908697043081)) (node (lf 1466419) (lf 7084333434206809341976) (lf 1466419) (lf 1466419)) (node (lf 133605092909203) (lf 630578720997998600) (lf 133605092909203) (lf 133605092909203)) (node (lf 2007157) (lf 945864779774967878) (lf 2007157) (lf 2007157))) (node (node (lf 14429642887) (lf 13087473688) (lf 114362497499206) (lf 14429642887)) (node (lf 66524279136297) (lf 9298140883638609985564) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003542139091) (lf 1004411577950584844) (lf 138003542139091) (lf 138003542139091)) (node (lf 9298289549712696230074) (lf 9002749773083725561864) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 4630618117) (lf 3440913) (lf 8560036924712169029644) (lf 4630618117)) (node (lf 86441664369572614215221262) (lf 1080971125167358006) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11806492703664705568800) (lf 14227767340) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852564517) (lf 1004413778718703654) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624369291) (lf 3522881) (lf 8117513229723985657876) (lf 13624369291)) (node (lf 1035923583015338118) (lf 954842291477217296) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100949364644900102929432590) (lf 9150539929242110165056) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16913400042) (lf 1099000916571226162) (lf 16913400042) (lf 16913400042))) (node (node (lf 10134659219) (lf 3449251) (lf 8560136018197622521894) (lf 10134659219)) (node (lf 16443187379) (lf 9298023787849274884120) (lf 16443187379) (lf 16443187379)) (node (lf 64327135043605) (lf 828737104602660872) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549845) (lf 945870277333106768) (lf 16980549845) (lf 16980549845))) (node (node (lf 10805780629) (lf 13087506460) (lf 7674692312553558081592) (lf 10805780629)) (node (lf 136902151184537) (lf 954858784151683112) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332555816989) (lf 1099000914021089292) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050813) (lf 7453250292487068925960) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 1006706695) (lf 3359007) (lf 8117396131735627300876) (lf 1006706695)) (node (lf 1318945) (lf 981890282822516800) (lf 1318945) (lf 1318945)) (node (lf 11953940565910645915652) (lf 9298023799943902789678) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274535) (lf 14966734898) (lf 7047274535) (lf 7047274535))) (node (node (lf 85771571798154) (lf 3408207) (lf 103365099356196) (lf 85771571798154)) (node (lf 58827831877675) (lf 119856431841296) (lf 58827831877675) (lf 58827831877675)) (node (lf 6510223439) (lf 14362083414) (lf 6510223439) (lf 6510223439)) (node (lf 16040911023) (lf 1099000916973879352) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182981046450943836164) (lf 1597475) (lf 120957688315946) (lf 10182981046450943836164)) (node (lf 16443023509) (lf 85768349745180) (lf 16443023509) (lf 16443023509)) (node (lf 134705007206597) (lf 1004418174752014344) (lf 134705007206597) (lf 134705007206597)) (node (lf 2039929) (lf 6124949611188743929864) (lf 2039929) (lf 2039929))) (node (node (lf 10537361547) (lf 105564055535656) (lf 9003056046445689634876) (lf 10537361547)) (node (lf 138001394393243) (lf 1116994970222805032) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733455517) (lf 1004410478975811604) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105595) (lf 9002812823478508863496) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13745036271623) (lf 3391789) (lf 9003056020057410568204) (lf 13745036271623)) (node (lf 12953329809) (lf 963883583041880142) (lf 12953329809) (lf 12953329809)) (node (lf 963883583311200390) (lf 8855301946572114755638) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13282196226605860044900) (lf 13959299135) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11745222791) (lf 3391835) (lf 8117450188125295378468) (lf 11745222791)) (node (lf 1433647) (lf 819738698689347608) (lf 1433647) (lf 1433647)) (node (lf 131955422773392) (lf 9298276025712291807322) (lf 131955422773392) (lf 131955422773392)) (node (lf 141303419314385) (lf 936856481008582724) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14295474325) (lf 981891930814890000) (lf 120958627840056) (lf 14295474325)) (node (lf 101717107859607) (lf 7822284264148849655836) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430150809) (lf 765688908842614796) (lf 14430150809) (lf 14430150809)) (node (lf 17249018041) (lf 7674512142180183867400) (lf 17249018041) (lf 17249018041))) (node (node (lf 51131384569877) (lf 102265520603180) (lf 8560280157574954451026) (lf 51131384569877)) (node (lf 68723570860061) (lf 954876376337989672) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827023) (lf 1004393987374891044) (lf 1827023) (lf 1827023)) (node (lf 8658067577) (lf 8560199052099731406856) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1335435) (lf 3260675) (lf 6125057699778824273932) (lf 1335435)) (node (lf 6936696433977169445004) (lf 13087653934) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 516155) (lf 1116992771199516716) (lf 516155) (lf 516155)) (node (lf 1990891) (lf 990882084351082532) (lf 1990891) (lf 1990891))) (node (node (lf 5033271307) (lf 3359035) (lf 134150351650836) (lf 5033271307)) (node (lf 56628540153895) (lf 136350381572192) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436432397) (lf 1135009369001033786) (lf 5436432397) (lf 5436432397)) (node (lf 1925323) (lf 1004410480989077554) (lf 1925323) (lf 1925323))) (node (node (lf 7674566190327676371080) (lf 3375473) (lf 8560054953404329705510) (lf 7674566190327676371080)) (node (lf 11289920813158002606098) (lf 100065759117336) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8929206032956583854226) (lf 1004384089891045384) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13724936103172250681428) (lf 1004423676470984774) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 13745439023113) (lf 1080971123154092056) (lf 120959835799626) (lf 13745439023113)) (node (lf 66524816023577) (lf 9298275991627431346204) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003407855819) (lf 936825694683004940) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329235005) (lf 6936723444023752441864) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 9463472261) (lf 3178773) (lf 103363488743436) (lf 9463472261)) (node (lf 1564833) (lf 12483584058) (lf 1564833) (lf 1564833)) (node (lf 1153027620231151776) (lf 16912449580) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15638241477) (lf 1044926379995160614) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740957888523) (lf 3260741) (lf 9003001981259928535060) (lf 24740957888523)) (node (lf 22542605918217) (lf 1134986279256391696) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405666967751) (lf 9298239982621621616704) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211051) (lf 891817741928415288) (lf 7584211051) (lf 7584211051))) (node (node (lf 12013723795) (lf 3219847) (lf 9002920926362240368678) (lf 12013723795)) (node (lf 12013838485) (lf 131951596797976) (lf 12013838485) (lf 12013838485)) (node (lf 14295916693) (lf 882810539452432392) (lf 14295916693) (lf 14295916693)) (node (lf 8121147447) (lf 1099000918584492112) (lf 8121147447) (lf 8121147447))) (node (node (lf 101715631349897) (lf 981891931620196380) (lf 8117450199120411656248) (lf 101715631349897)) (node (lf 33539064487963) (lf 864791188308672552) (lf 33539064487963) (lf 33539064487963)) (node (lf 68725718605853) (lf 1004393986301149204) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664395965) (lf 97865662087176) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4765048839) (lf 3490079) (lf 9002857861673805905932) (lf 4765048839)) (node (lf 6509830173) (lf 1116999922857476160) (lf 6509830173) (lf 6509830173)) (node (lf 1026937276495052932) (lf 7822347324439237607470) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577798375) (lf 12819333180) (lf 16577798375) (lf 16577798375))) (node (node (lf 1140973579) (lf 3162451) (lf 114360215797796) (lf 1140973579)) (node (lf 102816082649227) (lf 138548129792016) (lf 102816082649227) (lf 102816082649227)) (node (lf 53331750412305) (lf 16643981408) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577380161132323209296) (lf 891817742196850748) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 117108257235091) (lf 89619861667856) (lf 103366038880306) (lf 117108257235091)) (node (lf 1098979476094877844) (lf 85768349777948) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 9003002017000365523092) (lf 1098953083654234120) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872528070710259515448) (lf 7674476113383164837896) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14698111123) (lf 113262784528424) (lf 8117513256112264724548) (lf 14698111123)) (node (lf 138001260044443) (lf 105559559241768) (lf 138001260044443) (lf 138001260044443)) (node (lf 121510666338460) (lf 909832138022010900) (lf 121510666338460) (lf 121510666338460)) (node (lf 2105535) (lf 8560117987306438590472) (lf 2105535) (lf 2105535)))) (node (node (node (lf 79790579942186610048679940) (lf 3440943) (lf 8117306064141126238228) (lf 79790579942186610048679940)) (node (lf 352291) (lf 1080977173353726030) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 12214599734) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860044840) (lf 14094426194) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1187857) (lf 3375457) (lf 7674755351953225105444) (lf 1187857)) (node (lf 11142328850567594852390) (lf 954846689523728408) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 63227757748243) (lf 9298276037806919712880) (lf 63227757748243) (lf 63227757748243)) (node (lf 7852679219) (lf 1004418178778546244) (lf 7852679219) (lf 7852679219))) (node (node (lf 1677910023) (lf 1116999919636250640) (lf 108864268189756) (lf 1677910023)) (node (lf 135801968418967) (lf 113260167282716) (lf 135801968418967) (lf 135801968418967)) (node (lf 14363033752) (lf 860285394758287372) (lf 14363033752) (lf 14363033752)) (node (lf 8389615707) (lf 9002677715489687502856) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663781805736280084) (lf 1597484) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570745373) (lf 1117009263874179112) (lf 68723570745373) (lf 68723570745373)) (node (lf 106390194929471084095471648) (lf 1004400584444756004) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658034801) (lf 8117513223126915891208) (lf 8658034801) (lf 8658034801)))))))
set_option maxRecDepth 524288 in
private def p35769 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x262185c7f30616095223ec0710cda11f299fc2890f161e14197533d81ee03cc0134457888a115a99dc0130c26036a99cc61b00360ada99bc4290e9206341c351858bd620242fe5087a13646140f9904a8b8b0fbc2e24b1fa10e2c7c57d839117812c7e1cd8b1ea2731e242ec87c2a10f2cbc638839517b51476229851ca10b4214843853722714216297852b21094cd61fc85c58b8a4c22999c42b01de4932998c60d01b5477e29791dea65f078c07582548b2320042f7859109fa23d447b894d128a23fc47585fd0456158a996c63b0d194c2613593088b23074c3c184fd0b214cae13981c6a6531e2c1f146018bd6180222fc04508bd4c9e2fa857ca64b198c34652d58d961b243154b1d885206341c14935926e24d257ccb1d25aa2be41c98af6a5ab0e7c1cc8bbe963b0e841cb839d163926564ca8989073e27624cac3a1073a26527aecf5d25aa07dc0fc8f52a5ab3dec0f98f60a3f3198c3444f5d9ede3d740fa8fe098f3193496a4c2ba17e479c29691f896e7111401d815525ae115a28ec7150a392c1663c8b0496c330ac5bd8b7307da2d82844d089228a14b489e53239bea3d2c2968f0ca643465484f852d235914760a3851c94bf27c452f839b13454c262f588090bfa4a4c21a4c2ba61230c41f78c2aa63f186c00d82b887cb109c1f2531d8472090c0e34c7998f20e6c1c88bca98f32f8c1ca8c78964f090412781c688c301442304b05964e2c141c78b34a6374c2c136824304454c6609e851ea62f004c00d808ea62b4c3498853138bea1602988c06505714c3e2f985f50a314c3633586670fe50c7e140831ea61709b40e3530987e60fe4648530788a604f428e53058f160f92944c80d25114c0e407843ca603114c28e4b1f963e0e3c59752ff8caa017433e808525fb2464417c8fd105d4bee02081bb01294be61c4818d25ef065404a52f5889e198423c52f3850a198c15a52f1884a09d4209843c87cf109c1f352ef884e1e2c1f352ed83b20892975c6ab01720ba2189c42b06254ba6212827108714b9e318867ca5cb0c3c971c6d70da618aa970c27f013a0b7296fc63108ad476e25584a9093e476a96ec27f014e0b72460c8fd11814b6e09880390a5e49644218154908b23f442248e38c6e09ec47188df123a24f4433892905264b661d08720a5af230c423c8ab108d4b5602880da9fd33ffc803852b1fd14b4e30b86190f2d4b4630786110f2d486e336921aa59f18ec33192a4a59b1b0c21180e106014b2e20a92c9901e10fa963c7fd08654b162f5880509d217fa961c277087d4b06093883ea57f4a9440587f2910f113c2fb85f508f9049e49e88868243049c11e8120a57b18ac39386b0a577051c290436d88420db295cc82b11794ade32080daa51f107494752b58c824ace02480daa56302bc24952af83b6075c24952ad8bea1aec01381d504a94a7620e880525224a74955c8ad10fb253443e52a992024a9e4a28850a54b1e1c3c2862aa54709dc950c0ef02490a5e86f912b057e3f2a06dc283052d035e06b800d01b50ade14282b6a53f02bc24a521b850a486a220c42508814a76361829b0605133e2fb80fb099d4a6e0578496a5331e3428785aaa52f18ec34f86b4a52b17ac135928f0bfe4a4e45a89079212241a948c421071e4a3e1358436a51b011c91e8026a517109c3c992898d921fca943c5f3084e1e543f9422981de09dc08e4227844e08e411452858a6e04bc0ab52838c660a4a940c65b00be11b293fc29124fb020c93dc865105724fc415527980ba49de0ce8084a4eb1e2c3f95273859a0a42938c81b117549be35785e2a4db1f0435b526b8c26183423c526984f60bb414a526781a2080c1068254a4cb0f4c12a52638422498608a80d0904320844958722a4bf1d4c0cc8386a4bb1bc437587f2a4b714bc0988156a4b318dc14a525784be08dc2fe8857129a23fa92ac44b0dfa04c4283525382ae210e433876b923a210a3b1c7630ed61fca928c1830e7a06a43b0924f909a242449c524d8d9e0c4a925c42103021cfc1b78761249322444a6893281331e242d540978132002c04b52478d0e49163b392438eea1fca920c4510d5602e424a523f8f260f8a91ec139026e0952919c887127a24a2436d23310d9133e36c84cea47710ac18852398bee1b642695237831a0ea40e348cb8bee133a462c93d1195206e40d88c4a46b2314919c93d12291576226855c90e324f44385231831e0952917c82111c5245e32a846a903b207448b488d90422232463c81d118d2226226855308b521be437893f11111576324855c88bb113431f845c8abb157422f430d88560c32916c5532457113422f4931927a21b2445c44d08b921ce445893110e548a632b867ca44f0434912c9051073248c41c46bb8326065c01346b78d76183c35b5223832a0644013418983160624013443f884a10fa910c78903b616aa90fc0e10215487631d86f8a43701c415c5219880e09c421f4435883a10d290bc6c309c620142f682690bfe48564828827904e248437252138186040a908c285060a0b8a907c23b04860892906c1d703b6125a905c23d048a0892148c27b052148269038adb99ba139456d520789c61364661520580d201b412a520380961182900d201240600ac017900aa40748047b380351ea54806016803300723d528ffc26b0865) (ReplayFast.packedGroup 6 0x4229e5d3ad2793249c3724859a54e21629e3c1d30f060f2a9e2c2bf02054f0e0c68388a783019415b53bfa6ee17fa9dec663056d4eee3228458a773071404b53b78d9a03c437c921d26fa13429dac1db0b594ece36084b4a76319b423d411f848a047a9d7c8ab12914e26136816b04411f1e9c486e48dd307943ca85ac8dc71ba43e386e2a75b09749d353aba7424ea645a89070c014e9e4038434a74b20ec45a53a381de48ea9d0c80908694e7e9548200a73b03bc9c1539b901210d49ccd2930bfd4e5e31e868ca72b072c1005393815e03629c8c201255217fa9c7c7c508694e3621a8927916e249a9c5c39b085d4e269c28600909b213445a5387a5be024a9c2c90712494e0e367923aa7031b6491d537f8d8e0c0a9bec6610d194dee31f8458907b042c41e86e6a6f348bc45f53778f4a4dd64958900a6e74b149b8d22502154d1e16390e2a65f24ac3d25315916a241c8c252f9904a23fa972c2710881489e13484e5018e489c2ff52df80c2018c12a485f9046217a96dc63b0d114b3e13a8440a58f0424372883d907a249a95ec6cd09a14a5600a808ea52318d49a95289a1b218d487252858ff64a0e2e585fca4d314ac84952678d9e0c3a452c8a51215251e4a3884b0351214612f8850861710ac1855263808e499a92cc6432579485e2da921686230a1418845918e7a1642925c42925f1487e21592e4a4270a1498a51ff850a4d1a582c41d2529297e1cc924a932b096c90949558be64cba4a9c03125bd1e1e3c3928892a3265452f494f95f22c124a6c285259d251620e92c6928709ec96d4917888e245a49fc03924b124f631b9268926f09ec941492390124a42484c03f24c523f601d928486370a0418d428d84f60a3221bc41d086d0c06211830085b309fc16c42dd84fe0b7216dc27f05b5122e224848a91f7099c90f45ff8bd617fa233c44708cd11b6223846c86df10841b742ab84fa0aaa153c27d054d0aa613e82a88607108c18142ff88460bfa149c27b05250a3e13d828e852b09ec14a432185020c8218ec281063922e620e91fe886710742194431883a10c2217c41d085d1416225850488d3111c234446b888e11aa237c44708dd140622585008a13112c28445038896140a2c9c5ed0b2512d62f884b490b722e442d48b7917222da452c8b91149226645c8898910b22e4442483d917220f211bc909046d2156484885491a7242446948ab921223ea41dc90910752136484884c801322ac00448a9915622a2435c8ab10d520c64558830904723f4411483391fa20ca472c8fd11c92486491892091b3248c46c48819246220243cc92310f123b649b88ec925725144a148f7928a23da468c94511a122864a288a090ef251443b490f929a243a412c94d104923d64a688f491d3253447448d5929a235244fc94d113d22464a68890923b247449548a7923a229a44ec91d1139237649f88dc913724fc44d490d927a243240cc93d1031237e49e88de8fab25543ea494b929e1f52489c9530fa924464a887d4921f252c3ea460b921e182a486c90d0c152186489860a90bf2444305423790be08da42ec85d046d216e430823690af216c11b482590ae08da004c8250011208e4118008903f207c0044819903200229b7c04f0ab248aa1e4c41f07910f2e20f83ca8ac717bc2b145658bde159225bc5f1096d141e22585068bfb17ac2fe45f98bd617e22fdc5eb0bf54d062f99340a30b09ac8c25329884e4ca222fc44d08bd02662f98098a60710949815311850a4c42901c44d240511862268460a60b109c982531988a64c62978c3b125e14b1613492c4a51f202494752dd8d324b72957c451255d4ac622892b0a5771c5495d529b88a24a6a935c06724d54a7e228929ea503111c94052998be64a62926c42b24994db6025888aa45b18fc916523f884e48fa910c5d9244122260278888861f10ac187431588560c52269c5f709a50b8e14382e285cf0a1c17342e5850e0b929b5c4512405169e2f985a688b7113422d4459889a116224cc4510931124e22884928923114424844cd8bee1332265c5f7099513462fb84d0870b10a41c2438988520e221c5c42907151466229851887d3109c1f443e3884e0f8a1f0c42707c10ae614282b8856b0a1415a42bb850a0aea174c28705d1484605892108a43114c290451b88a6146a159c285056511ee227847a8ae717d42b9438388520e0a1c3c429070d48662139218865f0a2419742eb850e0baa23cc44f08f111d6227847488ef113c23b449588a2125224bc451092d147e229851e8877109421d443d884a10f221cc425087116be2f985ae8b5717cc2d545a98be616a22d6c5f30b594836228920c88fb113c23e5337875e4cda98fc64725654c3e229930ea5d70a1c97546298c524c7a965c2712595497e214925ea6d3012c22e455d809e15729b3c6cf0df14d96092925780d20ada428c5eb0bfa24044a28851083e072c92b820101ba02f408e5363834a4d86481884b926e212a188c2b30572199c188485990b208da9afc03b08ad4d760ab935ba5ae115a9acc13116e523c648488f0912724dc449535780d209529aac27302494d4e390935188ae4d3e460892ca11304bc5b95085a10a42229a6c271087d4d2e13a843ea6932114496534780d24cf415b53458cd6198c3bd53438d5a1abc315534183c6)) (q (ReplayFast.packedGroup 6 0xa42aa2c3c925b953ee09794faaa8710a4215800b056555064318869103221140608156aa7f2394434553d904621a2a38d4711986136c56c553b885210aca9cc66d00e20aeaa9bc039034653eaa9ac617002a0aeaa99c69f253554c60b48586aa5f12e492044678caa119aa96c595253554ae2b3952980ce11eaa93c64908b154963e0821d0831548e10e8427084a1efc20c550f83d2543aa8cc6492a3154862a5845aaa3f219c48e871caa3b06f41dc4b1783462c5aa8dc7090e7154662ab9202aa2f109c2149515828e1c5419755138d3e1ac2a88c63f29bd543e3cc8418aa1b18fc901522d809e48b2442c8850fa9542e2768124962f109c215842516562c5c1698b0caa13109c21594fcaa0f0144326922aaa0b30c41c88c1eaa07109c21593feaa031bfc0979501063e223c0938845125205541cf8720aa030e4c1c894fea5b31bfc0979501063e223c093884512524b640aa5501872a0e5ca7fc15526921c82a7ec0ad05c553ee0aa8843126d53e632a94f780ba11b2a7ac64908bd53ce01c815529e3210c14954ef8caa4b9aa76c567260d53ae2b394e98cc211eaa73c703026a1412a72c6490aa2117aa71c2950e42538648e8866a9bf011444554dd8dfe1c82a6dc63f08bd53663849318a9af10a421594d580ca0acaa69c4ed2579534644888aca79b099c9e653e1a7c20a42a67c287050a0c3a28bc5170ae51c3e389870ea99b1e043d254cb80720a32a64c64926d9531e35086b0a98b1cf40c18564a98709d421c54c1805e0b2431b94bf810a49ec14954bd83ca1e542d554bb81d603b4013549383ae0754a48c08d0116009a9d2d3a5086d50d613484df28691d063a0818706dd522e13b842501de524ca48948aa973172c10054b783061cf42b154b5862e1c5c1b054b38592438aa58c63908ad52be1d9881308815246a48949ca95b3f048bc82cd21a95246a4980ad29211b7e4818905126a24843b087cf0dbd52ae30094a32953226448554a7a446009c1928386a51b02b4143928ca94b13745c3539fa73e17f2a4ac3992929528e1cc81810e7e0dba52fc67514bd52860cc8572a92b0604a4a4145828a050412a549f8a1616125cbc5c70b9216d45cb5493a9262054a4ed48d0d6d526e26984eea933089497681d705d12e462e385c90b822e42a49c27701de08a4a49843f088210141d883a729320c4c03293110c2e0ba40068094a93303bc18386d3292f003400a8094a92b20049b0c26526c1524e91d830d0fb61b5c22083a7262152469568405291f1a84174548d88264b22a45d23b061a1f6c21f844108220e9ca44c311290f002c00a80d8a90b0ec40e3548383b2102c10f53f78ffa1dfc2dd93f6a903109c0ec8254a8ff07641f3547d8fae1e3c3c9921d0c5551ee36c80fb09a14f1e1778df8a743435c81f82ef229922861f682d3278d0f2e16983ed0f06074c9d083cb114222baa3cc0ad28ef1a8417348758d860fb416982f510ea21e443e88b3060208b49d3542b881e50aaa3ac26b274151ce44f83caa8e3135c2728ad299d733ac9038cf899d7138c26b8ceaa59b099c966880710fa22b421b491f81864082413c5d30ff2097c2719407104e4efa348c90f123d1a3e347860d0d2151be071825b09be51b6a039225021105be23d84d282bf057c0b7802690bb2174084546b807e034297cc5eb03064be430054618db25182a2ac6a905d107fea2a81fea8d30104048546783220e0a9bac5c304ca17f49ba87a2a8cb14842af53bf8ff64efaa31c45308a216a2a30c0fb0625517e26792eb2701514ea2981a8a8bb077c12a545b8fae1f6ca2cc5ad28af0914465545590aa228aa29c84b10ad4fae27487fb258a4fac413c9050f96209aa28c05b0cae217aa27c07d26e1513612285aca70303ec9c0544b903a22f29edd3db086d50862139420a893010496f8026a88f4dd42fe5445848a0492a21c04508b551061fc9436a87f212c4588436a87b01bc2b7866908f550ee9538200a73709ac9cd4fa59ffa3e3c1608fa483fb053c0fe543991ee2402a1bc4350402215445a543581c60422a19d3e108ad50c647488ff0c014b0e156832d004d4ab640a92c2911b033c956481f911a207aa00c1cb280150be0ea81d7004d50b60ee8254a8030fdca0052c984ee4b2242ec83910b9235e47b88d6923f247c372542b83b24bbaa14d04b20821284822542785a64532a12c74b0fe5508e24086c7096950863c783e50e1f1c3c3f9541f84e2507640a843ea8371b1c18054198cfa505e40e8864a82b1f6c1895413a82612b4252918aa8274644251919ea8231e4c1f3540f9032218c14a540d81c21b0c963540b83960fbc10053d587ee4f52a04c0e10211501e2e587fb0bfd50163f183e6a807072ca00c78107954ffe35082e4a7fb192491552318bea48c29fdc7fd27ed4fe640a86f8a7ef10d43d293f5925622ba9f9c16702b6009a9f8c5d70af94fbe16983caa7db24444768564a6c318049b081a8a7d720149bb92c4a7d3012c22d53cb900e4f2a369c30d06261b4c17448378352212c41b53e783964f9610092a7120217ea9f1c29327c321ac461483590fa20d29efc24b038d4f763c184810b254f6e42681a8a7b3488c1c444b781d212da9ebc7950b5d4f560e585cb04be240495380c504014f4e139811ca7a306341c353cf808e034a9e6c435274a) (q (ReplayFast.packedGroup 6 0x14a478087bb1a954ae6282815502ae15840ce81f71e021dbc2a685829dd700f477582929e9f007400780d49e93005406a4f1b801e00740694eeb9dd604ca783c2bf0525354e02d82bf297d245e6a98dc5122e3994a8b8f071e2b14b473f4f07826600f415e955a9a7f04a469f4939803a036248bce651aa6245c49c4ef1885210940e287790771226631d8898927337146bc89391d220cdc72c4939807a545c77882951cfe342449c4ef1aa12390c72c82ed0662397a49cc6fd0a5e04c4225813304fa106c431886910ce237c422891d0a0a141c92d81550e421c8c39e81830efe16fc0e682590fee1d84928893900b622ac11b88190142164a6a9ce65066a04cc01e8d53125e21ac1498eeb857a39626a9d5810c22187c37d83432a2e354c6d18db50a56358639187990d71354e19d958102760d0ca8b8d531ac23a4472f86fb0e461e7c0238e850432153c0dd817a9ac3011c2918d611e921494aba8f4e9ac3148c023852b0a6255d47a04d53866a0d0ca8b8d531d2214ac73f4d53807a556c09982bd057e34d248bd51702660b0432b8e65007a245c1a1958102761bec30f8611066a0cec49b886310d2219c4328931105e230448e881d1dd635846a9805b01060aa404292e70cf6139c13087ff2819358602381330cae1f9c3ef84570cf6148c36e81bb02f608643e186b09aa7354c6b095630a561c82775cda31b6a360c2958edf8eba1c8248bc9171b893afe01e81331d430b04a198936922f399401e8133058224dca8b89171cfd3a6e04192fd0cf536666ba95551b31393632a867a9c530194abe4e098e124c026ecc63d0aa248aa6acc13124b61c8c2df8506826738a4214842b25e604ca6a5c76f0e7134fe09884270852545c197870b1e9134ee95c84569a671a7c695c63b0de61ad268dc03108ae4ae40414d15807a556a44cc6f30d0d04ce71488990265343e29e930092370e641cf8c14913310a421582b3001610a4215933105691f56213842908560b94a9a82e28d7f20bcab24133aa8604cc259c4b30c6618c470444b39e0e18e4711413382663a2a147c89310ad04ce7148df90fbe1fb4099875709661dec321872f0d7e246c35f842908560a3c32782b48e33185c35846bf85960b34a6b8d34896738a4aa184b30eae10a421594d7056a193c35f828f059a1dcc6b0428f807a0a3a35fc42b1c5210a415a860d29ae550c7858d3f0e5e0b3448d44b38eae10a421594d7056a193c2598d3f059a5064aa844b3807a12cc147c29310ca207497341339c5237e413d828f1a96111401e84b30526218c43488651036049c41788c1103a34544a985230a6e14c42958d1b1a564b9c33d87590eb61c6448686bf02660174ab2846b08da020c26c848301c652dc25a869791b223ba099c38d1c5254ec20d8d0f2a0637647268335068e1a5c7508edf0faa0ef444c8321063a04cc1b74d2baa7619547354d1b807a1c5ca9d84290856346c327865505763afc6ec8f1b1e2a002c02a80172982545c0ce835b043605ea68dd2e70eba3afc02e956508da06742b085809a2b37e401e84b30526219440e84290856555c69680650576183430b8d1b0cf512ce01e844504f6109c214842b059a0acc15a94d72ab2555c00580150c1a185c69982eb0dfe34ac68a88631036243434c84b29a2b109c21582eb1a5624f414a8d3b05de1ae468a841701b1352eaa18e649a371b7435a428f9c5237e4214842b051e148c68d803d08ae230c4358293059a0ad4a6b860d0c2e358439b86b89a37550c7148f0b0c861cdc48d82cd29ae34fa48dce292a76550c77586551236219440e867b0dba1ada48dc42908560a4c017956d1a7d0a3e71495431bf2346c6a5891b10d60a4c147803d00723c2c6e9950306aa391c1768ed89a3710a4215842505960b3415a94d72ab234d46b0860d0c3234fc699834f07721ce468d819d0f7604bc6ac853316e5352e71495432a76352c77586550cf638a4aa18df91e16190c36e8f230e561eec3de8ed90d6a54ec775844704f61f9c2138247085210ac30b869f0d420aec77885ad1c8e015400b8065014e0bb428f832f1a7e0a3c77d8e9b005e218cab8c13510313c8e32187390c3e1ac26a5ce291bf254ec01e829310d2219c46088a708ae562479195031c9a55c46ec834306aa352c7508edf1e360ef417685cf0b9a100aab8c6430a5a14cc78a8f1b0e1255c2ac4c6550cf61b7471484290856561e15a95858c1a560e30b86b4ab03109c214813b065d55fe08b957d808206ec048524fa49e0692abdc6dd0cf555e62b081bd0b0532161c78c84aaef1a7c94f4d4b8c86352aabac1bb043205ea6a5c42908561eec6a58738aae7190cab8c7bb0e7155be37f891d0e4155b603282bb2ad7185c35c55698b2a1462ab3c537211153be01e94ef0525559602e8084aac735843ae8d34aac300e40d182c9297d557e384813d0a924c02aaed4170cf153be432881d29dd556ea198292aab3109c214842b0566005c1978d4b8c320ad26a2c05d0346021248bc52d286512cea9d842908560acc15a94d700aa005430b8d451a9612542598916aaaf54ec214842b0c9e195415d80651a895556213842b2aa71aac05c82eaaaa300bc49b55439c52550c21584290c1a0ad2aa7c00f2455553630b8494aa8738a4aa1888aaa9718cca0c8936aa9318dc1495547a4f6) (ReplayFast.packedGroup 6 0x3fbc25283c8801300a46af86370a463154028804518ae1a4c37e844b108e21ac92d8155127e0a4c0f781f505de02fc004817f0542182c48e922f0e461c84283877f0fee0e844a387a48543185c322804500160a844718d630d423ebc1b58f989ac73f746c98fb091c71bf429180450052002c47185050ac2119423d83c89abf0144022869f0e01315e13d827f0d423e0a380cf8d0c1312940c243c98a963fc216dc54b1f7106162a58f9281cf01143808ff900a23e5c13d804f1efe04c46af8d632776148c322802900220034226844b09f61a7c24b85891b9621c446f8507054a140c30486050df63f5c62a862b1fca368c6cc8fbd013a4b8416d881901ce37040c2900918ae21a4422815703de07ac11b88a30791372e9dd8045009e3dfc0988029107e148c6ef81568e0301149dd84a51b950f2638087030791377e0fa8dcb8a96401a6e0c6630cc23eac02f8ff29b330bbc7de86a11b3131561798c549b63055c28388df107d239623d8f72911f23944474dab85e60a526d1c6a11b2652f41744d99879a0ba26c9c7c11ae9361e0f9925a9b071e242d34d758d421ae26a5c6a10d6931b63a7862a98af18cc14a4c5583e6494c14a4c538d3e125260dc617056d032e355849680ef01dc0654bd78eee1fca48bc58708d620443f948a7838606d412a486f8bba076c2f3485f8bba179c429c1db0b5d11ae2c387470afd100e1669550878b195402e846a86d70dc415c43698caa19f216ec19d0afd0a9e473884702a90a8e3a994a0853f183c30684b908f2005424a40a3826a0c841538294800f35fc00383551b0d001e1a78bd7007a18e414a886310e2049c05180071aea24c40998d8306ce0af414f831f0c0e1bec38182ab1b46017ca768d92853f0a1c0998005026a0aac6d1864f0cae114c3848db10c7a1a84315400782660ef40038367069e360a14ec5952631001e18e831b0c12001c16e40a38a92156c6d18dab0e0604d42508321077a366204dcdf90966028c2918e65007a18e414e8361013635fc6b38d8717ae04bc14a886310d221ac093884502ae07dc1518dab0642150c3818da28137397c01e86391e0221a4422886310e221ac14f809b2a12370417683bd25ba377c3f382470a7a15342d5953281371cdc09384450a4610ac212812f02ae07dc2a6853d1e821c0c190831f077a0fdc1f78e530136315a14fc639007a372c74b8f0110d2211420181f710a50a7673280a31bf212cc14e835f0c7200f41b5829f2a4637b425083691bbd0a7e01e83c510d22114a848427084a0a7c20181e9122d214e2a68eb08807148c0ab81310a7a3ab21e2c6391dd50a7e097803d0a4604cc4318869024e237c4228157078a0d9c15e829f063d0f16291853d0a9a3b2c76785bd05490a7e381812f02660a7c18d87e7048e10a429e854d0b563d0472885bd05a6306a1b5c1331afe359c6c1812f06ce0af41498863024e0c7c381853d1b450a766bc8df91cca028c29184b31b8a0dac14e8eb1114e3ad425384a11d4e34cc752429d86923a4409781330dfe0a7416082bf1d163bc4696436b884e1094a9240a38146399216bc6370dfe0a4c18f82a7824e218a14fc29f10c60a4c3028603063e21bc153429f9262049c6a5429d807218dc14f82928147028c6fc84b31af20a746e285330a6e0b5c10e8e8485af109c21284190f7a3a4216ac25d286d0a7614e8efa853f109c212886910ce211448e81572a1e1c8a14ece550c7200f40998ea11b8a0fac14e84031d210a760978639007a1114099827d084e10ac37f836b127e0a4c629829d053e0a6c62a82d505ae217a1b5c6ff025e218c4348867024e211448e831f064223f40aa87230e420d9c1b583c504b2174c3fb82010ec224d442948a78c723afa201c4030266109c21288a718a60d9c1a487bd083208742508ece98a7109c214842b18da314c1698c18914f109c21287bd083208742508eb088070da47528ddf025e18e401e8133084e10943de8419069207a47628157057a53c21b4c7bd06d10a9609a82a4863318e401e8294854b1c0c28340a39cbe37e425980a31b1a35fc6b3803d0c7204bc5eb829510c621a4433886b024e2114453835906c20a9419086fb0ee6190cab987391b561e640fb8402854b04bc15181570a5a14cc6d18f0b1b550a8e1de8d75025e1114214842b084a07dc1fb83ef1b561eec63d8c570632026e099827d084e10ac15282a310c22064349809b05d52f5e17695031ae9028e6fc84b31cca0d641b08e5517ae028c6e243698c860b6634f86b8814700f431c8f0110ce229c431812710e204cc097853325720bb41de831b0642182437d82d905ba0be405186430ee61ce41c68799080607c41b487bb1a254ae6a8485330a5a4ae2960c7732ae54ae67288e531e17190c38487bb0ee61ce2780c29505da3bea5ebcbd71df754247214bd78266109c214842b077a31b462a829b17a5106e45b893a86d304cc20d8369053608dc45a8427084a2f3c5eb8803086d3b669a887229d73162c2834e47825e00ec0aa92c1063d374e330952a95ef068c57b4d4b854e181c18f49178e6e1062259c4b3122e37e269fc1a316e5245e98f8d788967545c099828b122e181431684b30c7218dc6c68efb1e160cdc19e83430e16542475c8ed91ba6391c15e80391a7e0bb4a65886310d2237c42292b90a46)))) (q (q (ReplayFast.packedGroup 6 0x68c32a86570c06181c2918d3f02aa3eac4228551125a3b7c78f4fef8c9e3b1a7eec24f0fd60e1c32a86570c9e2c9c75093111c693cc612787eb070e195c32a8e2f0c06193c338814b0a8e377c1658ec3033a06ec694802f052621a44178ec71c6a021402a82b89d8f17d42fb84749a5317d42fb8d4908fa34a2761c5f51d8615542bf4ec38ce21f742fa87eb1df538be2fa85f71d8611f471748498bea17dc4244e37926220a26fbc61f0c221ae26efc5f50bee37da67ecdc91946378c2f98cfd1ae254cc2ae8ddf1c2a38342508e209b5f02b41734d858ee636126c5c831119133f66e48cfd0aba39a267eccfd0eae37246f18e8f0be635f4a998d8b0596377c74485f32a661dcc2508ec69b1700f4319829310ca207433e8e371bbe128471e4d85837a361267eccfd1b9136162aa931299fb17d42aa857c99ef15746e44ca38a8e37223f2c2190be6153c2ef45478a8e1f9410c85f30bbe153c2a347e59bc635f22a3cde31b92151c98f8dae8a8f0d5c1a887e50fba1f0c67e84a11d1e1fac2f9834b0ef6328c6c88d8b1b6e36142a3879f0eba369c2c58cf69947191c35c86a119464fa44a3817701ad33f63d283511d1e1f943ee87eb0be63cc4771835706961f0c79a877b1d8e1e7c3ae8cfd0b6a33da725c53d11c5328e1a882490fca0f9c74787dd0fd6392c7828edd06ae0cfc1a58f0d0ef61f0c74f8ebd0f3e0ef43ae8ca29bc71e946f145438a86238a6f1cde31fba37227c1c2f31f053f762a78ddf1d693f562778ef89f7b1f042f14fbb89de3ca27dcc13506410aa632b805b058e0aa2708c63324e50a463198290912315144484df78cae19546fb847d1c213dce225852b12a53c461358809262a10da767c1bd1d9d3a9e2fa81c50b0922ae2a58dca8aaf17cc2ab8f731155378e7538de29b7f17d42fb86570caa36fc23e8ddc9d5b14ec7564ea79d4e3c447d9c5531d693c4674484ad1cd138de2fa85f70cae195471b847d1e213ec631882cd0cf93eae2fa85f70cae1954719847d1ddd3e6603280949e3f17d42fb8e4108fa3c9275ac7dd0fd63ad47804e3d8bea17dc32b86551c7a11f478f4ea79bc615747538f9909463c127ccc4a51d4d3e5e0dd857e9d4f3cc42568ef49be353d47538f009bc7378c2528df09f0718cc01a82949ef70b2c49b42a58b160a927bac5f30f76178a455d519048209242f9855d11553dce3df85dc9ecf1bf46b0925a9ebb045c2784f4180965482785c5f50a9615fa443c51b261e005c30c88869e0317d42bf4efb8ef616126cbc1e91b2d3bae37f87229d9f153c9894ecb87424942762c53f11213afe30782e89d6b06f4758c77b264d3ab628d930f0c22553a753cb271d4b1dcc9934ea18bea17dc32c4e978df21ac2410c821117d394e306956a9ca319149b64ded8c6a2dca472c5f311c9377e3dd85f30ab617726e5c241049217cc2ef8693043d37063228da38a9611622a3c547112136663df85e29b2f1e642f14d93926a1d826b9c5f50be621c26b1c5f50b0935869a487229abf4c7c1b14d0f81d2506a62bc8710abd2dfe322936e929324fc2ff494784a6090432294df12874db408e4941900a13a4962893fa70a1b9a472c7bb0bb922462fa85f31121238e384930e9157087c2ef4891827a146a438c453257521266cb847d1ae51e962f985f70e031a7c24846938be61f042ee465980ce11da305c79503ca0f9a304d4132851119680790950946424a16dc275076e1102150c071276107be2069304830b52945bf417f901a49d208fd44b0cf5039e0a28d0e817f08e408f4009a776039c00480bf00a201140278f6702621bf42918029001a06147c684970b12141c473884702fd061602880450c1105fe92d81f5030902fe07386fd2776148c014827b0c6e02fc0bf8c5503de0c5c15082ef127e218c434886710e2237c422891d0a0e496c391872103d607d43fb877f0f4a25244a088ab113e55142c942a183de00a405f80e72776148c0bf80090dfa19140258045009e003423282a1108a496c16d82e9079a152c7ae42a18c6e24b46b041ef805202fc07386372776148c0bf80090dfa1914022800d03de0bbc15084658c6e1bf40fa81570d7221143cc892d0e450a8629182a105b60ba41dd8321024e24a46b041ef805218dc2918c5504f61bf4022893f1286218c43488671262049c46f8845123a141c282925b0e461c842f6818303de07ac0fa877f0fee1cf41508321063e107c1cc925103522124448889f11d2209448787412806159417c865905820f2602f82a88543152c7ea417f808a013c7b540bf809e01140988f6a80134eec022804f0d3e00240988f75094a152c7bd4009a776039c34f86fd0a460114028804f0052002c0048f671eea09ec31b809f02fe218c05f417f8c2e1a4c22588df121a2064282856108ca239205fc29505de1a847b44009a7761a7c02280510e02039c31b93bb00120a0434986fd0a4600a4225817f127e250c431886910ce049c46f890d108a247418f850524b61c8c3908399017e07bc3fb865524a105fe17780450d423eb2004c523008a01440148c571abe18dc62a817f10d6002449f82ef0d423eca0bfcd5f0c6e01440228c570c2e1a4c37e85230c8a00a422588e7125e218428287210eae02fc32a84652a8224fc177868d0d423eea05fc00b0c2e158423d869f008a) (ReplayFast.packedGroup 6 0xe4c1c88b4499ef00e47b34ce78dfe0c7a572c80104ca50c4a5b493382623ae2474c131025e3aba471c03924a60a4a44bc5f71eb90a9615284619cd2154467b814b1be10a963388631054a238c6738933112e0b2c4748e071ae2378c01981f308c204c49ae48e98c6219c46518461007604c422b88bb1186049c4238ddf06823a644748d80912f24cc67388e3054a18c43388ae51946192c230803b0262351422b88c3108e225c69e88e91a312b9649988e3054a19c467e863108c200ec09884571186211c435829315c924ce67382a51b320d4c70a89331c420d4c6cc88e3054a18c4230803b0262115c461884710d60a4c6864e218bea37242aa8f969c2b19c467e8d45806234a431884611a763512499c6310ce234646928de3006624ca6ccc35319ce0b2c47182a50c6219c46b88de30066118409884571186211c686c1570be607a46cc8d0c9bbf04c43818b73072a0c7a673ce5d0692339a686cd7103ea3882673c8e31cba36146e4813108c20a9401d863108ae230c4238d7d11d2398a572cd7111d2381a499c4612ab523a60f9815691cb23a449942a5854a238e7258e82854b19c467e86730c6217cc230803b0262115c45d88c311be211c435815703d254cc7ba88e50526385471088e3054a0cf46ff48e59bfa0b2c7448e5d03ee0d2473148e39c4207dc703469399ce33c426f8ae48ce7192c95944618a461a4c4718d0d08c234a471586731dfe14a447246738a46238c01c86330bea14b46ab8ddf059a19cc3b988690b0220bc93c4e2b8a461a4c4718d0d0c6634a42fa8e2b0a5a3a8476682cb1c6538ae29186931a1a00e431984610bea3a8475e82cb052638ac432881d0c66159433e4ea18bea1dcc0e285808d2711847348d0d05161184291814b0bea17cc29b853326463d4422992bb0d2538ce71594ee8d271a4c1b04d0d88c219c47508ea30a46052c2fa85f31d4a38cc29b93231a1a3902719c5230bea17cc7198eff1a1b146c98780170c323432752c5230296093c2fa87eb0be63ab47198ea51dfd3ab6291814b049e17d43f585f30a6e4c8c7208ea588a64aec9878e35070e18649884ea39d4211842918d2911c63bfc70e86310076192c1a688971bbf3b340a58d57164e377a750c4610a4614b4294852f1e1a23964728f049bbf4c4c16781a30eae4bfa2abc64b112d1186322852308be148c69485f50be6118475192031d42377c6ab852f0aae35926efc14b2402148c6ef8e1d0a5e37c47134ddf8c660b346ef9565105621943394ddf859a18cc2918565033a0a4c432881d1bbe19f2751cea30a46052c6f88ea51ea214bc7a24ea58a6a14a47a54ea38a4617d42f98ea1aa9e146a71ec02d1a89118629184609c6b1f742fa87eb164e1dec2c048878bea17cc4434e2b8eae15f26efc757262534a62fa85f71cde11f47154d078c92480a478c2cd0c6654dc0029560912f010c06d48498a5e1c822b2c6550cae193c33888490aca3eac7638e3511e234a444b8dc91b0a3eca478c1c5008a3e6244bc6550cae225c78f85651f56341c32986510c06181c2fa85e90be600b44788ddf0ce6218c434886711be211448e8e3d1d5a38ea71ec1310a5e14140aa85070e421c8c0c1875b0efe4fb2478c6550cae225c78f864f0aca3eac7638e35109238f471d852f11e138f62fa85f30a76146c00b8d0d85720ea41d5858091e3195c32a88490aca3eac3278ec71a1a225c78f86031c5a23c42a58e3c9c5b07dc3cf8f6691e31594a838faa912f15947d588490aa23a92339c2cd0525159632a86571d8a159429185370a5a3c7c4718e3a8acb3b1432a865710920e3432986030c0e17d42fb86731e3e1dcc44b847d1d4234a42b283371c59225e762803b0c06212432a86570ce63c7c3b984571176049c1c686530c0e193c71a8ee1262234a42b283371d45159601d84571176237c09385f5025e2dcc18f819d033e0dbc2c088970a7a23c471d85650a093b861b283711d4604bc18f46739d8a00ec3398ddf0caa195c42486530ca2180c303864f0bea17dc9a9875b1dc211d471a4ee18076115c45f891d0e464d4c68385f50bd217dc23e8ee11222224c78c83331d453c6601d84571176049c097831f29462dca770c5f70bea11f43cd8d0d868a3b82683c5f50bee343423e8d068ce7180c30386729d8b195432b88490c06181c3388ca31b92377c7628d85007a38ec78f852b0ce74d4c22b867327c53b0ea7082929c5f20ac4204d4980720552424c6570caa38bc2fa8d491ae621246948ec3029600b45938e3b02623fc271dc5f50bee38ec23e8f189d873b0c6a483431b913b0e3388fdd1b923b0c0b88eb49fbb1f743f586710ef6212477dc5f502962c9c2c248498fba17d43f5867110923bec4248dbe9d630b2c1494dbf8bea1614496c7330afd21266a48d730caa3a8478c8fdd1b7e3fbc42481310cae38bc3018671033a05543b58845117e24b47f98f1f1d62115c7d54eb18aa23ac27f9c6030c0e3b7a758c7dd0fd653d47584fef8caa195c291852d0a5e3eaca7a8f1e9093212401c8dde9fbb06ec76148498cae19543388ca3006600ec4248fab1e6319349b64d498cae1954327824f0fd60e1c7988dbf1fde38d47ee802d262235227eec6570caa3fbc71a824f0fd60e1c32793111e623f746df86550cae38bc7f78ea3025e17d46948ff18afe)) (q (ReplayFast.packedGroup 6 0x5252a0dc40b0656506aa18c65d0d1549269249430ac4f05b406c56258f761ae2b11c15d038d57ae1d495ea928b09a426f8600883709741fe8945083657ea47bc5f124ea1e0c47b524f83021cfc92756218baa4a62ad3c7372b4d587e95980db00860482b0ec387070a065415b555b83c20b9a42bd55b10ad586e1258124ac331b34ae456178496048ab0ac239087d584e36487e307ca0f9c144832b05ce008496a5611831e15f2b07c6210db5583634d86b2ac170764205960986460f92b03c28505120e124a5c6a51b5d23de47b894aac0b19743435603805e49f470856018d361ad2affc3a728f9388636a8e208b1f163c25a55fd86560f92afdc7f70e361d7aafcc01300420362afbc1d903dd281e229844f140e0a8c4fa5505808e05ea48dc91b2a0938de71b9430abeb0a2422987150c5526364c5898d0c55283e5068a0f0c5557ce00580152be3082406c55ef87524f42af6c03f012957ae19393d0abd31cf43b055e78fb61fa439895e5876a1deaaf0c7fb2bc1578e0ed82209557097c55555e18b8e17e2aefc25f0bf6240406492a70b6d577605882e69993338426b8cc891af49d446b9278abb716bc121857298b3317426b8c589673135c59c55d98016005413780d8abaf135c6525447a88e5332a42c39f2909575629c85aeab8f1614ae38586aba736bc17380b1023957463fd9360ab9f04c447155cd8a7615caae5c3fd16bd572661c84d71869571e28582a2a6cb4f049b253b58bb24ed2561cac309ae2b1a927d24f0ebd57161e682e4ab871b342784c4189ca136c62055c190021802adfc0c516b556f6191925eab7706641c555b98822507aadbc3b1259d56d60c38562a97352e436955b380fa525271bce3726c556c6132826115714aa695485fcab5f0174a7c8d8b010556b6202832f06bd56ae1378e98ab53172c1fe94a0ab4f176c3e155a5838a1deaad1c4dd04ca24faad0c32303dd567e06485c92729567619181ef04860e2a1b6c18106d94e662b385aea72b097c1f99394917320249cc88b8ab372004accc2652955565e40285f8ab2b53c410487c2ab27534c12a55918caa552a97ec05d25fa3932ac7d23d033556361ec8254ab171cfc1cc8760927f201449f8600ab13050c12a549fa93e161aac0c65b08dd55d60f281dd0a3d55b62a588890a7642f409891f6aad706641c455638a76116a912c03d05253ed6017803d1f6904161348601244a04121e4c65b079108ae1d9947c835713bc09041a7835608ac0d3555b91260db2aacc47901ee0c32aabd53b00e21b6476355558ac21612aa8c5870b0a14e42b94be1879a0d7a5e4c06d05712c0e5818be107222f22a91c0ab2a45553e05780d4aa8b53c496f5543807e53c2aa0d4b3195954ee03882b6a9eb01b4a7a54b981e652e2436c657055221b433d54a39006098ca5154d3848a534c186553780de15bc23d4e37805a38daa9ac6d909dd549640082650c01548e10380d0aa1f06049b054fb801653c2a7ac377057153c6055820701b153be4498740a9db09e412a5295801a4a52a68cc3d073e30b2a51d4a329a210caa6cc56b04a9534e1e980b50da552fe1e982e89b2710cc6c988b0a90b098ca4254b9815a0c329b1d3630c0152ce1359484a8835104a52c24b023952868c292931171521640493a911714bf697e8082a8fb09dc220545d843a035aa25c1bb06c55106307860d0fe24f7408e8e9901de1b6aa1bc54d0b0d50c639f8760a85304c440c5423866a087a97ac06725e9506e0ec83e4a83312fc277540d81de0c32a05c7790d1d501e5d38bb107e22e92a01c0ef27db09bc09253e3815a03529eec239048a04729d8c3e728fe078406c4e3780b60aa471b8082a717045c01f80d4a6eb09bc10f536f89764a7a9afc6ff25214d760338478a693183c3069348a6af09bc08e5353825e339a9a4c307056e4cc600a82e69ecf1844306837106d6005c1974e4b8a5e3d9a051c703014534fe3188d3e81cf392c07353238fc651f297cc26525f14b0e14492c29dbf18bc76f40078966001a716c5291c59315601a8c54a62b00e4a7d530f8c6253ba978c25f2971484e3fd93749c67535c9094d4584be38ca2dbc5b71a894b8601c8292926714a449952bb8c624d7a0bfc42702fd361e0198d86a57309d4a42527981d2508a93ac1d327b949ce130938aa4a72054220522187f24eb2708c02f1c21145e3a58516a01314fca76500784be501a4a9c44512a522e640488b89ff3010c95b45478296151a2a4c54929b13fce07894d29fe3203c9784fef8be648827eec239048a048a7d9c01100264b527d5c04b272533de2978cf69f2f165424b40778892027c03b88189eeb019c97d4eb18c6200f47584f5d8c7a1dbc9924f518cba197c3f9436d8e7e0db27a2c0ad015248ea78cc1db0b553c1630d86130d0d3b86121823b04413b1e33284789d8b01ac12a4eb9a95a3abe16794b29d5b09bc07682549d4b0eac15a4d8d82660b0415e8ed2800f001c6c64ea382660afc6964ea1a61a0ae40c593569d3317dc07882549cc7098c0d24e5d850a113c33692a49c6716dc2fe4e2b8d5602e42ec84969c431b443154e1584be2024a204b0590122c12703c7f90dc937c638587389bbf02dc2ce84969b3302b41744d8184e62554a4885f328b90b6e40982da9a8b073469ec25f0401346612e940a9a1b) (q (ReplayFast.packedGroup 6 0x4fc911832e92570e2c1dc49218fc61f6c7d087370f8616c4b2f9533197a586ca22931f291a1af4b0094870c1a1914b4a825704e6248476390d1125633e41d582b919023e2a495c7e30fb61cdc9344921ac02183465e94870fc61af436c8ff728f211ecb2985751256246c68c89209fd71cbc2c34fa1a7d2586c34d931f291a1f8c3ed86bd0fd2580430687350f8616c49cc969504de09cca43963306c20d8c1b596972a5a59647f58fa0ad2f15cc2bf5695ac3651143f881251d3203bc36d5399a88a1fc43f1969304de521c2ef8ec708f6130c9cc5693ac3651140928e992c815a265f884d917cd580e7e590df234e3e94b459602ad0f1b6c35a565d8b0e15f40c785729f6f1cd4b2e4f8d99862e6c66c8f8d09023edab2ec72b25a9556e1f79688a42b161cb43857ca28332b45828cdca23f0ee419895ba9fef1b4494d96589f4b3fdc7d246e19956337c66e86e11709434661c8cab19ba2e149038fa387f24f2a370c25d0cea1b827c5cbef16a217247d04c819f1632047fb8cc589ae3312671cc391956337c5c288031f4532067c584e31fed2cfe5c38b3f19c6320412f88012429297e59e8c5d18fe337c66e829b0ffe297a864cbf317e22fbcb2e8afa9fd73e2c7fb92072c96556c66e4fa387f20b52578c1bd035e05a45784fa197b62fc45f384d90dca2494483918517dd3e367c682c7059a43027c6d0d1057e447a7c5cfa51fd63e841608f8d09363e2a7d0cfa309363e827fbcff7058e0b348644ff7a2160afc8a04feb9fd6126c7fb569180b649f2b47c63324fb00bc93e8292aceb0a24b3a568d807614dc948568b80ba016c89456858b0e09ccb0856718e2a59c2b26c25f2cfd53663f887ef0fd215fc2ef968529b2576a5b6d68b16ea30b41f98c8a95df2bbcb264b6396c62e1c5ad887516d95a2eb4583f907de308ab45cb5b07da2db2b44c1cb05a9364e12e8d92ad0f1fc491885992bb55846b0881c6ad0b090c2bf85df0b3215cab29c40d07cd57362c395cd0b09493e1cc924e8f8f201413287c6ac9b594cb2656838022007c06c5681ad0232ac5978cad2cbb20041329682ab4f09ac1318b3ca9a3481c66e50b7a9a22c3a856d0b70a5642b221bc807086d4f6e826875d209d1b9640386e4a7531cdc9c2c7c30a9e0d8a934c7e92aa21f0a65ec4170fc61f6cad34c918fc61f6c3f495512cba161a5bdd26921312cd631d86b48dc7565c9c286e291034ea4947413b827605ea1b7c18127b50bfe1b7888105fd24aeb428c31166a32f45bd8cb916c2324413284e312555a166559653100232b4b41c4e30f8d5a0659a8cbd19720994b3fc4e3295320143e3492b819224aa90ac36d295217f22fdd2150bf5589e1cf8393131d4ebe13593ab90124eaa490c803086e10d41cf93af15d9246e35e87e91242246aaadcc3b170e4cd46684cf98fb61fa4643c72f0ef51b8640386e1189f249c9d34b9b98ba0b4c64c4b83a652556c9824af1838e5914b134921916624846278cdf10122bc427186e495e317245cd491b95de2e0c1c6891b2c6e2d84a3a93a719f1246e5788c8728ea0fe448d8b12989f22d4483918519bd2e0e2178437100e313a450cb8316da2d8c4508b5aa75f0fe41f78b0a9a3322d442a8907100634642fe8c3901922e1268cc8030bfa2e1468c8c98989f2e6c1fc8c4e9a1b098c12e8aec993f1fc43f78cbb247a0d82577d65304c609745774b71993e0fc41fe8b70993f327c1f78b988a1b161c286858496d716ec9d74af196d60e445784cbb99760cba468c32f06c112c625888d11201229680388a52801321e6868c86acfb171c2ff40bb8486092c05d8188a99b1a8c25d8490a5e309a497853af8ffa0fc493a93af29994bc606292f0acf71204835567980be0aaab3bc54f0b0d57060bb8226a5071fdc94148958e560d82440c881112923de2dc88f6a7cf09a4ae0492b8b924f9a3d0c92b0f4159d665d8026ace7175c2c35671828e147ab37c169261558d6191963507c9364e39f83931b25560602f9580acdb00fc048407388e601caaa3d547010959ae008801f01a559a61fe962c9f731bfc7dc566794da135c53055db8fc61fa4aed4b3996722cf2b32c5db0b0d598e0a382a2a88f172ca23542383b2508c1f2560f8c861ac265dc7f10fde04fcac44433900610ca647c44f2c1d2de65bc8c8f07ee32eab30c13d02f5597e3f187db0baa597639b87c2acb70fc45b6560f88a2583cb2cc0f10999364e4018d92acaf03b4039527f805e49fab2accad19c60e7c59f565384d6097c1328aeaaca318f4b02564f8cca11d2a52c23b29491b6e30686da998f2ce426b839f198d586e11d961aac9b2cc412c8b78ac9732b42718caa8db7183c36d560f8c36583ab24c6a30929591e07884eeac8b1fc43f79643815602a412a5593838a110255ac4e509ae2ad2184c7f10fde0c1c1849592a4cb1fc43f794ab2bba4992b20c06b08f157c605595f0ac7f1a94173563d816a0952b11c1892c46009ab1dc33907d158e610180d8a88b08e4a225637864607bcb1ac243070d575eaeb8caaac271b2417282e7081a02d4b095633808e0364b18c01d02f558be3fb85c70bf958b61cf85c92941585e11d9616ac571e041fa9212ac53005423c539182fa0e2a978c5c927214aa62e592a925e152ae35282e49c6f0994ae08903126a20040c094ab1c6e) (ReplayFast.packedGroup 6 0xd1ca55912d239a54c45ae803d08ae230c45f886b123a0c64392915aa88351048c355a78c8e036aaa2c4ab095a46325aecb5d2125550682591a5095246428add15b05de413a5aed14f20820bbc0fa8b5caa6354c484f8531212554c629a85332329536686f91a7058244aaa20d0d7058244929f2c185038a4f92a19c8a12c963c44a6853e58b6e47060c281150fe21fbc01f809525be1f8c3ed91c12be61f0a8e0c185007e025408a87f10fde5512896d12d235e43848cc919105824c3a8a3c413255945063768120830b061437691c0968b0e745a250f387262f0a7d1c33307153e4e7c990f3059a0afc8a348a1914245047d18cab2b4e1b927d1c2650bf531de7d183b898eb199c15a4bbd98ea0e545984b3398ee0e5459945fb900a17ea5a5cbbd07de2d2a9d3cbdb17e60e4c5e0539997b62fcc1cf8afa8dcb1b9421b53599f8245e416391228cbb1974320868aa6934c245f75347985a2c1461c534197b62c145f752698c66017493e4fa3866e0e2a7abcf63058a3d5a757c273023a03bcae941859f42061467c8eaf197a54c4b424eaf830a3abc7d092691f023e8a944cbdf16ae0fe45d652698c8e58027d1c185226e1af48e084d524d23e1e5ed8ba907f22d42493c6e5274d061649392c903091b8e8648a5f167e52a4371825f0cea2e220c2c927071a06143f187db2c021cd43e185b10d7a0484a2084d504ae09bc7d14927830a104c20b83eb071a249cb004eaf9f4206143f187db0fd2199caab94a5268233e475796010e6a51043e182732aa13abe34d86b50d7a52347d08417030a048489a86672aae13541f592690f7a191c9448eaf1f0d4d060c2838d2c0251041379289830a4f74a4687e32692249cb298b6c92571af449549278242135435e944104ae09cc49546e5924e1b92612cc2f16ba0fbc612503185e60bb48185005a682314a7d3c5310a4a400a7c9cfa71f260b048024f879fa23e1c7c251cda042436425690e0a383061409051bd8a624a4289bc27708264c0a89ac6452c0143ce88a82c7219543ae0c4932aa1a30c6431c803d28653ea67d483b8a19b18d49ac50a7826218d42958b72a14b18d488c50a3a146429c29590a4a18f0e741cb8c14a18b0b247cd4fdf826214b45b94fc786c63ea61b883609f2b14ac9484f879f8e3f147e78fc10eba0b2c9874f81a18a3e747ca8f81058a3e1a7cecf9d05960af47d44f9d9f3a3f7a862d0c5059e0b0c16490cca18b425486282c721d5425616682bf226927664f889d3072627627f5c5c517493f8e33382b69f3b0b047ce4fd380624a427dbc53f2cc13e7e94486370c7246527c6cf8d0a6e14b48e64f8da38214bc8de4f7f8dfa1bfc7e94f799f1a3dc47bc852b1efd3e367c685370a5a400a7c6cfed0a5e3f9a7c4c2bf2d21343602385452cc131666868fcf18b23e12686cd0d268e430a686c2cd057e44ba675d4ad19333abc7e782cb1f09324e6499320992f425484d84a12125324e2978537231d24e6007893898b30b341608f9a97371bf43914af195e23f8c7c482c11f3d2bc657890f3058e431a578c2bf059a44da490d1231f820afc86a48a1967a2c14597489f83ca07ba2dbc7371fd506163f181850dda511436794792ca61a6c366929f0dd61b2c98f948d017a03fc49083eb0f82105c2d69487056e3b1c57895d72b9231645b18f8d28ea22d445688af10aa227c43b88a105ea16dc1698c9696c72f9c26b8bee95e33f2c86f91a71f4a5a2cb474921830a1bac37686af26da1f8ca2286cf28f2594c34d86cd253e1b2c98f948d01fe1fc4490826f2d264d945788b39a306460424d917c95e32bc4aeb95c907da324c26b8c9895e3437c8aa82ed2c05248636786cd0d965a0ca4395f916da0adc7638fb723123f0c86b9187224a18bcb4582bf24f9246e58f94ac830b3e84490869b081a366420b83eb263e523435e9601290e183448d84ef0db65a54a06827321a20ae4578964b2d122ce40c2962d073633ac1d594ac95e33f2c86f91a7059a49a248dcfa1124258043068417290e0fac98f948d017a1af436c80f1056e2d8c26a891b19f2579c1c68aef125724aca548d0d195524aeaa08cdc92371af4a468fa112420fac20b9601017a4c7c3de86d901e21834a4382b716c6135493481190c221034370891b017a1fc43f78af1273232ec1af838d036a52cc12a8b750392172412f93e492371af41f5841724d21b8449585852d0252cc0cc8af912352d8e20b840d07d6523435e961b2d2a4d5412b892b19f20e34a6c964b16c610bc4578877173617247884b9b98722e6c17a4ff79fee2fc2a6ccfa524d124ae3f494d9066224aaa6cc6bd0fd20e2458f94ad21914e66578938d875206349954d0d900e34349c686e4a4d32f6c5f893cb16a13e8632e8d198c761a2a671c5391f41320667c83b529b1248649084ef0db251e425f869b26de046408884d5263e523405e87e30fb61af435a87350f8616c46408d1919c633e4af3838d15de3e8e8a094a918722e147d18caaa42b45648c382ed21c53fdeb3f8bee99c71f8c3ed87350f8616c43f887ef0a9e14e41b1838d22823e840da82550392338c58286e3195e19d45ed4fa187723e2e15185849a3332043f187db0e6a1f0c68c95e729b1346690a85de99031f8c3ed87350f86185430986110fe21fbca1580cf019a0864104836104aa))))) (q (q (q (ReplayFast.packedGroup 6 0x4e969d2810a909b204ca3e4437909a10daa0cc4d50df14fb61d9843aa7cb0e7c94753c9882a4ab29d3c26f09da03c49d38122a76b09bc9ba87c104414e9e9d384ed01e23fcc36688cb101a1be4a9986612a563fba9d3c4ed01e24fb29c2c221017a026a044c8150d9a13b4078921d05b2232a043c0890002021a6b0c63511fa1bfc6b0536f881651fa64fc63f2455199e64f866705960b14861535f8cd21fca8fdcf510d0d075e15083130db2593a0b3c5250a6247ea0adc16702b610ac99e825503ae4fca9a8d4cf004e4cf40328312a3df47bc8fe858b23f522162f884230d8e22141815321831a071a421c0390526210c0a852f7a31a46942999096a39b186434349fd93fa27fc01351c18c32590284dd531232246c429b909aa2ef14cc8c747198c1a1c6264fd179193e43528adc47b00d6232a89ad191235614b484d50c98d4e12427fbc69d0d6522061358880854b0a947474431900e4f242184fa190221be20acc6390a5a04c4a79415382b2000c0a94d0d8cc21a2a146d53d05192526402825f12912f3e1f88b4c83f307d40fc909096470e6c1c78b2296f32d3c5f283f7179d2dc65b88b7899f320143fd8cbe99ef14dc8684cc799c232ac1fe8b84997b18dc67b43cb84d60f2a2c8c5b30b2132ee3769134991f08646864c838f16594a1b6c39906d912de36384b698e31d34af549518f1e506a495c78927691fbe3a9956a8dc719b4a9d45178d464dba0c9c1930a2d01de01580768dc34f0c12b4667a25e0af48714257a74e095c1cb839d18e10dbe333955684af320c1c78cae830b0614860845f06de095c67c8185063244dc3f887ef0fd21b84089811b0dc606cc0dd808b04aa3ecc4958143051231dc4a884530e2a360428f857710e131de25f8ec68dc71f8c3f787db0fd2525c395894f0b0e1614b1b956b033232f4333955727820c2c2b9850b03cd1b8622f836f04ae33e40c283190d3644dc3f486e103763ecc49586e30d961b34357935d2bea2546b2e87370abd1b8e12b8185226e117c1b786e1036609cc34d87f10dc63f740918e9901de5a1a371c257030a0c6489b845f06de1b840dd892b011602340d9827319f21fc43f787e9021e591412a96750dc6114c2278c8f2cba534c39b8c7692570d643de835e8dc71f8c3f787db0fd20a1471994a714e227741ce8a508dc3117c67c83190f321af43f488a1129e25442db85870b0a55ac92f8327197a31dc33393c106764d0c57783eb0db23fdc3719681198e1b8222fc6eb1f410dbe12b8185063224ac0dd8fb306de1e6486a9179207a423c65d91770c6600d40fa864529ca117c8bd853b1c9645d265dc1851256022c0dd827306de095c18c8c910226432465d512d895a45da65dc6ed0d361fa49e186b50c221cd41b1835f081a32ea864c6ed2a6a3f8a495c1852182061412b8cf9063244dc86484d50dda16dc2c38cbd18ee2bbc1f5892aa1930dbc12b8c909f671f043dd8362992345cc81e84a922d90dbe12b8cf9030a0c6489b87e9007e045408b90d522f20dbc0d9808b2c8a45e48b9831921aa324436686cf0da62d8c64fc2c1224532468b9917921aa324489182c114bd32468b987e30fde1f6c3f482851c663f8ca5386d9240e29ba1b7c075012a0194925912305822fcc57d8bdb1782200c131836e96870e6c1ce8b428dc746a48d3875d0dc5320625684a720a531de3f187db27091cae00780170129095e12b81850d9e1b4c8a387e90d5e0c64640872b0e5e3ecc0e28c7725ee0ee2640c185038a1f8c86482570d9e1abcb0986ed193e3f74b299617030a537c37586cb0d9a4d74369914719221d5c8968b6d190144b63f887ef26ea3ab497d4c91a192095c3768c9f2c2e1b2c0c286cd26ba3242864c2570d5e327c0c294df0d9a1f040e29497223d327e0c287f10fc61fbc3ed803f021e04548e081b12c8a0954aca80d89903461c8be90d728824c3c8bf4b3f894e12748c54a5f97e2138c5f748a18022006404a46e3a35246347cf909684af095c39a960084af061412b83198086569a12bc1850fc61f6c18c87c3225a16c40e294971f421a6c1c686bd0d6a183436d82572cbe125c37184d5291a2282371c7e30fb61f0c2a78361062e32f40c286d30b6207141c686bd2cb254a42ba8c81074e1b8c8648a5f09c62cfa640c6bd0fd22bbc1dc959d22b5095e0c287e30fb60c643e1912d0d361ad436d80f10c2a184c30881c5292e51dc3698fa127ca1fc43f7858707660eac12b811b283212ec64094231976327c1b082052891095e07887e30d7a3f74091965304ae09bc8adcff716da5102896c185038a1b643f187db06321f0ca4585b1071a1af4a194319830a0c64860c64529bd06a60d4884d085d2d7633284c326b91b4e0328fe28633104c0c281c5082e0fac1c68aef0632135449543198fd206140e284130da64f9434d86b50c1a4f048608757082e2bbc3e091cd1f421af4b0b83190aea54a48968ff72a8a2d7218ccfa10f82104c3f490c10eae1a6c35a86db0afe456c2b38318a2b71fa42b984c30c111b4e07787c1081a06140e2949727ca1b4c36c8065012a003488fcc530c11430688f8584a0d712848354cef8b7a172467750658a5e419280fd01f05e243027cfc635007614dc9a88724992700dc9af4b7b99262dec9904b5da09a0b0481943199f3e1e6420687c1082e) (ReplayFast.packedGroup 6 0x515a9ebc1e527ad54b62f885eb19861354081848b24c217aca9684cb089e29aca76552d82061e6468045138a263882a76c4cb1196159c23882450f1a16ba689d5db09951e363c687910c553406366960c94f71b34465448b94f6122c6808f4d1a26129c7844d139a02122c08194ed14f6122c68084ab1e9934069308a7b02063a4c2f48d13094e12ac68093691a161a7ca999631015e314ca99869f1a1611442f485eb1dfa149ca9680af2cd5363e31b85270f3e2e6a680c4510bd2363c680965e9a27498453d8451020617a468996052cbf222c00680110d3e314c6368496ac0b29ec930845102063a4c78184a91b5a1a7c0579533253e597c27d96052cd7157c0239674acbf54cc34f8a7b1a26498408185e91e8658c62b4859f24ba1ad2b02cd130bd217ac295952d950e31b2a76d36d1b65506e07884d0a6f3013c915529b8c6a4de253dca7b24c317bc2f58cd6a4871a7c6f4c0b7092d29ee53d8de18bda17ac66c4da58fd2130c2b94d698ade131412a4a7b9b4a040c34f8a7b0b361144921854f0bae17546f4941b1bc2340c2f484a91ad249742b6929b1fe659aa6f0ca7b1d26378431a9260a8373a4c9218de10a9e122c53d86351be6498601d93789bd3040c3584de1a486175c2ba85771b4a16742cd85950d3e1144245810309aa3d1ca0d8de10d0e58143308de89bc31144a0d8d110bd213546f080ff24c1506e2f594eca4c31b346f4941b0fe5378668886f11bc1490e7498a7b0b2a36242958e809b4b3a4c081848b0d3e29ec2cd859508a217c42f485eb092a4a7c00f84a91b6634046d2929b0a56497435885d519c9481e008802302f533a6006963094f729ec6748a7b0206122c2ca8da31a163c242cd869f08a217a42f5848f14d6481c228929b0d7615cc33084c324861a1a903cd0b020617a40088c6c99d317c42f5920719d129ee93085230b3a166c2ca869f0916040c74984591e123bf42978dd514f6342c22885e90bd61b3448b8579036e48c4262965d29db29ac94d4a7b9a1611442f885e90bd629ec94d925ca4c317c42f58cc31b12175434f81030d62040c228869f0916166c2ce8d890a963c242f58a6b2536342c2eb85750aee17a426a86cd24c21fcc6f480ff283720542b784c529d94a6e32f874b0c5549862cd8d890a96342c2458f090aea15dc34f8451020613543668de10fb24df46f4d41b2aa1378636685e90bd63d443f9874b0ada18ac7f989789b1317ac6674d558be217ac6614d058ace14e42ca8f970c3e146234cc04d01b5122e34c848a99db1a7c31546998d32148c9dd469982063a4c34c888b008a01449dd854b0a76356c70f8f43080654fcb4946998206222c749804b0d325a4c2558da511b714ec9dd469980a2012c08188db11ce21ac20184ab1add122e7338e93020612a4253849b1af639cc31785e908a21a7ca99929f0d6a1ae42458011005201240239379013631b434c952d1d0d1a662f785eb1e8637a42ea853719d9122e9c980af253e4e9c06a40a78be217b40538699091532762f785eb193a311c1fa8cf498db1ad435c86cd101a1e243f9874b18d92376021809491b7222c9b694df08b2345c004853b1aa9040e3228102906f019c04a44eb802e05ea081c1031ccd08ce023965e8207040c2538e86820712a4081929b1d2618b411984eb0a564de4b498029006200ec47088c708ce126c32386150c26183c2f48d051a4636e47078e1300ce0864057929f004e04dc93044eb820608cc30786471c3654b424d8e128467191c6b74103a5363a4c254849b0c5a00f49bc860f1b121adc36e88db2d36035c0f482191bc200f42f8822f046608d42f5853708ae230c45e884710d62374b4c9687080613ac41b8102ad3718b401e93790c22183c6d28d9b1f2e165400e85390a3d236e36e862d007a4de430885f10bd603fc27588db11ba206c45e846708ae14dcb4d862d007a4de4307969d1ce5362624d87c10c5a00f49bc86111ce65a7c6d28d890b2a15140658d691aee14dc17690d0ad3f18b401e93790c1e5a76a968e809bc33784a968de8ad3736946b490091b295a6629b8152ad2f1bfc18e45458a8a4c6214ec54505395a56097836719cd4de6295845726f25a4e2f685ef0dfa140294dc63b1d19498601f929b098a02bc2ce926104a95a3e0578026ad1702a405788ca88cf17c42f78466ad0f0b2c9705685a6f25a062f685ef0262140a234c05d08d159d60bb80d8acbf085c9c956538e060c7a45cc80f0875215e13588b8825704b4095812f10ad593e02180650125592e21487490fe53b2e130807d1d95032e05c80caac8313b4077924d2c2701c4b0956378d0a1a0c31556338e8e1deab16c011003e0352902d205057556fe06395beac2719b423c553d8d9e4934a9e830eac07185c307868ca9c718dca71540197a22cb603e8b2c83ff072c0ff9400a4a3098403e9250abe7005407995eb85724932386c7110e1a1fcaae9c74b0fe61c442b950f58a4e43d2acec52b221d56561ea9454aad7191444555578a824eeaa9ec0f305d154ee33182b8aa6b1de49be55318e0e1c143f9420184b60ffc0618200886b099c1fd8434a9a705840b9933ca99f099c1f68434a6ff03a49bf54ab8e8a1d0c315547f90260ecc972472790224d0c3a187270ef54e9613393a4a8930ed43475433875e4f0aa0dc24b09a1)) (q (ReplayFast.packedGroup 6 0x1a6c34e87f2ad775aec21f54158476092ca0a843ea7c318e49f056c58d9e5ac2a16c305285a523aac6c7d908814b8e971862b0d4248ea1bdc37b2b195b0e34d86a127455b06384851ea7c300f49f08456ad7f518492056bd885603cc05b8254823f195c08f56a99022131a659c6a12d51136e26d8cb2ad7708f418956b989b62fe2b5bc41125d15ad607880eb09295ace37f8320ad63203437c56af9e8a03626f8c6431be15ab60f6812d02ad5aae3ec87e90df15aa6a4782e501620c4a68ac6391a295a9e0778312ad4b03c436684ed11951a5e3508d98896b1cf40c184e10d82038c25a86970ac55a8e0c68bc88cfb1bfc33e535ba6b6054a560cba9158201f458755bb8ea656eab50c34d0682497a27fc05d0896206c40c84ff29f156feadf8ac0ad3f192c06d4c1b892e124c60d569d8d4e166c24b569b8d0a52aa249c0cb2702124ab4cc59d040a177ab47c2b925e601a491d554d853e12e4445800b001a553423c565f8c7e368a35fc6bf10d1594e2ca851ea8671d24a19428f83020a3c1b64d039026340aac9c2232a32087aa39c2752b2550962fa9424909f51cc427563d874e0ae2b18c6190c221a3247cc70f065d236630886b08b27032416a422d89021e0c0e992750b2623e411688d9096953fe37e813129fd0f3e1e7832e9b5718dc6d55627a29645741de916a9b6309bc111410d826231543028db0820f041c116810cabfb10840c0885aa87316d424085938bfe50e42c9476185860b1c3b0443b902a10eaac7c78f2bf94bc627292f0ab1309dca57552d902a51f2a2dc3a70871515e3188d1aa89b31d497986f8a87f0b8c058963ca18b0af415f8fc0a14743148914f8d9f1a428aa0bce530d19413e8ca904f095246a29fad6710545069e0d38263287d4e7e09a9652a72f1fa436983889adb1a7c24b4007800e35b292cd58f04a93a5e3118e96a14b1f842b94f198c624292344c61d0c2a1a22774c6230c2a1ac2761c6170c1e1a1a0c8c429032256246d2c749070d35a6a17821e99eb0d1c04d467b8cae19ea623c1bb01352e4e3b7939696e30ea49e14aa3871e0a6c89141f983f2403c0fb903e8cfb195c1b382c50cfa245449881270556001418f427f809a4ada04ec27f013a206254fc6f30d6d2a1e2fa85f703c525e6056938a8fa318dc7618b9a8f9b04c429786fd0a0d1cb631982cd1c22505c1b446d78dc603ecb0945e988561b5c3f944c7a5aa1be2219c25f273d078e330847483bf078c0ef418f807e5a3a081cd550206063c3b68de1098e1f6c3eb87d90e2e1f3411787c90bd61354396853d0a9a17a4a5e85ab1e3211442468243048a190c3d8960f102a2dc43e885772cbe18ac1428289153e296455189c10716589c2e984328fa317ac0c7881516e217bc5c98c4719e91cb6081818f0eda131c396880d0f47190c39c472d8206063c3b684c70e5a1ecc4bc472d9bc2063c08184d528b6190c3d89512899309dc21c44338f464fd421944c78bd613240c787d702061c242638f190e5a187c3b687b12c1e20543e885eb0b0e31c46678b8519c231fc66f841b19551cb63968102898f040c2a685ef0bd6131c66b45e9899654b446544c7831e040c38487db0fae1f642f484d5150e54b4465859d0f661f7c3b684c70bcd2a1e28984d0898f35a41368586831f17ac0c78103098e153466744c78bd6131c264c5ed19b1131e93084d5098e515c2b3944c898f49845438245098e13243f085690b552a1e246926102061354b2f8a870e0e1e246d28e978c2a1ae26d2cced02052a1e2f4810324c2369426a965f031e17ac6768e97150d369638485ab0486091c6d295309d2f49842f484d50a1616ac12182471b4a1fcc2b684d09b5b1e34315848d0b59311e62385d31dd1311e0f487990bde17ac62384190112174c06480d71b59106e1c9841a9a231c1c3848f189a17190c35c479583ca1e541f24d03876e09d421e418f831e4982247c6612a51063e2f585ed19b2063c24784c90ad2123c0c784c90e8e1f8412885e9020654c412285232ae616aa264c251049617a426a87f30992113c23885eb14d658c43c644c98ae6167c265448f8fd2063c12584c90ae6040c384845301e2123a4bcd6310e71123e36685eb2c62388454d84e712f1063e6f084d52cbe063c24784cd1a0613420c7c4d52cbe148c0818587031e342c24784cd09a236943848cec891f040c6f0848f09aa159c2b68d1109861eeca2b4d118f12040c2f487f30f76091c2d54d0b8bd629aa680cab909ce301a247cde109aa597c0818d01091a123c3b78d030c863a5a681c48d08a2040c2f586cd14d64962247c1030a46549c2c396991bc2340424784510a46040c2f484d509a2159c23986430e72189c3839531048e344468585ab0a5a179c9f98d02ad331b347914d0189aa232cb188d00acd718f439c565f8daa11c42684ced88a2190c67656318c86040a0efc1df004d54b612284c50b5d53b6a6f81209a27104c21f41038bda17ac0818cd898db132c26687e90a27092c2b9448b848a16ba081cd55091631b46898453020617ac9308a6b0a25344e2f785eb09aa132c2b38cd698db54b46aa848b020617ac26a92611a26113c63688cb29da091455196058f1216ba636cd550916498426a8d13089e040c2f485eb0fe21b445358c6ca89b132c26687e32899515e2d385a90fc6) (q (ReplayFast.packedGroup 6 0x113c229873d0e7e101a20ec41d084620f24e9c32306b9273e227845314620a8c53b4975889e114c4ba49c78e7e0db4b59875e934f18bc72549a3889e114c50c82a31449267e54782a314651e863d08900933b4b2c5284999889e114426a84dd2cb229824c8c49b22e10c8638183209313113c22884ef09f2201e07884d28dcf201c3734981a7ae177a4bfc2f321a10b5606182d492e709243f948738c7248921c2c74907090c8609a83bd064221cc96e45098bde17b4284494984f600d404f940e92830b6c52849258ff64aa246bc185274520f60858a1e8cb7196cb3c47f986a60d5c11344218842108c50c47f58d8659fa2c6c18509a510fe2da88d68873144c26943ad88a2114cb02436b889e1144b7d4271875a25241e6843884a70ba49ce410b8216522c528410b94a24c0c12987f506ca0dacb81801b0c3609c408595b91372272c4e184df0ff60ae44d3924d087e08f44c283b124a510fe03e83952a1d042e1b2827106d616c4b81843f021626e44e589c70ff220f44d3410b86d616c4208947f030209840ce842106ca5c0c00d861b089e114422992e9269a5bc41c687d90fae1f6c15c8853282a0c4c2b980dd24a217acb8785ff11fe241446a88251072042c4f695b31549042e08589df13ca279c4f893b30b1a2b92085c26100fa042a21fc27106d616c4b81843f28fe26044cc899f13461b044ce8941131110fe4c289cb138e0ec413a843913860fac9f542719fe210fc9658271130910fe209880f0036186c21f823d2bd509c61b585b12e06104c4078271087d1fd61298a5126060dac2d889250fea203c20989732e060e9c4c8827108791fd6b81844f08a625fc15183a71322273c4e389ed152651fc972807d03062a943fa83a1153a5c3c9b049cfae06273c4e989b914ee277ca3f8ecb1501274e4e7883d2d6e269a41ec4e101c6098403e810b107a20e448285fe939f1fd43fc92e5139520f641e89b728fe2a82138c26104e226e44d389c3138e038c03e970f26e526461d380210c421b3c21d9253080a08f4b85497f84c25c0c4d88a31147609c4a3f841114721fdc4e9807d107a507451b483d81c61384360867510792496528825312fe24944d88991130310441d892e8928319d44a0497fa5963fc44c2492594a20e9c129930306d616c4b81897f130a26e44e5827524a6271c27086c11c0e249448392c5138525fea2d8a5092fb0de415c4973a59626c2129c2532ddd252613a83ad031a56341c3440988a2114c52093d714d1094e0f48a5126060dac010801301a210240618ff1262e094c4ce89eb00fa3d62129d70306d607a4129970f0b6222e499d880f04b6006c30d931708260ecc1d3843f1e0a0ae411e831318b21af42fd89ec88130dac0f482532e06186c31086130c4a283c407825b0b62104c9a5970f0c4a184c310861b1406284c4c689cf01c6513c9624253804218841299253087608f420482e92705094e40780210c4211442298949087e10243d782e904a6122c9c149498d9e10ac11e82412e1a49343f983790c5107f612d8a7d1496267454485f101c6107c0e5894910b207f24a4c44f08a606040c18407946a0a8c548436b92f625244be881500360084310861b06d654f41749383047a58f4220436b929225f4203801b0c36114422993d712e624044bf941d087608f4926836b2c2a178a4bfc40712ba114c22893d712ee10244c087fb1a8925ce203895d129225f44b2897308a611449eb8977039a16c49538d3c92e7006c30d83eb07fe507421d8981047a58541b5924c9293101c4ae825f2e0625cc2d8880509ba17fc48092a7129225fc4098965272a25b4a1183eb27d9508e229845127ae25dc0e685b11a794e562d8939492eb25a41518974a72b03249ca49498b62101c4ae970312e6137436089610cea252290cc239087934f60648d3c880f5c0c4b985f10b620084009845108a609c4a2d8969084251fc4bf88010e7e48644be86c109ba5c4c47f890f0efa5c44429896d12ee101c3bf8981082a0354a115713900217e2b88c45108a61df43c1885312ed486640a92192e21516e138841128b55c4631086292a7922e620988b8ade35bc4550880515495bc63ff8801153949464f58aa1153a2674548867524a14c0e22684512de2182220ac271082a4c0ab87c4df09d229fa4dec9b1054626f2a37c0c328dd3b2e33a8ecaae1b008431087e30f165c2e174923a84a7009400d80210c42186ca9e82e903ce0ae49c1823d04a6092c220837906155c2622884531b055c1e36094a8ac2b203c204961526095c160bb855eae071b64227845101f6134ab80c2430476088ab7fc44f08a21b3426956fd85a620d2b7dc6cd0995518e0ed9462adf317342dc8a98adef184cb7ac6210d6920d6a1a88351a1d48e607d9238ade709b40b48222ade3008400980d4addf184c31086b8addb0c8c6d256eb83aa058411156e9a43651825f0cbe106c55b9eade945eadcb09b4a4056e38dae48eaaf1c26d2bc55b863f9859f2db15b7e3da87ab0fe52f5e12a837b07be2f5c6d256dd8972314ab6dc81528e55b66386851eadaf1be4b6ac66126595b4e4068e52ada319a43a99528ad9f1eb47294433839617241f980c908655b3626e8be6971b16d42e485c117195b2e07884ed02454efe2e5825f277d1d1e33487472a515b262cb8796ad8f) (ReplayFast.packedGroup 6 0x35439f81cf01de48c453b441b94e2200421080250c4a184c226841b0e722a0c38d877f083e479a20dc12b148a3fc42068a51140628d44dc81d92de5101e53888010bf2240c49a81fd2dee04ac2408439148e101c51985b30b8226fc20d878b101a10343e187170ebe3fc41c98a50883729c421c88010bf2240c49a96f708422a6420d95fb14a20e34a9685928b8304ac52386130c421ae40ec840f2de516ce5198a71004a177c2ee899d07263c422c9ca71100217e4482883912ee282c06394348b232a542408a7c83fb00942c341d383a617340fe89ca8b1f1f843e144fd8b8216e454a41cd839a16f41fc859288430094532441f8b8e126c3d095e0880f113c22982a3004a15f21d6c261249d07f62d894632df1074e2e985cf151904aeb77812b08a63fbc0fe95f903a60eb41228239004a184c30d844f023a161c2be868d038a0a8c314822d8632199a0fec12b08a63fbc010801301b2074c09583ad048a08e4b8480250c4a11342278453023a161cb2e857d038a06ec3ec82a313c611044ec95731f19074e09597090b620eb40e484531fde107c53881d31386257440082690bfa139448588b7135a08b40fe8984845b17ac227845325f257f44de41fd90023fc452894cf1355074e09597090b620eb412283bb14e2009411681d310025bc4b7f81fc83a704ac1d6823903a629444078d1283fb25ec06281fc845b29c4116880313f908b67f88a5103a70fbc09597090b620eb40e481d312f610cc4b241d38c4a184c310861b25e2277a095ca71004a04ac0e98a85152a282c40084330b8226fc116897709ca09a41e58601144e242c08588b7299d08b62278ff3279229e452884d707da4e6a0e9c12b14da074c528914714da29c4012880103a6042c528822d0b22008400980d508264cec4f3933900420eec31082eb143e0b4c1e5896112ea0a6c88e9031203d0f2e272826927ce031c4828839281108b65028433259626ea0e9c0250b6a461447f88f524ea074cb81822d14460f2c502422d94e21644788930907260fb450341d394e2009453a8591139e0e4ca5083ed1405073e27e95b4825704ac5388025089e1144229822d039e074c5458a9d152e164454984f918d9074e11681cf2e06074c53687830bda5c0cb78841f14e2113c22885b509c617e4483840712261af427c84ca880f1cf439f89a3242e25d20e9c025150a2a5451389770b82138c36181d2845b5bc401284070216163c36084d9045a2a1454a89770b82074e13485fa82575bc4012812b039e10842d9810b03a608b45428a950b8a26fa2d9d6f10b1e1b041168a95137e10cc505458f953a2a5c51484b789ae10fa210c12b039e108425b86c10d8e28a225bc5f12de2107c5388025045a2a1454a8a97144e170426b959711fe241c43e843912264b2c52893090786343a21cc44f08a61cf439f899e8843042c09581cf080f5bc40e98a69045b101c2da84d70459101e20f8a71004a101c47b8a8883a71f2c3608a9d152e09ac26b81d32871073eb78841f14e2009453a8a7d14fe29e42f5859109c616cc3c189cf0bf21cfc48389130d8628840858393160904ae012844f08a628943f4965c820b48d41b4402594e204142bb802514cd041653680252dde113c22884530b0a0a8c2c7882509aa265c082812b01fe5a9425b412b89aa549448189351126242c132880d089e114c15188010bd61e642918a2f03020e64acc8a1304fa016c01684f106da562c1cc844f08a60a8c2fa84432e065bfc36684390842037412887f30e7657f43af812b0dfe18bc3918929024e20640e789c6820b5bbc0128a6d089e114c2c282a30b1e20944cb898909aa2004a4a88d512d213c4b7f80dd020a031c4fa48d594321354a4a8a332a4a23fc46a84512d4a28c42da848124f23fd44d185db12b2042a4c4c4d52a4a23fc47a88d51432006c009845100ea0244a4a96a5146628c42da927924ea268c515810b141e2566a4289f507f226c2412c44f0b0a11442298c6d2dde163cb3386dd054629b44008025143220944ac890311fe265c4b88a69145e298449a88d507321cfcad995992b16525493c875f0c5e21b2412c0ff096f265c25b95248b1f113c2298585054629b401296ef143211444c48c6d0b1e266407f8801143212dca9285f90b6a266a25bc8ff11aa240c49a8801132e28bc530818107321cfcacc958b292a284c3b0802d1c6e56bc25b458f900217ac904895912e223fc134899714de29a420e8a2f14c223540c0873f0d82038c412858f121d28de20987c28873113c22884530fc21f8c21c4959aa4a4f9c4ac4a1384ca4d8a4c4d6ef09f206144c44a0f8bb6103c507402594da0094b7789f112e24f9c482883904d228645348021002611444ff80d5018e502450f970309e259ec53049f189ca25c2012c44f08a2009426a89f0933326645374025804a29b24fecff114a10096aaa96ef14321134229873714263fc40b88a510abe16c453489b7004a006c010801313fa28d61fc95de944b113c2288806935b038c07089b92e0626b250cc5d52e11284e2ed844d08a61cdcb824a0f901a0084009878b03b21f0c2aa82271b6203524f8d6592ccd27b68a590d505de40f24f5c2652c5d10d63fd8435252625124f3c0250036008400989fc914b0b4c45249e5873a56a24efc2d5141d20f640a92e4880f)))) (q (q (ReplayFast.packedGroup 6 0x4b2442c89cc85fb220435e428f8bd626a412f8289050e3a5c99489f703961af421182830ebe0ef41e189fb1fe220944c58a15100210541c683a713e61cfc0d2828f05fa244220ace9705120a0c1ad841506b108de2f586bd08460a24142880928ea22d445682370e76243a312c2ff05120a1c74b93290d7a0b4c4d98283003e004431283f905da0bc451e948d01a24082312d6830c490bfe74b801f00220bfc48992c912c603444d48287018a40e2489c2ff05120a1c74b9329122627ea17fc289050e3a5c99482ff125a248c51e492d85120a1c74b9329003e004449480d110fa40e217fc28705fe0fcc8a64929a5923a5a17fc9291d2e1af449689c50d8625041f689b51fe2209489b83a7130627241c689a5135e0a6c0c0873f05fd2506143914c925b0a241438e9726524ab448989b492531af400f801101a2248c49489b51382256c41283cb139124a61f9862492470a241438e972652244e3af914c91f70a248af48f782063b92472c289050a0a1c88d83bd22411cee39d939091ab0e6c1c78169131d220614d89cc90ff08ec21e487d9366030c4b5485980320a0c14280112696435c892808f057e3f0a412d47f1049212e4c38b1d13a1209614482830766340c1ac835b0e66481a409cb1d070a26823d0c289050e1e4e8b283bd22a91e0e0b483588ebf1d7c4d483ef13ed1d7e1f683f913651cf6add85828e37284452d83ed14991b1e30a861d0d151af650e8677850a0a1c93386298c2a188c35a462585060a1c9d0462189c6186e2e4939a882b1cdc20a8ff1240d184e14482830bfb05c41af45f985120a1c20693288b8b20249d245c38fc21f64202921907c91706b5f940c834b1cfc0c0884b112624d40d2836d0ebe052ca5a45b38c723e222c9c663262116462b382a089ff00ec31a92d889fb0f941f086a91b5d1216078950a890757a447294c488db1d943b687f288a71bb437a953088a333842e98b84889f1b3c9cb444d8c7218c4871444385824c5221cc7450cdd10de0228092876f20443bc86f886070c0c59f919f09364642181d19b234a12848c642a580261e3c3c9963684bb3dfc7eb8703200507e60fc9086830f1b347d0412b84be097412d8ad0821b097412d896e821716bc2d487890bcd02460f9810c80f706643a9955080f30ee41a292ac804b18ec358402184c610dc73140138c26004c36e96f4803718d422b401394de01e44ee80210036061c30d82b90026113c51789711fe64ccc5308a1f01d21b1c14d830310fa22b44918a6c8027006c30d82b9004a004c0858a51145e25c450f82a5053602547cd40798026006c07f8093004202447e0802500f203fc0958a6c80f30ecc528402180f2008403c818714de01ec1da8024854b20441db947c80f3061c152807914de01ee012881128fa294400d861b05724ccc4ee8a2f1546287a03cc2a50036061c30d82b9004a113c3b9877914de27744cb8a2f266601ec03c8a1f053644a45379333143e113c7f98a61030e28bc14d8957089a10e4228913b0c5e110a228c187145e0a6c012875708a618d422182532285110e14d8091004a1d5c32a8677122a4dfc40d887f29de11b221cc0250eae110c226845108a644fc8a29149227a120c24286550c6219dc48a84ff1219061e01283ab030d1076459842e8837202444042a592e2277403e8996839f56541ad4187889e061c22982a30036004c04a81cf012200943ab844d08a645d48b68fc122f600c4129c6fd1f29073e4968024830f29bc012857b14da29940e78025075e06340c396ed0871073e012857b14ca114ca1993390d9e1d241d7818d053210a4048801b089a004c0e081bb01263e349ce80ef0ede0a945eb82528043061c0128a6d0af629944f3897104d227c49d583eb0042004c99a83ed136e29040b4826d03b2035410f418792820092095c97104ce27c440486010836241453088392e0623ec50f4091839e02441c680250036004c4cb8971012610744ee8a6d0af209a42f58a670af6299427e810b14a24ce450f88131a0650cc51781871fe24b942028a73136e27fc52085c3039604aa27ec0250122265c2bd8a65071a0e3c5179337031a0c8c21cd66f148217144db41cf839e0e3401289dd145e0e3c21c41cf839e00943a48091071a184c30d899714da4cdca19826b26725c0c1918a611482094c537868b09ba107c9d583f114e5094e010862104a5073e1c681ce81230e3404889dd0736073e0e78a50887321345284421ac6615fa20fc80b190d106e07184df26e22512204d0df261e4632203c0c305a640e21b5d0c5214502460ce801b0c26186c009809106d64ce499d89dd07360e5452884070d163162203c38d004a2044220823b03a628ba1b5c10b07362772100c7e30f8507f6496877a83a71d241c441cf909a0092095c0e110b20802012d6f7004a13541b59666804b108401281cf2dde04ac21081fd03a61144229919d08a214ac8d041fd825611443dd919e83a71134228918a82571084012812b039f16c427e970903a504ae09581cf0b1210220e7ca6d039e5bbcb7b96ff048a5c0c010862103fa0b9c64141fdadee113c7f99703025629c44b68a1b079627e20e7c1fd084204ac53880250b2220042fc890311da101c5228a790836177c2ee878b081e50ac13681d9084e0084310801305ce05a4b05821f1462) (ReplayFast.packedGroup 6 0x2dd241dd27509ae23d447f95e08b870e9c2e19635070e1f5c43f44e1876644da26fc4df09c233c2394d3652bb20ada2fcc5c710ad107639887290c55101e21288150e190c061c6952d129d0416a7c82cf02090a3e0d194fe821b04c4296850481c318e401e852b1db1034629d937a811f0cbc198860a80333a5c0688407046e1af400c8283050a0a1c00885f9082e26a44d982d32236433c14d82bf011e26ba068c407046e0fac141801f050a00440f484130bf2034408680e103960a3c4b589f710fa220c48f903310720af420e40e1880e1af400c8283050a0a1c00885f901c2258c4b582d32236433c4b382bf011f25a40478fac81c31e6411b84130bf20c0441d801f03d2004406884070d7a0a0c14280e1018a40849e2903291071af4070801f03d20044068840705060a144fb887d123e265415f90328603007c0f4801101a2101c11b83eb0d7a0a0c14288b511060384451891f01860c048198a3d057a10ba451c23707d625cc939842f071e25c2441c8b5114608dc1f586bd12c625bc4b5938f27dd0c0635e82d3046e0fac44188a306021f2c9f74973846e25cc4fd495f818651b2203ce97139a257c35e8237003e0a1c00885f9082e275406884071349259e35e895f0536259a425c289050a212a501c5c727352806123823f270901be0378ec493ff030c9e649fd901e1cdc51b49f9937608824fac40525591aae05c86ab05cd27ce0ec840f1b6127c61f693ae93cf09b498e821e8d831b0449349e381f2009a4efc41703b61764b7949dd87f24e6a4ecd4870239275e1368243043e274e06680cf0311274620589d2939f1b8c2679612800300040028154939704c428349c9808e02acb1c46818fd21f6c3bd428d84f60a3233fc6630d15180e34086030cfd1996332935e938f05dc6af95c08027004cb5449c580264b8a4e1c0132d35063e009818e9383004c6d6478d80261e320efc01303bd26fe0098d68898f004c26349bd80264d42446c013111926ee009942e8e4f004c39349b9802652aa4dbc01329a5056e009815a936b004c9ec49b1802658da4d6c01321d502ee00980ba9357004cb1149a3802638824d0c0131b01267e0099490933b004ca49499b802652ea4ccc013294d265e00993f282bf004c0af499380264a324c7c0132645263600992c29317004c8ff498980264d0a4c3c01325a92616009921e929b004c4a6498380264afa4bdc013254925de00992228313004c0c446bb80261aea013c013004d18ae009862a92eb0a0c1428c590cce07141418285114231624b9c413142d25c631386150c4618744f98969131925b6144828507560e124b4c289050a0ea458e41a984c606a24b2c3b9129e27b24b0c1331c460b14700495d8fc61be2492c24712e51a2612f86888dcf097c49242758d861b9a138c27504e112062408f9c8c4b01d475c4309861218924adc3ab2dd925667518df8879f050c1e74957806a36aa4a2c6391e3125063199686925b1544a934929901233e2491c0ad2b29244e0818de49223040c73d490f82063bda47dc1031aa123960818f3c91ab040c79d48ad820638e2440c1031d5121660818ec8904b040c72748138206385a3d0c1031b3d1e0e0818f268ebf040c79b473b82063c4a38dc01305ee1af499e46898ff6511a312c6a524c9171636095a281cf1c2407344818592425221fc5cf19dd108e1669268882b096494143c78722528a1dfc5c726110bf61b582fba18643541618f8485f3105c11bc6bd050e0bec17c94270c520bec11b8e9705fa4e9c506896304d21394a0f93ab13f50bf674b82370c46007c24a892b05f62804504848123010bee11b8289050e3a5c99482fb078e105417e83ed077e4e9c21f42fd88460bec11b8e97078e0bf452c93a709ae294a21fca4909ae290a211c92905f5105611b8e97078e283417d84e309ae28449d38a00878f0f1c36e8628878f0bec14482871d2e4ca41e3841525921c6a20ac2fb046e0a241438e972652007c31193a7279212544958a3f0d7a0fb452c8a53087e295a1e3c2fb046e0a241438e9726521af400f862313ee28449d38a0d14021254495843f14110f0607888ca877f29342718a4885fb296c2718a5885f70f1c17e83ed05f6273217ec2fd149d0bee17e83c70d7a0bec1df868914590efe3128289050a56ec1d482fb05fa29542f785c50d7a105407083c7084600640088993011e098403e818328a60a2414383c1077e3eba312c2fd05f617141e38289050e589a2e2c23705120a0c1c685c50f06264a2e2c38d05120a141ca83a1145a0e1452e42fb85120a1417d838d07360e74409838d046e0a2414188d506b10bee20a86bd01c20bec14182850c4a1cec2e280750ebe1bcc62c475f8f420f1a39dc4e508291a2614d88e48c4b0f1c1f68a0c882b0bf41e3896f07da258a1e3c289050e3a5c994896b050627dcb1680c7078740e4176902085f708dc74b92cb05f50bfe27380c7258d0bf674b92cb046d0bee17d82ff05fa275a17fc2fb05120a1c74b932905fa27541f689cc85fb006414182850022199c62c81c5011d0696a928399034a240a17dc2891d2e0a0c344872f0ef20d6a17cc289050e3a5c9948a3e851f28f40e589b4846f0bfc14482871d2e4ca435e82850c4a27dc4d48a0d0396097c14788fb224a0f1c17d82f905fa27cc11b89fb101e)) (q (ReplayFast.packedGroup 6 0x1e64283935a8a87151c0ce846100fe16ec74485430ede3a3c31881bb1b92287c7ef82490f4a369c2518f2c8a8f36fc3ab84610b763a242fa857f0a46153c29c85471bce37ac6fa855984921bf46b580372521151e230803b08c211544b3448980ca4ef2230ce6908c201fc2dd8e890fba17d43f5854b0afa15fca6d95a485bb1864308868a84a731fc14d8c5c8493225c03fcd3104a601fc1c685bb1d121224124965f16fe38d2124c48904a601fc12482c9005e151c4398869105e0b74780819d2aca283216ec07f04920b2468a85f30b763a2424485dd0f3217d4070853705ba21cc434882f0c7200bc2dd8e8912d2559471d8891110e37722a3c5f30b763a2424485dd0f32094c03f8249059200bc2fa8f0d114618dc149886910ce20bc48e871d0eae1d742c08e8f033a2a1cab28eee8913094c03f8249059216ec74485230a9e152c68a8dd71e1a068c244450783d21782244c07f049223d4a6040e18dfa0382129c2530b763a242ad814b00fe0e342dd8e89049e17d42f98cfd0f761dbc2f0966f0b01094e03f838d142109261248d2500fe0e342dd8e89049e090424482530296068c0e38f0b0eae38345128e8f0ede389c4b7968c84a712243ab82491a4a36ec50982531d1e1dbc9168e271c1a25bc2958fd2891309242dd8e890fd612247478a870a0e36ec448854f2cb9141e03f838d1df513d68538e1c89130924692807f071a16ec744824f0bea090412981c71b7616040d1854b1449094e12486710296378c3f28d7080ff09246fe807f04a616ec7448d31091213d42838a210a8e3a3c1668d150a46372a2a3c4f514421114017827b150e39bc02e93270a4652c445d8dc90b763a2429c85f30bee1c0473a8e83013e50a2283c07f1af913d601787570ef2151a244c07f04a616ec744848909ea378c6e48d911b0a156475a44f58ef228245108dd6891301fc0a58e690b7622ac744407f9a62286c2dd8e891e82092450e8e8f0aca23d403f8ef91c3200f416684031a2a552c43485230eae20bc93b931280ff09241298a1b128e287474788f50aca16ec7448f410bea01fc3f289a91b92289c13d8633080613d4431886910d6237c2bf84490b763a24291854d0a723c3477f88a30262141c43084891045289e2dd8e890be638343188a270a46153429c89531c4e387446188bf12de04c4423891d0e46365c0ab4a278b763a242fa85f30b0217743ab87730f323e7c71347e58b761f94744407f9d1e23d412982490bee06740de89a91b922894166840310d220bc03f80ff09e128962dd8e891c1a18c47ef8e1d0a8635cc7138a0f1bfd288e2918d14944316ec7678e88943f16ec7448fdf1e72150c6b98f3f141e3aaa50ece7d0bee1bcc27744f58c7223d4166927d01fe13d250dc9470b763a247a0849b1cd113d631c85f70aca0b342018865103a55ec27a4a178c723f7a509c5bb1d1238744488dba941b3c7c786863912d1282e017954a92cf17d42f98e9514161bfc37e896684a7090412782530296071c2dd8e890bea15fc2a68a1684a709247028d390b763a242fa8dd10a9e094c2be4969805e354a129c5bb1d1237444488ecd005e1d5c4b4876f245a3b5c1298ebc92d300bc2a3ce8f0aca0b34aa542498a8e092450689691426285e76b85bb1d1217d429c854f0b0a3b346e8854b0eae1bf4b468ebc941b25a429185470b763a24506854b0a72153c4d48a171d2a1d5c50d8dd71bd61bf49484a1b8eae39a431a828f1d0528666f38f3f1e72433477c4a179426358a506ca130bea16142a38d650b763a244b485391aae1bf42a5854f1352148c3ab8a0c942b1bfc1b3935324663b7a509c969049216ec744854f164d25a62dd8e890bea17cc50989690afd284e124824f0bea09040e3857e92d305a42ef45478a8e25a47474547849219c42a38a118482093c0e38dbe849328446518e8f069616ec74485f30bee1c041a2931f134e26a46be82491426148c29c8a1512a6230c4238a1709463b8a50bc1f302ae04c47414a158946353a509c34b263e16ec6e58e88934f0144a9042498482092410f8e8f135235f476e81f30b763a242f98dcb0bc6153429c87991e1a269c77f4a1194120d2c3bc8333069a358c0ce8dc91cd23a5472b8a0f8c6a559a506cd4325223592505ce6925223a52504c5bb1d12152c2fa87790af9281e017805b057e0212502c01d05d127ee2a685dc93ef16ec74485f31f79275600582b692d316ec744854d12d126ce03293250af602524d7c02f05921f424d4c9a9007600c468f49a99bae00b46a149a580764d6a4cac03529c525ce3bc951c92e318dc775496f8dfa1bfc70e8d731bfd259e4b38e5690af215c5c5496b873a321226fc4df19c925a63b7932692cf21c47414963807e03544b0c0150125251e2f985f7256239d248fc61f0c221ad22ddc7a50b7617dc48f849d09423f543d2891f0b7617dc27784a5093a39446d0491f8b7617dc48f8ef5094e3eea48fc5bb0bee13bc7948e5109563672311c6450d6916ee31185f70be616ec2488e7491eb016c02e8d288c471284252849d1cd217dc72888f51b4116ee30b861f0c4626242dd85f30b8e16d466d48ff80163d222ddc6170c46187c4c485f319b216ec67048f5928e13c2451c6fd0dfe3bfc6b98e9e9107147c38487850f8521fe2e38b0490fb36344b04857acb6) (q (ReplayFast.packedGroup 6 0x33f62b8858499f31eb43db831e8eef1da43bb831e99e3191cb6186b899df10ac0c48a1c99cb0614b064cdb847e09440924ca38fde1612643c8f50d71321620f86b698db09b410f4c5d806218c497e4c418d721e143154bd7823a09bc5b64b7f9022107459fc9b90ef52c9e06480c715592c760618b7495cb06bc0db8254958705844cd467d8eba18bc33e4aa591ea228c35c4aa1a7ba4dd254ec0b718a525f6335897c86fb0a6409985f706fa23d43154a998bc6179c3c695d4952f042c2ef4a7f8c8e29fa54ac1dd04a92a4e15c89bb12ee0952548c01713792a3e2b6831e951b1f843eb877a94f32a3453c8b74951b0fec1fc8b8a9517084c1048254948708dc07789c50d9e4e74a2285e10d2d2636077842b019e0764afb85f5131a284c35d8189148501b6056806d279d23e62b3847c8b271b3c7a2803f137a10ac11b869711f207744bb813f0b260f943eb86f88d0f1f942fb83608be718ec35086868acb5b1435c406d815a1594106806d0be5066e0cd82549513190cb124a878c86294c35c4a8584da48c24c1c6f10c761a84331862b0bee1bcc2c989830d1a0ba499b949694a71abc40684530f4e294a359c6450d711a1e359842b060e198c3438a8393721462540c7b10fc929feb6186b494fb012c06a4a7987fe32c253bc66b02fd29d6729935c94e7394c15d4a71856e19ac0bf8e5294df09dc0914a6d80b6195c74d4a6984e6048a196c03f00ca0cb2533d29514cb06cc0e08254865b36bc0568617065a0b8a247c6f1022a00fc97a848f0ade15b4b528e9911ea48349c94a239446161a530c69d08c12976ac1868694b710743404a598a8e0aea52bc7eb01a929563c585471311294e2a3862a865b08dc01382bb03ba0cb427e4a5193760952527cc41158529363d686fa9497437c82382f32305292611f825102452136426952d0d1d291e3c685a6948b079c12a4a43827e066a520c1d30712197c3434a3f8c6e4b8251ed04721be0bbc8aa4a3b902a56da51cd3c32866197c34645a38b46249251bc78d0b590a9621382a5063d28d621288150df528ce0f081dd004d28c63669430945f52346418b6c945b18eca894a2b8e1e521a24fd041231a127c8c54a299ca21914a76499784da022c4ce825501d6043c4cb8220944f08f49ef4a258852063412a4a21aa4a4a4c9f24a1f8c1659c250ec27301de0952246cbf115662fbca0d96cc891712343c8848b09a5286e1d4966e8b870c8c20285c285bf0b7c0f0940524752866379863b1a19285e37a9616942701b4034825494230914957920d0da213422ccc5992d8128361668d1493ef017416789f6941318bc91449f7834600b404249c787b209524d9c639211126a629b88fd25ae006a45ec01b117a2074973860725210dbe1b796e30dc5264e101825484a710ac21482530265263e4c78993217614c485549938a4a149c858498fa15a42fa4c1c6630b261bc44c7862b0e9a0c7a4b7c11b022606341d7933704aa26840c8837b133a02d40f34967902a109413b92ad2a5a03bc999896704aa53d430686170a8e1eb435c4967a73a4ab44a3c3d3016a523a383c0b504a91c1687291b3059a3f42203c739080e1c1438386ef0dee0c7a203d1cd0e71017e02f840680df017c037466580be1992229c05f08a511b602f846c922f017cb5e48f980be50b247ac05f2d8d23a602f96e09157017cb6c48a780be5b92451c05f2dbd0dee02f837a912f017c92c489180be4912443c05f114d218602f943e9047017c47c45e980be17a20c8c05f0321207e02f95d28fe7017c8fd415b80be056a3f5c05f2c851c3602f870c8fcb017ca9847dd80be48123d2c05f270d1e1e02f964a8ec7017c750470f80be3ab237dc05f1ea105fe02f817e8cb3017c48b45f780be1c3a2fac05f290117ce02f8992828b017c0a245e180be50822ddc05f25bd0c2e02f830a8acb017c931455980be1e1a2a3c05f2619150e02f8e328a33017c4c1450780be1d8a27ac05f24b912de02f928a88c3017c923444580be48f218fc05f0fe5095602f8254849f105c2ed8737138d09265f38bb517de2f4425b8bec8483017c037847883d7154ca83407f825a07ac0ab405f88c2017c24d87a51ce9017e230845500fe16ec74485f500be0c7c120857d0b0a06ec291854d0a72067450c424188c216ec74485f5049215f42c2854d0a720674283824f0482369c8538db6849f118476690a71dad090623080370a0e092403f85f50b0a06ec2be85230b763a242a68539033a13d41208e8f0c623f7c5b9935b11d207cc19c8ee6848301fc12485f50b0a06ec2be85230b763a242a68539033a13d4021824f04821fac32084448a0f01fc2fa858503763722222c68f1366111227ac4f508c2369c6b88a171ad513d66e484610a0e13d4713450788c200dc31c897f1fbe4d6c77381e913ed11161c4925304ad0c7e02f8ea700fd017e03f8547038a151c0ce875708c2115403f85bb1d12150c2bd81bb00be13ec18f852d143209246e5431f88c237d46f3852b0ab1017e03f85470fd61f742a181bb0af61dec0ce87570bee17d412785f30a0e35cc28d8519070e04a400e86fb0c3e164c24c8dc90bee17d403f865908c2111401d968d1e4a3cfc76b8eb71c823cd4124828106ce017c6db831f013e207a283c4610b763a242f98f4b1bd618d47cf803b0a6e) (ReplayFast.packedGroup 6 0x26e415242f985f2405c08a818f1ca202f4375863b0de63a0c6528d75203a0b6c703809b1121311e86f912b057a45ca17cd017022a063c72886830dd618ec37986ad1d06407462386ad031e394405e86830dd618ec10b809b05f22a0a623c0bd2d0626e46238518a03b00fc05e94972bda03642dd82170135405e3798a49031e400e375863b194a22420c7c18f1feb18eca0b4fa39f9a12747e4418f9f46063c10b86f3017a1bc47fa86f12a22026c526418f8de61bc40c78ff599b629320c7cfa30de65a0c49c94870f8254440c783029fe336bc4b24fd7a0824364177914e9f471bcc52486f11499381e10b8e0680f33e8c03c4fd5850639d203dc07b0b093ef653c81d91ddd29b61638a6c9c0f0cec7034f959f323e527ddc08b133a28cc20c4499816e077c24c4fb985ce3ed605a8a65292d0a3e016828e9f5f500c3944fad84ee4d927cec3a1073632ba7cad49712ee36ba7c4c0672bd93dfe35482e4968b1aa418f4b31968a2cc27a8c1212c063d2e17395dd14d2525a7a4cbdb275e2fba7a2cbdb08362fba0d4c1a9165e32acae88cb0835306a420d8b3c9e8331645ed8bef14062fd279fc76710220a1ca8482a511221aa46cc4f3d8bb62db279dcbdb17de27c45e84f398c92222a70cd5952be6386279bc3db0eed3cd639995269e5b1d4c0cc8389066656ea794cc9b19c227c46584f27885206643a9825507be0c7a4e3c4290332271c92f4f2597b62fbc5a88f1f8b922c12786c8151e1a4ab278cd1871f860b1c8924f13acde388a786c34528f93c2e19c8345070d3a6e06680cf040e3a6a782cc591e03095c5ed8bf50bf22fba77fcc5913b53b7686b91871f860b3476e4efba1ae461c1668fc29df3197c3aa4e7584e639d49954861a94a37fc9ab80ef10c126f605a82e905ce077436789bc85c713b4b2082e287cb3bbc66483e49def4ec47774ef58d2e1a84a3c80ad0d725abc4c6933285c70b9417186172c513bbe7778cb107ea322a777c3fb07da326a775d04d05e24562773d033208655549404ee585da3eb421191509dc7257495682370d2e51e41f296c51991317690a8c5d05da48547da91511f5a18cc97e4a239ca2584c8be80f109da4d545114c5d9f0a436c62e90d89dbb435c8c38fc322fe18cc01792fc999329e4194826f019e266c2fa4a55846e2db453c958f14a9164eaeb83fb19910cb62c9832c9db3390c1768df89d9f437c176915487874e841e182f305e2433a6c9d5031d9d32a635686af12f6372a652c7ad0d3a1ae241dcca5196232ac645883b19512e5e66f8c7f1b262e1252cc29902662964a7d87dc88a32e5c22843e9843a1f041f44e279bfe389a76bc80d030a1be2263c80d0d5e131a767ce43278e35e224fc49f0952126c8224ecd8a461962447c561232a45842b3888f231d3b2e8b391b1111e46aa764d1a922ca223c8d1486184de2182762c5f713613af62b684ca9d7334e49e84eb78c761ae275ad63b0831017e212805f0fca157a756c24d047e026c1a28ff9038d3aae34e87969d5302d4a5f4ea785d254f433195f29d47527c2b94ae38fca2b8a430c40b10c13a8611f824d038d0fa61f484189d3f02d41744e9b8312377274ac10f14c93a3e34182a50a321062744c69d11213a0eaa19444949b18ecb01868d149a1ae267dc8010fee33ea73ec56f09a5389e3de87c10f5a389a73dc0af09a539d60b689aa9cdf23d435a4e698c764b6c38c87b70f5a1fca731c9c91bb9395e0d181589ae30c8c20c44b7884e0c7c25b8d70911f3ee444794e69c9f0c944cd4a9583122a52698c10f022a00fc4ce80cd1a61392ea3b89472a0603ac12a4e41901a1d2c18f43e986620fa271dc49b20d938e60a28520911b03344464e198d52386271bd5150abd38d647a87969c6751f440786b69c4f35a418f4e238fd60362710c56d0b091d2e332847b0e96262270ed25f054138661ea82e49c2f1c349804e0d838606f41104e0787d21062702cd432d9e11e26ffc23f04a204724aec7d712b937f6037847a9beb284c1594deb9bba1fac0f34de784de08823eec5470fb9379629d95069bc7152c2f247b98f5e1ee26eec119022209526ebc63310853746356880d0d5e1eb46e5cd39063d37261d5841d0ef536fe215830f247601a46c64dbb80d20ae2548c015152136de03784769527033c5494daf871236b6198838a9b5710642f385e30a724f5a677cbdb29662fba35ec2f70d7a081c0678cee9b4f365c18f4da18e920eac20f4d9f90161e1a3b1c42b266609cc3b14d9d85ee1af4215831f062634e433582b89b2f1d4c2c24a178d9e0bdc35e842b01de09bc999825514260ae44bb8381019e285c18f4d918d9e0bdc35e842b102226e418f4bcd87222f326c6c5470571096e12f825b1571361618f85471a720ae26c0c27907720ddc12a4b6b8abe14340134ad796d62b5a6bec533131d35ce4c78537185535c63c7862a9523002c5484d6ba84a1d3c31544218842161a6b4c46b0abe15a42c24d658c8a35d241dc5c710752b8e386855e95c32b8426e8ae29ac701249f14d578afe202cb194d538a5a14dc8384d51828a4c026a7d015203a14ac80b47b98f720c7a6a2c21504f1350e33284789a7b191c6a54d398ea21d343154d3183120952353c6a7063d34a620e869d08d934963d687769a3f1d5418f4d1399660c3a687c6a10c55)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21865808bdf07222f1a3b1c17d003e394c0c783eb0c5a135408e80ed01de0adc62c8f488c5b05f4090449d97ba0e445e143e989561274253906087ab11140bd41a987ae10640ed92d0833716ec0cd417d831e0224408817d003e37dc74b80130c8a1be436693670c5905f603a801f011220440c784d509da4304089811b292e364c62983d511ea1ae4321877b071a0fac0d4817d0c1209541058daa87ab525c04488110fc21d242a1933328ee1da458f89ec803f007c1ea83e9031e02243de87630d5e1eb43568d910f82204466d96ab288a586c37c877b14563f8c2bd81bd18b228a484d8be887d3063c04487bd0ec609cc35787ad0d5a364440886ed1b3e296462c83e92bc91d8e40895a5022e5aaa1eac76307aa007c35780890f5a1ab46c88811031e0fac66d94452c361be451586cd1fc6381462c85ac8ec70f5400f80bd0d5e02243d686ad1b221ef4408818f0dda04647288d9f14b231641f4877b19ea0c7a1f4c9db13710f5624f801f87aa0fa43de80891022063c00f96ab2b49007e86087ad0f821abc3568089102213b43768d93063e007c4dc43d587aa0fa63d680892282367c35786ad1b2220440c78dff063e1d144dc82b51dfd0f5645986af0d5a1ef40448811031e1bb44508d931a4a2cfa124c41901770c8caf74089811228ec12480890176063c3b1886107d210a472982730fc21f5c9b383d516e10fa60448861031a10a43b182730176048443d8e9901760224124876310c20484abb8e51031a10a4729818f143a5aac394947907d24f0a430c08904e602ec2428860924748c46fe48618ec6063c4ae8763017651144308e51017a092449189ebaa06381c04d492390c21d8c1248e530176063c1f5961b14560ae462c8dac87d30fa418148618ec602ec09047638492022413980bb031e13543b18429031a21846ee887b939248da430d3d301de394c07682b718b221823b1c4d50492394c74b80890176063c49189eb0ec61f9c74d8ddd2d46095c43d49eb89aa092472980bb031e0fac4a3939d13d51d8e37a84d50492394c04480bb031e0fac3b189eb856a3c12491c4d50492022413980bb031e0fac6ff93d327ba03bc6fa8f048493022451d82491167063c76b48519006556a2d6cff3085f2d8c7a442498f5a1abc356880d0176063c1f586ed049210a418f8d39050a3164428424989da13543e087ad0d5a203404480bb031e10bcab58e51001600346c98eaf27ba3634629939d0b5a103462c824890f330142de8b56885f1eb43e0842f017a21e41c68417068e521c04d8d8d10f73164792487999d621861f58f48885f4f4cb5a860887ab0adc0058ea914250efe7f187292da61be2044c3bf0c8a329404480bb1ca245042148a290dea369a1dfc3bf01122054aff43bf877e022421480bb031e0fac62c8c99295a0ddc1ea8121288a3b5c05e8a2b1ca60adc7d7939d15de0b4417a887b10f2241c459842f195632c465789eb165d0f560c780bb077e3264a56808918b20ddc1bc842909da1bd4376831f0f5a3b249ce892307aa218420c4ec9994a1834b0982b7001600546298ec929e23772764d5510c110efe0c783eb077e0fac76b885189aa3d22208c7e50e71022605d818f1d923b3440a947d29160d2420889f5068e022413b8e53056a31644288e510c8a116435993dd194a1a7c29d85af04913b9e2e98b5690a3394c15a8c590b0e21442af949f049121461f585b115f62f045f98bf517de2f445a881810fee21421dfcbdb17ea0efc5f74ecd88263b2605d818f06030ee41804ea9a9e202fa180c30101fe3f04a56917921aa18cc01786dd0b0a1584ad7916f243629b48914e839c9618aa41bc045106d392e3a7866e9903109c1974a699902471c2549056911f1b3c36940bb8176045c0878e83111e29a405d810f022e3a0c447818f0df21f7c5324dad96c63c02534c7f114c9223e05d849f822e3a0c08a8a29203902ee05d86c90d9e1bb4b0b888f04e629a45148e4b2d6a127a447c0bb0dda1b3c3668a290c5b525cb1f9649093d0be6823918d095a469205dc0bb2c2e3f746c98a2905f209cc5348a1d2d9603ac7258c53093f127c51e43cd838a199a17cc0bb1452063c37c880d1ca63a5c9fc96172d5625746c9949705f218b432188fd06ca3e546d7802927823b349ce948f07760f346d682a10ac2223c75484571176049c82784a92d2e40ea754d52b1d9136b65148ff318a6259624f9047231a128c8cd48fd92ca4c441c0d33328ed0be672986b91aea5b0c9e08ff08177364c08982f901761854357808d2db607be7dd8a648177364c17c808d0236044c0f786b91d2e35d434f80bb04aa5b6c7dd41ef9b261bd4860811305f213b40458ca5063e1ab43e08d9d003e34e40f7401f803e447a0f7c2f90d5a07bcb6d8257038a27b20f7cea92b8a07bc17242f98236044c37a84ed1b26525c17c860d0c5a183c321926b11fa0e049ce858527821d4c0cc8dad19450e0675494772b2a09549998381063d23f6276949718a643041809311266651dc7eb858713da148c1a3833111f90be6276949718a6430437a8d93031e329418f82f90d7235d472996c30b0a3f5c2c3935d27821d4c2268523060227b41a38331069223f6232803b08ae22ec461881b108e3b9c25180c9234223f48b142f98f8218220c7c18f0de60be466d9002a02f) (ReplayFast.packedGroup 6 0x7744cf491ba5564dfa47ec7a70d7121ee099887b05860af469048b3944a02dc4cf4897a18e30c41c78c1e8ec7109c3b1487b826634d415f8e008cdf34e4337439d873a30c41cd8b12873b0e741d08b0c8e4f30c49848c4a8b672e9c57a83911745164e4ce8a6489371c9c3a2841e885f1b243658a5a87cb0a6415a83df8266151a1c0cc2d296630e2196d5bb0dc60a8a180c41b18590bb66168f111871004e009931f0632569c323961f05da0fac9568301009a2a8437a93dd1bfe00345178a5507010c061f593dd294a21ea176c0132b4e0034323961f09da314c98f8c7906020bb400995a700160c6498f94a5001a3f54323961f0dea1bcc026914118f20a0c1a9832d0d5a2cfc713432d8026191c18c8c792b4e002c98f8ca506720d4ca52800d1faa54b49ee804d005233c47298d75056e3ad41c181e9163e423c8b6917b13524572180c0132b4e0034323961f09da314c98f8c79068a0bb681f88b322f90b8e7ce8b2f073a2d02120cc8d07e62dda0e6d1dd23b6419a009c013046e0b8c12086ad0d5e0c04728832d039a1bcc375849b19b6123ca3c86610b263b3a0e6c32d0602090435786ad101a0b8c00992ad046e03fc17684ed0dda04640889577039a4e746cc8ef50f16002c6ce41cd8dda3944357880d046e51e490a8ed9039a31643718ee521b243741ef866b154a128487043df901a32a415a43bf823224e46f541cd97b62fbc1f68809039a2f42176c32d05c639441808241101a004ca22961b0df23b8c36682ed1d9d0cb61718e5104821abc356880d002608dc72f832d0de61bac24786610df62ce47f9878921910cb618080130dba03fc8c3842f07bd0c0612082e3022e0c04728832d1db23b3c1df83e50b273fcc176448f95064cb21dfcecf1ca2203437c86cd05db55dc176432d85c60c049ce8117007e09044068013091e1be44ae86d3065909061718013255a08dc12086f30b265114b0d849b28f20efc7778cc909f9126e378863b0de64ccc3318a42877f004c2c982e31ca245f412086f32306435c9ce849b1fe655dc1df449b9f8603fc37185b322490bb644b82ed21b2126c86e4897a29e126c8a9474b807e57b454a80268b27090424783011db21bac31d8e530d723a24996448f85c64da437980131cbe0f947f9957716710f9624782e2877f126c8c0424185c6004c9568237077e0904a819479015a03bc999842f07ca04647298a791f7a284c549442fa6660b8c00986dd01fe435c7e191871dba0b34b208a2310224d9a120c2e31ca20efc00992ad0dba03fc9ce921507be0f9427681191ca648541ef8ed9085e3ef415a824118b231721f2c2e3077e004c956823712ba5114b0d83e487bf435c7e18edd0c6600bc3718a6d22490efe18083bf05c6045c4ae803f00264ab477b43bf85c60c04009939d022e257401f832d00ca0efa196d14d28822ed416993b117a10c061718117022a004ca3c832d26650b8e00992ad0dba03fc1e183df0242450437982e31dba0c04659921117ad0c062c986af07be0484379801307861a847579141255a08dc0bf89b91a720c02171c59307be048437a91411b26004c1e182372c820b8ca3b817f0f1600543a5459387be4f74a528013255a21ec44b43df80260f0c3508d93046e0f7c40686af13060f7c357880d00260f0c3508d9313d61bb4089859300ca23f43c58d9d14e123f67da948e8b27004c1e18d9307be20344f581130d424ccc7dc43df80260f0c3508d93046e0f7c379863b13c10f7e00983c30d42364c11b85930dea1bb408d81130d72394c32188fd1f6a4ccc54882e926221d8c793808d0b0a1e1c1ef8a8d29ea095247ed5dd1f71164e0098a4b12364ab47ee83c313d620444ae8d931ca6164cb6580f12d4a09cc7da92eb2c1223f248dc01307861a846c98237112e2034357891b13071bcc4c1491b8026225c860917d101a40fc1e1891b13d71a849b38f4a93c31bc44c1c6eb13064ccc65990171ea1225e009903f07861a8435c864522fa225c525891b89da4904459c4a32301225e254903e90f708dc53c8eef04de4dd42fa8173158507be0f78bf48ec702545198a6483bf077c2d44729a1e23f8416691d28c5b0f6c9ff45ad9376225a24fc5b50b922d52217cfbd1dde0c8c27e41ef8b8e3b9a0e6d42b0c162d440e68bec83530f740a1832e800f001c04d418fa04a43bc25590f082fb077c6f4408992ea2782009c08900262044115401f97ca0e5463d40138112063c1f5817d0352004c2768117076a33ac21740138112007c6fb8e97031e004c04483b5035305f400f80891022063c1f581ef093e13b43768e510b5a06a4316877b063e190c652462d8e92246c21741a9803e05f424f8e510b5a1bb427681ef011220440c78769035116b605e82470fce27aa0d4ce5307d60c7c65281a91bba53d4316449f82fa063c044881126ce07bc00f8e5307d6336ca22961b0df21ca462c8a2b0d9a3b1c2d641ef893e05f60be801f1ca6063c1f5876309aa364c0f793d301da03bc15b8f4083df3a5c046811303dd1d8e090818f011205f400f8df71d2e0714009c8112d56004c321877a8c5b3164217417d82fa007c044818f0ec608ec137841912b618b426a887b163e52b4792487b8c5a135404487630476007c137841912b608fc0be91411ca6063c1c68f2518b23a949ce8e190eed)) (q (ReplayFast.packedGroup 6 0xbec07793d30d9e4e741b58e5314ee1a5a17dc22d053204cc03c827300f612140098df505664f7400594f105f508b603c807b18b2151c1164301860230e22a3c54700f631641a5938d00f1151e03d8c59071a4ccc03c8273090a004c1a282fba55a0e720bfc07904e60bec0bf86830a8e1b3c37793648a8f01ec03c817f0a8e4e740778f3f27a5151e0bf868305f601e413986f326c905fe03d807902fe0efe675822da63e08b21c4c6cf18e90dae15c8a6d290d0bee03d807907120efc1b582fb01d34ad495b94a501d10efe3bc8388873b246c616438980f20ed403d8c5900f20e24116d4a52b4e03a6026932a80f701e4045822d101a01ec074828529ae223c3318ca92a750bb61af840d065d05fe1da807880f708b44068079063205fc14294d7111e1be435786ad150e01ec176831f0f5a512a176c2850fc234e42a142b193725692116c0e929ae0a1403c808d011608b40c682b1273a03bc50e80b50ec6523a158c0e91ca64f02116c0e900f206cca6b8079011a022c15c82b30c2e4e744de8a1c81d301eca969333002603a403c817f045718ec51c417f80f608b2074cc17181a2a8c616407b838a01e603d818504561bcc115839d0222046403c828505da01ec40680e908521abc98f86ad195234e464c94ad0a8e0ac40bf83770f12241c1df44ed94260ada1cec2ed294a08ac03c828509aa01ec40680e90852004c35786ad195234e45528547056205fc3d692ad13ea295203cc22b05da01e43798389a63e316203cc2ed0456529437982ed00f622140748c590d5e1ab41418d3900f20e22115c07b030a221403d880d276e0bb409080130df2487495a932504550bb603d8185073a045c03d880d110a03a421486f9243a5444b6b86ad1fe64a7c4508d3905d90e7603d8185073a13b4074807b1142525c21486af21821ab46298d390da7228c304439d910a03a403d88a1292e203421493b7030a1be490e95112c0634e424a82ed91460c0a03dc07b0dda1b4c03d86cd00261b3c36582ed1f5a3c3411542ed8da60484442801300f61b2c1768faf187a30fc61c8c2d13ca2d6a176c8850da601ec3658013073a0bb409092b50d9a08aa176c121002605b462c8faf187e30e417685cb16b51b4e03d87db01d257fc03d86ed00f61b3c36986eb106d0f1e384836080f701ec4428ff487030334067802680f725b42768751110a01ec074842900261bd47298975193252b41bc83811ca609dc4b383c7056d0e0614284290dea3264a56837911ea2a1c1b8961309aa0e041b085850b0e275629f82a292eb33c44ea95a687030e741f5838092db1d44442807b00264fe40908c3d187e30e461689e516b6394c7d74751910a01ec0748c59034f3cb42c2416da63e048203dc16d00f6525c4428113023603a437a8e5327824e74b6182e91e4e161203dc88502da045c08d84d500ea03a4009896d255a0e7403d875112ea51040d38c2c80f705b44b6872b292e22140898117023613b4074842926ba16142c395c700f656ec0cc95c1064629124bac8a1292e010c4bb8079249525b644280e90632199c2c283312b7505b672993f912ba03a4a4b816d106e4f047cc939d2d8600fc1748fdd2c1120de4428013063229c4a6c95c9106e3fca0b6c0e92d56221400989751f2a00fcb0b8daf2782525c7ee895d142e0fac9fc816d185a2c3c61f8c392cd22d6a442ca33030a03a43a484291466156444286830d0a25b45414a33910a28cc0744a558e4e2db41c04a338d0a1d244088429190d22160748da1110927d61378237120e04449054907823a095406789ba910b03a43a48811085223d47298e971b910f1e0768015001637dc509811d01b2076c519422bab920a5a074c22b078e004c61692ad04ee259c2098a5b13ea30f460b8c35181a30fc611873f0fee03a414d8781110908ae408822b120d28a62cb85dc920f0f1c0098c2c911b065c44643c7920e0f1a43fd4970a861e2ca4743c7878e10b443f83b9101a004c52c9173276e57224c8c99122d921fe43f890789aa004c52c841b187121fe54a8907002629641e387790ece1a143418e5910fe156445081851505241e76b83c690ff048495a8920878f0f1c0098a5914aa3c421e3c90710fe004c51483c6920f21fc0098a59120e13542168a230701241e54a8a9314e2004c52c87670d0a587c8b9887f085a2bbc49088a1120e39643428811085a004c8b596191d1d2a564088285289a4e7436796c326ce487480b8ea695271de499988110026296437c86cd12352a46306860f2be62f242fa82e890ff09bc52d80132b9221fa538c6670c8e587a536c26f273a03bc99995f3179217d4a47487f885a21fa52dd6cb1fe63e242424a5987360e3c58443c780262c446258c1d078e0a6414d9333181d246e61c8c0d182e30d4947829b123529562e38c3e94870e6c20d487f8e4e30e443f8c3e920f290c1cd8a29251e22d44838c3f250a2d6a0d3c41b034d28a6ae58c4c834f2c440d38c4c87e305840b98026834f0ff43fe83f116be069c5148c2694872c541fe8ae89467091c49281d91c6928a60a59482944730fc1fe8b5a93d700346b649e18ede0d8a393cc2d07362c3a0b6c7271896171c628415d82da057401349838aa615447e34145828a147a41bc1c5106e0ee47ba838d0b0e1614add8567066e157c2d882ec83bb) (q (ReplayFast.packedGroup 6 0x38628c8cf9046d02e65a08ac4812b10a43a488f480834304020408f8b922e2a020c319150602e40208095012e023c08d94af0eae044c26a872b292e247c35b81850e5e202ca4d8d6d252e1e2420f8da12c6611ac2a187ed0336148c9d4824f0cce5a9c1e783eb15de2cbc58188610fea4ebc5d94095808202e40478a830e8e2864642404186322a0c05c8097011e044ca4b86b70f3222e40c2804129361a7c6b686b50c86571ca4f894f22ea45b486a80e122f5010605c808f292e019cb6e80950c1201047d942f9944630b205cc08f292e228454182f90d3e314c6b684bb017217041a6834506960ccc323951313721e644058789063e35e47488e651caa371472f81f31309170654180b907660eac04782f9292e314c25d8097071a135435b880b10fe1704a3b876916420c0205cca83012e525c17c8d6d01721adca4695c707710be605c8097011e044c54186b7030a526a05cc067012a010446e808f18ee1caca4b8a832dba182405c83ab0e8e2f3448f86b724da228c64083608173019c04a804111ba023c63b80971506182435b926d291a1eec3da87ab06c20ee41b9837508522494074408fa92e025c541896518a61a7c04782f90172506c22f81852c1e1a0205cc08f012e585c524949712ca314c7ee8e9904ee2a0c0338095008602e25aec80b0f850be60478c91012e585c524949712ca314c7ee8e9904ee228454182f90c8e02e2047c097292e25946298a83011e506c0c286b6811f525c4b28c53179e0eac5e18097149235b43958a8300ce1d1c5ae809511ba01045e6891f0d6e51dc0478cf906c12f3e04b96171492525c4b28c531fba3a6413b8d6d0772571c04b96171492525c4b28c531fba3a6413b83b91ada2a0cb688b5d0d6e228ca4f8098965308f426949758852372a17cc9650d3e2924a89894f2caa25d469c84e317320be244fc39b071e2ca205cd2970d6e227c64880b9179d227e35b89651922314c6b69297113e51dc5e7cbcf216e36842d94bcf9fae0f0c51e84a9094e1f04825489f9786517c191889e979b1cbc35b4bc3add251ea5ccc18511452e5e2ec822696c72d8c8c991b3213a13fc8b447518ea2007a5bcd38125d648e25bbc7491331296629591a28b6729642d94b63858a2d7e8909127210613fc8984b0d8c2e183c3454a5994b230541ca8b0c96ab0d8c6b8835e969f135424642eb83b20baa5a0cc4309d2311259cc0cb0f2a554a523d189212214dc8be488fa6022dea287c50f148d127624e888f18e60e5459d4a3394662fa259bd17b211e14dc8b64b35998e106c5ba43fd87fa322a598c7650edb1db447a960e965f40f48bd916d19264572590cd9319f20f0a3e3c6c30f8d21fe04b887f15252c4e31d868b0c2e2cd2561cac3230501e603c8b4896230d8c6f8835880f32eb45d8807917492c264d184d095d3413487182f3230d2b0e823909703e62a52171c2e327312a8e32187b11cdd2a568c69165235201fc84b4991932245ca549d4d700ca5354077831091b3187c46c4a91830a33e2541c013012d29fe8b8903d094645b23eac23b043d01b63ea806c941700bc78342a590220a924ffc01314fd27161668a0a8d830fe44ff428f8a5e0a3a26cc4d90d8119de33b89c4937f08dc4df415b84da056a0e6c4d503991af606686bc9353004c672407f807626a2019c03300fd275e11b89d689ff14dc27f49858a6e358244bc67713091e3e44b8e5886571e3c19542bd857a3962368c7ff19f5122e12f928485bf1b4424540f381e60b7a50ec42b1439286e0c68a1a8e2700f4a5841a98e2606a24a4c6af0d5a004c00c862a87bf0a641ef44498892252236fc7ff0dbd29de29794fe8357004c0d542d587f20b521bdc42906f5024601c809094e30124b3a41ff87ee07fa436c2c710d92666b03899894db423c8b690d519ee45ea52dc4cf0dc50efe1df85cd173129565c883bf171d25ae07e8254872f25ac6398397196d291640a92ce9467316c6538aa318f9285e01f896101a526261af83cf06c52586006896092eb26244ba43e9839a47b483784a323b907361f481cc93eb14a46be91e2937b2ffc5ee839f15fd26d640882890dd63b124c4cb3107360e8465c497597be30241cf8b008a1b161428682a292db581c4da483794d220dc255905092cf31fc59e83911955246e5ff90f317b9241e0be82548287050c12a489782660b0c696449d893a2bfa15ec133057a37e2447c39b071e2c82442c237133521ee5a88bf507fa2f6a2a3c8110ef512162a38484906f29a48df401f803e2cda3a8cbcd160d1a265cb8caa8a8f2de41fe83ef17b112165ac8bcf169d0efe2e785d319e50cae19583e284a7094c5f743939c6e0d821b5c3ef193508b62e3822c85d702d417542fb985635cc8ef898e845b1fec9bb95e0839b07348ed8e3a845730f46168393182d05fe357880d131225eca1240e98236044c12a407b9ad60c7a03cc3f70d11004e0098ba900f209cc03d822d05f603a443d817f0cc60dac990822b13924f72115d6a304e6284c50e82b682ff01ec17d8079045a03a4a96817f00262484115889685f708b40bf82fb073b198c996436b845a05fc03d807904e654ec979800b002a03b49ce93d301b22a4499242fb80f20ea4999838d00f209cc03d8485002628ec1ce422d80f601e41df807907520e34116807900f6) (ReplayFast.packedGroup 6 0x248452d9359023d16be3c685ae823f004c5598bef09ca3d12058c0b10dc2030c20b81692636279c35792b31f6502c637080c302d2030c52280c30dc24c2c13688b9263a0884729953701622ffc98d83eb2642095c08f84d519dd047e00980c30dc209b451380b10dba5844291811f257a51c245cc6e1018605a452d80c30dc209b4990825714b602c46028c910dc2087445c931f162122e6370821d01864c74136931f11712c766a78d5320ca41a248dc39712352bf600a948e958b146481e4abf87c21212370c0c3148a1b8426a8b2f01622b1400985190e491b8605880c3148a2b14b5586e1192113fe1a88353067213fa4afc26912bd2a9e55f939b154d2b8e5688ba89577325466789f1194d10d65ed8bf517de2acc5d4843517cd296e52280c281631bcc52d406f80de0954058802694b7296c32080c3157629e65228a789577324495a8a5a954734e49e14a5b8186296c0b48a450026035c5514a5b8186291452d8aa38c76324453cca3904ad296e0618ea1144e4c7400980d71e9e286c54286eb0c761bc452d87e51df223d447e84f494b70d8c1af840b1045288e5ed887b03de4d22383c0b10e0d22e65eb82228bc3178455d47818eba18bc147477d8ada296a2e8d16d225a40f217cca7905f1146659395be873315a447441fd9f1a3de41619084818714641cc881101861d243f781fc8917004c00c849a818714640618399163e20440098019085e301437c40c38732204428c8013003210bc37c84d5084a10eca3f88b9080a0fac06b8d130186122c2e8833906a22d8c57145d188760fac20288b919d62b8a245c01326b240f45688afc829f12f412a40c3880a104ca3f8013003210bc38b87310e660d4c2368f810efa1a742458b7f087207fc551814f1446030c5ac8b4d16ae58ac5a941ff88e215fa0a7c40508260fac5518bcf0f0256c49098bb916ae2f540a785d103fd2b8e5fa8bef045a2f423c0cbb717a60b4c3c04abf963a2b32465c8cb0bc603e423d4ab7956e0e6c1ca8c6a956f2cac1c78b1a95530f6c5e04a35975a106c5d34a23957e2ae45548ab707fe484a28cc3990a3220441c2801300320c9c04a89b08a3314642128a2289ff2f345af82c309fd01ce0cb80728a330e6437586850d06204400980190ece146451a44ff9fa23efc27f8f6a946b23d475b486d8aea2b8ca3243cb815239ea1ccc3cb10da0b8c2c2843b0fde0e647c08351146930267e590df234e28348c64a3586720d4c5b1486d8de21bac37983cb05c64cb4b6b85850876110445c84050cbe28d4969823b1d450f2e4909359175224849ac80130dba45b47e0912322f22acc5f78bf30c620f2c43649218de6324437586f3002645cca38968b01aa01244908ace980b4d64600c4d51e8901ce07c8072968b54245a28d98823f47248dd91331fb218c408f895297ff4c7c7c04bfb816609525e7c413080a2f3a5f6c54f0bcd07fe16981fe97b32eac6008bdd17fa2adc21a8bf6906b2e9c9d78bac8f032edc5fe8ab7106a2fda116c78104592f5e2a7854d06c52f3e5dd8bd9157e2fecb7e8c0a85db0bb41b14b438fd6034a4dec9bd16862cec1d08cb6979b3f1416191269787002c23d4ab5a64a28e20f1d15b03c5227e55a96b915711d463dd86b6809b0134ad347278e4e2ea200fc01f113e1d42557c0c9018e2aba5e0c6a90f2d2ece1ef84ec971f086406b4b8b82ee0d8a5a0d43d09a52cbe7c38f488f7f1efc2f3450788f6075c998441d850e141c20e4b21802613c2581cb031eb52c1e60c838f185d2c0e82c82cd2045122e5d68ab116922ec45d293d509152bf6b5b843b1172101403c4afba1be3f2c164917295cf1bec3154ad18192031c55443158db20c52567cab309ca2fba1ccc39915f52b1600980d68203040455948a597de2ed45e88bf5114a2d4218ac0fb06290e665e0839917e52aeea08862a954f2b640618b848e4b1c947ab82cf058640da551cb01154e2b9c583946f15f92a0e331968e8e8f1d1c8b64a5b863e19943aa46a5ac3a4bca040c0310101141e35286a90a0d1c9682c8f5b058e40d20f3c3d903cd111622295048e3f1c94302871e88fb296c23e4a699c5e054a44ad1c91fb20b3487348378d8652a23eac83714d246ea2f1c9a30995136e2a685e689af178c71c855e87d332bc33a8cac86174cfc3e142f585ea139426b8ace85eb136c56841cd839a0fa417a830a887f10fc5c744dd89ba5c1a246c32711290bd6256906a842b032417a420b84861f5208ac21504160952020c041263e04542148425091a288e58f8e58891b04546fc80412bda019c04b81171cf204cc3f88429084a004c07f83b90eae288ca888e8b05821232511cdf9017a3994259809b007a39541a78e910dfe4a448de852b1d0a323c73f4a1994be3d12508c69f1bbd045604b8041022a57b42dd8067022e00fca4b95f101b22844728830293eb08dc10b9206931f3714748807f1ca92616108820704a923769b7832e914310a409f946682874fd42c0413f827e050a43fc0130d6d218655186b68feb004c5cc86b68e8f345486a42fb85f6263c29a89f48e571fb43ef877a8d4f076c2eb8de68d472ea461e8675187517a684985252131146e28d84968b83202c3bd451b8d461a9a1e7c5950a350c2e83184a523b1093e68084e509c62aea0cdc5e929ea0c2a08dc7871b19)))) (q (q (ReplayFast.packedGroup 6 0x5bc5d2432b865618aa5d2ce51024105be63c84d502de2cbc08e8c5901da03bc1594ab1969e2cba0b7cfab0096004c9b681110c1a036427794872c8a05ba549cc59165d255666f867519b921c635b891f1a963072288c6c32c990786a8b81e0888704cc6fc8e551b8a110c74544dfa9aa4c445498a1d0c2e3a7a0f0c28910e209cc2888955133d07760f081dc8717583438c84de86ef00644bb83770715105657a8b49175a2ebc5588bb1174a4f5420a444d889a436431991928813469c204919695c32e0c1e1421381ae084c52b466f8d5e1ab43378ae098af517c9044c4d87f64fea625cc4b2321030e06b80470185312e68a90e08bf32e9c5d885f917591d9629885252359059e4a287650b7200bc0b38292861f4e0c6dd830e989306e40204c2b9856157a622d0731ec20b34815477d8d3a1df447a44118c86104261fcf59058e40ca54cce530d721a7ca0e941f04722a6252cd047233612948d2429da3520a7452c4b91a34e437c165917294ab1fa491d43bf94aa2e441df4bbda35614ac8d846e59372151a0b3c865103a180c0b386e496472c8c5de4895912a30fc7fe82cb1f1d30fe16782c922152c260598b08987b20bc0028084986b2cc47914b6f8d0a2dba570c42915c1294e3568a52945728ac47f4a09858a28225bbc0130d69296e1d58b76941718dc50546d58daa296a519c69d146530c61438d0e953700640098a9a891f117c247474b884e1d2a158c80b056127861da89e0950f0a14543498d819a26324b7c96f28652dbe408901695c3203465448b384e622ca02fc81500bd294e1428a5286fb0a241be44078c7a101a349c2370935137e46c8ff7102e347a0d2cb49034a2eba12dc69309be2b820d2cba3175a2bd412d8801034919de1f68b6e89d30c4c68982452609137e27484de82eb1c6446c867682c705d40b180269857088c0ea81db0a412e0e3508b8327fd1e56065879516f1309e7a780d728560cba611c1fd063d307e767918297f747148dd84a320a52d7e4008b5e95935afc3554ac7a4862fec6b644e789ce138c2728ac889cf2b1c2738c4894131d74504474d8c321d34b0e47938f26460a3a2c7d90e893076641832e983333ac8fc82fc955709a455545b98b723fa260acf5f00123fea468c00f009e23421bac42906ea23d2607ccbd234510de03284369657486c91c8b2a8997133c37184ca8e5b46bc7e690e10e5a4662502c53f1f152516502894521f618bc87c4499848a134424c4c0b93c61342602d19327c2438a5ffd193213a46cc507916880df02d4037443999a219d466940e1887203825e7c63318a92f360e28040978315bc2c244779d3236da039c0730b090c3607d953883af3b0c35840fba7020c3207bc1d701ee03ec23b430d861a584c3069558972b0444a4d47f38f4e1ec43f94a6994d20212374c53723190e4e1c986e9160d2b6e56d84e709c62b622d6c1730b59149e8c791950a4e4642065d381019648e25c6d13516ff14a48bb4b5f8dbe18025abd0d923260b347e24b538a3a287c1b0496b840a13aa21fd4d109c633120c0cb8d030210fa266d3810355132e26684cb01f23f8a1bbca1306ee25aa186d3812c26225c8e0830c894f5504aa29041094e411a03fcf6b1f8a3efc03f8fd0969b091411e821e90af437c8d382cd1f951c6e38d923a87fb43848d782cd1f990fde0598c5286d7215c1b583fd07760fdc42b4b2b8dc60acc63a806909a51b4636887fb100a33fa4f1c0f513c52c9e03484d09623134407a8d6c93ab1b8c4ea8fc684031f6c10049eb827e208a43cc49f10f10f1e4f583c6960f315c1b0458f8fb2163a557d0050e01296e2388e4a829f377c0a744318d8610c2522c5e710de06f46364205841e081412a4a338f561c44b6442958c6e547c14a473d8e7a0ee2511c1f320e528164a286370c6647a23b2ca050eca288a50fc70d260d059e0b38a1e944743d487d4a1fa3c2149c8f4436b86d632c2502d1172b3a43da372d1fd23ca14ac8fb45b99f4e3f9c2938fec887f2e3421f407d96762fa403e8ad487c3182cb3883e307c21c44aba426384c61b0c37241818b72173c5ca40218302008236fc6750dbd13ae00584ea9243138c20d490797fa106c5ee47658a62149488947458fc21fa43f6807a89ff0ea4020448b943e54521e3c69f097a241a129d671078e147a0adcf55059e40b208fc2ad031a056c98540c3841a295a058c11f0162296c49084d50dc102c649082530816135406180b109fe047c5974253818602c427f82530916047c3a2816914451d1612980b11022030c0098019263a1d943bd8a8d06c61d141f386470d422dfa3b2c0b1084e094c24588110c861d92490c0b104a61c9600980190d5310bc7d044ff880a340a0fec6a907b62814411411f84a63e0408f80c317fe01340fe84ff13cd07f652d80b10186094c2bc878f0026006421788110af63e04ad3800f1c2e2ffc392804d023e50cc49081fd155e2c1a490c0b104a61e3c4088f810c8e122c3b2c765190d22e6007801d1d7e036a129c0b11022030ca198013003215e42bd87670ede1bac52282a51a26094c02695a71d42003c45c4253802602c40618a450dd61d9c37985790d060bf449086eb0de61a14341801301c239e412984e515652486490869f1d6d24860f184cb086922e670b8b7b14651b8679d8ba8823f) (ReplayFast.packedGroup 6 0x336cb0d86db944e011c71146a787a6004c3478ceb0837135459743d392aa09cc0da841b19b60f4c0248e228bfb31645d443d38bfa0ec41e945fd80261a3a1e9c2730836336c09280f1288a4a8400983a907a5106e4aa931f0762106a073d09b01ce44d220dc955290e06d40de80bd00aa4fa404d8ddd04e61fac009811107521a3c1c684ef1432316459583110836306a290c05527d10476139811d01da03aca528e748a2f1ecc3d4892489bb2fbc5fa86e716a1127ead68362854f0a9c92a4477850a01c40134443802603fc55843e996a22fc45f38bef04be13721c9c6db286105d605b849482df30940a4416b8fde50cc2be415f846e25ec5ae414998864ebc617408184560c0203cc7450ae5015604080bd00aa022c03c816b02de06cc0a48237133a34c41c08db10966057a0a4c01300aa15ec34781b30102043c05e814900f205ac0b78523043a26140998a0109660d4c72a8dc51cb23a2c50a8e90810301e400981751fba02049c4417580aa044c045827300f205ac04689bf0d4e15dc0b78523033a004c2bd81b30d1e05d414180230512189c2218521022a157c3de8ee882eb0154045827300f205ac04689bf002649b44fc4149838a015603c8955019a033c139816b0aee07a40b780550506274c4d680db068a0d3430883331856082429c814913362a2c0b8c98f1cc9057e29c814880ab01e44aa80cd019e05ac40b807902d6004c0af8055288a36c4040c5db0d6d01561d8807912aa033c0af8237036a05bc05e816b013637744dd80550222229c00984d50af61a3c1c68523033a03fc370844d07d22d5c0408fce82bf004c2bd868f036a05bc4aa80bd00f205ac04d82730aee148c0ce80ff040e377423b8e99087e11348cb918d1f960174040407984e6004c03c815f085206343f581710116023408781170af61a3c0ba8283004e1d2c09f88b9038a0e1c52a84d687172ea44ed8b5117de2f6c4d0849f1c2905d603c8171021e0234045815f031a09cc21487eb038a05d41428939004d05d61b28273033a2284333884b133d05c60b8938d02bf05d403c815f07161324087808d011608dc2bd876304ae2db48b5438b838a057a195cfc3224a016c8be8fc328ae461a0f3d23f0655062e84890d722fa26cc8af415f80f205d40b8815f12724c74750857b0aee004c26485fc82bf01e413981b502be062c02489988317057c009944902de148c9aa818b1811057e1d88013071a05c42bd816f033a13540f3834d0666057a0f3c07902220ec4009944902e215ec2bb8175017a05bc139809b110e0e2c26a8a93017a026c088801306c20e4c27794871656145c26a801303ce0c44549499999b6388a0c5c0f1087d05d60b88175031621c60098e32831705bc03c80bd03160c6404d8079011a09cc0d98e229043199c4ed4817802618a44d6418b82ea01e41398013144e4cac98e818b102e0a0c02489ab015a02bc41080db0c1a54dc5ca935490431f8c0c28eb4902f05d42bd8a2707d64d54009868f09aa33ac12b8cee810302040188d3a82eb01e40ba810f01e203bc128824504e6004c1d8834528920f4e6fa830998b206e6b448b2e82eb01e405e816f04e605d40dc81b1011a0d140bec09b1c4505d60b8816f00f202f41398577068a026c1c683eb002615ec0da88870d1e049426a83b119de3164150817506120f4c9758b9482bf1a3c0af417584e6004c2bd868f024a13541f58cef18b205bc03c80bd013652220afc81717fd01e6139882102fa08dc03c824b01d603b4077815f2656044c4cf8175064a135a0bac01300f2092c410817d046e03b4075815f0af64cac04680ef02de148ca6a868f28ee569c1e186670d46301203cc0130af64f4c347808d02fa08dc045876303762084ad383630c861cdca63871902ea0f0c9e0866700f120d63338b2e8bfb0e2c1b1835d0c8e21c21c5c6430e6e0e2a2c6ce3706b90fde1fb84d787060e1c335936487ef0a24727417d87ee10944aa808d011605f44108273002603fc2bb857b0366299423b868f143a03a4075947d0fb21f6c26b82b3063251dc3338b4f147a2ea226bc0eb13310fde4aa817d02de09cc00984d70852063451280e91d321adc1fb87c10399135e4aa808b02fa0fac4108273002615ec0d9868f143a0acc18c866709ae048c075947704ae27b45d444d78632135407482439b2620d20f0d53709a505f67ee824304e605c42bb801327ba07841a98247048a0a0c4d0808d011605bc27780db048e0914306860f0c2254a40be858d09ad07869ee82431042004c93686b70e6e05c42bb816f0bfa07842af4b07976a2d445f8851117dd20860e289548b4318d4410441b8b42167420d481787d23d120f3c13f07b2079c40b89ea8727157c58385a107252556139864c902f175440b464d80262e9409046138c9a537a0b7ce5104e605bc5d78955011a022c0b585510a96184c4fc495582d625542a58ee0975f43045d74c5d8cce2ea260ec429144a04fc0f34baf975e3cc45d7827302de2554009857b0d1e586c7d5801309aa4db4675860d2a6e2e543ed947d165d2ebe139816f294a25562a981c682df07140b74791914e0cc411181d507520cba0b7ce5102de152c9ee8e0c83cf02d40f3441ba97a4bac17487910b4d0fa64aa841b07d12e96b23811c82df004ca2483a9076207140da857704e6)) (q (ReplayFast.packedGroup 6 0x13c40b887952bb901be0de83350032161c2c2817702ca05e40be83a7140a56ec13c806e82fb06f42c285610b0e14fc0bb85230dda0cd41a383b9283a08e411e8171243654bc65985a907761144765417182d613c2037c4770ade01ba0b5c4d30f2a2ce20b3cc5902ce2fa20a2ca1312f9048e15694b8823b03b44ec411384de08940b081730491042e8d390df1f96108c8cb40eb8a8248aa06ec013087d01ce02a801300e613ba046c7771c41022e2fb8aa9063d022645185df0ad2042a02ac0dd02d2022406e8247011631b405e81e900aa4fa404d84b30ce605c2045c0890fbe1fb402a8113011a071407580bd0116510c0b58ead0ef503ae08981c507d602242128055002629246e284d501d60af412140eb8fbe1fb47fc85572a0e1dec7488e650a6e03aa089c089049a037402a930b12aa02f4067845b068a026a045c35327fa026a044c0dd02d2044c06e808b019a033c04482371a6226b2044c08b01ba081c74a80dd0116044c04480cd019e004c36389ac8227022400994488117037400980890d8e022c4ce868f04e606cc0dd8a650ece265c50e8e99169a0e4c3dc86b68117004c044868f0d8e1de408e408981ba0224045810f1a6208dc1038a64811702240dd808901ba09cc045808d137e05f4089841700262cc402a80131e45044e0a282730226585c00980890116037404689bf0246105c774899b290601540c8835f064a051c26f81b996f6199c5f4419186320222089c0dd02d20224089808d011603741398013137e105c774859282fb0154a214145838a022606e808902d206e413980dd011205a450d83b5076204840678145046e01549f480bd00260494950944501e2266c6fa817d03220d3419b8c59175213f45f88bdb176a21d45e8419183d22dec0a3843f15290516139808901ba05a450d83b5024201549f48013040e087435e83491bea0bba044c0dd04e6077406780cd022205140b48191011203740a28a1b00260ed435b891f0c861ec435a89a90ef906464d6931d0c3a248a0a2c08900aa07749f4811101ba033406781e9033a004c0b48a1b2d3e0a6c1a483b5046e275c44389bb151607540ed965704a611340c895870926325c5bf89a5028a464a14dc1dd01ba03340678ceb13b626b2044c29b01110bbe84d817c811301540ee93e901ba033406781692cde26b44eb8089043a426a14dc1dd022203741398013036a06f44c28a8b263e0d8448f87908493086c442820483bb0374009964726ad06e6513935483230ff489a8c4a82fb2fa462d814518fa0a6c897416f8cca11ea0b5ce59027f10a4212825681d71a3c2148425028a246c76940e9a2e6469c162912a81cf2d445c48675170d037600983d30116023407480e7027e037407580ef14b60b6c5d48c2d187630e4606929d182d039e1e9831901d20f4c09f82db036609cc128810f01e203bc07381c5011a022c009816b02de1d9c58695dd0786117c67c802482df199c0dc416b81de0fdc159413f81d215e407383d3037606cc0e2808d011609cc16d812302d60a0c7fc855718f2587c3b186810e5618343078d9914ca1faca9493a3133e12649b2813f08862d8c4c8416b81ce09cc09180bd07a606ec0d9808d00aa05aca6d817c82d70f4c0e2816b050a20820b5c3d30376039c1398123017a03a4290809b14ca07240d987eb05b60714046808b0ec6267c0c884df0cce0e2a0a2c43917d103a61e980e70366071402a857d028a0234139828501d203bc4cd86d729aa598c26b40e9a9ae0a1404589a102d60ae490d86190cd603a42b9416ba9ae0a1402a827324be1a9c09f88b3139d05161e9831907a6004c34781c50cce051407883e8828b0f4c0e2814509920fac89b842500261a3c33380e714de299405e81c909b905161e981c500aa05ac0a282571cb1051600983d30d1e0714333814501e206e20a2c01307a61a3c0e2866701ce06cc139812314ca02f40e4838a81cf0f4c18c80e681d3015413989a10289039e1e9811309aa06ec0d981c5011a022c02a82730026039ca6d868f0ede0b74426857903ba03a414294d70ec635445bd816e81d3135402a943301d2109c6e28e651d2214dc0b740e9931203a20eec01305ba1a3c08b8d9301d226240c0d4330c7619fa073c3d3022613540dd81b3038a0234045805504e60bbc2bc82db0302077414294d70ec626840b7944301cd07760898667139a2e9c5d58b49175a1d8c7f5418187a60bbc16d81170366364c0748181050a077426f896f0e920f0c548824883030f4c08b8d9321820bbc0e280130cce18a40c046158c2a1ad20c0c1b301d20b6c2bc811309aa06ec02a827303ba268436d80e78bbe060407346db97fa2f744f88bd285df0f4c0e282ef0e961094a6b86da8e970f4c00982ef0d4606cc0e28c5d0226015414289a10bbe06048d746db80261a8c02a816b045645e2177c3d3038a004c71983d30366045c6c980e900aa15f408981c504e61b6c14281dd1342137c2ef818124be412c8708c1d05de455a36dc3d309aa071441a46a7a7ea497a1e9c27312aa0f4c353812519b6586c1da86da8d4f0f4c4aa82730d4e1d2c14180490ce64acc95a95e70e56183440b81af1e25205e009932b135a54dc0578b948e97004c58986a719d613541e982db165d1a9e1da83d392aa4c7c1e9887107a6255413986a7024a) (q (ReplayFast.packedGroup 6 0x120e34e8c4088ef1bc431d8013003213d437d89c30d19111613a866305f906be02a81b7035e2d0a221c2c91cad104e16689410346104a21cc04b1bb1108e37e81310ed624745cd81550e421fdc0d18482882b1a3c99280b0852718dc01782c90525104e93d8086881300b416687d0880f0da472683c529f212d4ab2440580ca0fde01f809287d31d242e043d78ef24cb21e9d45d0f8221fa02fc00d00be51da1e3c6412a6902de05b8a66877f00fca91896112121e921d3c07b02dd0de631e876f0a9a0de4b3543938d8624fa1c5c1770b0d0de63d987a90fca2b9a1bac429069e0f9405842bf80b60afc0d2436f80264c94188c09701610c360dd8040861718fc992430588b2116c3068bc285df18fc33f42ad807e045c3d2429ba4720c5436c8a8f05410a562938765177904de09b8ddc84f308dc446920e84eb0104675427384962d0212ec3c303f307e45ad4249901a18f43d386ad0dd62a04573424380aa13e211dcb91081108e610c8444844b0104090412580aa01040924211884a10a44a74207989e09d2012d60d14c200920ffc36705ad077602a8040834f004cae1409380820154049406d860a01b20d2c02f2a8d064659084ee82fb1dbc203405f8d42569c006948f1a7a191c199842b0026017c2b286cf046e2dbc99284e91d6d05c6a9c8b270575057e07e805f0266109c21284d51d162f3469682c70dc1017e02f80fd8de62c4a079c00f002e024a02fd3b900bd039e185836081c3018407e405f81c223fc06b805f0c860d3426a84f909e21bd422995b90ee6039c39b8a5312921b542be40e7871a1ae447a897d01e5038602f87730c860d3c1a683490032039c39b87bb0f621e9c2be80e10dda1ab403d40e780be13e437684530dea1dcc321834d066e0d2400c84f101ce394c35c83a7283a33b43be8b2881cf13541c68e530d7213c4618923f11ea4e041e180c318b2501c2fc40e1844e07e40738ae916b501be0168a6880bf017c06b84f909e256e403783450422105c20582071ca61a5c9c084ed09aa057a037c05f01ae01bc27c95b909aa038498f83611f8e0c8c0afcc590dc1038602f80d700de13e4adc86ed0dea13c426a931f071a0d8434388ff01c251e40fe8d8d28c1038607080f398b23d12070c8ff2702309c53940cba472134c122823d049642943ee405f89f21bb437a805f00de006427880e101e60d14029815f01960ea41d383ab1ba20de4ae3850d1bee23d418f879713c60f5c2058d80819713c459581dd097a032c9c08b79128e102c2029287110e1da46c0415f85421b5c2c8836f243615bc4a383a9074e0eac12a85871a8a157a079c01900de017c27c80e10dda1bd407986472b4e002c006897d154a23d418f86b90f12306c30440f3803201bc02f84f901c203cc113909b02bd03ce278805f00de3f1c59584bd06c213e437a86ed0d0e00640708a11110e05f43068f67056a0ca407993812d3a075432c95b90a46057e28c90412042059c68a40e18dda1bd4322956b18f2002c4be88f5063e1acc6528e5d0f161e140c888d0811b45a47df82cd21a5017e27c84d5071a017c1f5834518b233bc1a28c590dda13541d883b32b72104c2028d13114a105202fc06f09f208ec0d2864700be023411395a7001a002c37686f509aa0e3400c84f128c23004a3b81f91e3203840e181b516b6089477587c30f1230fc1e3941281c3569c007864702e21da43bb88f50d72057c3c480e110da07fa0b8c1a707710236ad3800d0666191c37686f509aa0e3400c84f1154a51843f0876928ee0f8c04683a902e229140bf857c82e33d1404081711e3102363b487e104720234671405f8dda1bd400c83b10766161c2c282431ad2017c2af88f50ace3a0a121c6ed003213c454c817f8daa05fa0d2c06f09f208ec37686f509aa0e3462c8c0106c200641d883a7076656e4b5d8585034a0f0c350862d1966308c355807b1ad215a49eb926e84771914ab58c791b4613c40068c59044e5184a3b83c303f22d2211cc3b91e5a160a112c1f9166a3c62102c6d50f1907867ff80091ec107561dc8f37065d05f61b0868702fa0c4400b81d483bb0ad4b6783e483ab0d84343832f0bc24bbc72941ad95a62b2c5668ad715bd06461b086ed0dea3f1c1ba866f0d6505f6618866b184505c679e8eee81870de415a406f80de011c1a380c3171e035caa7824b035a05dc0b886ed09e239f42bf4171849613cc35b9585040207820b3d0211eb20b34826416595821a8c7e7406f89f2222419a834709aa1bd4376806f0f32059c1a3834b078606f419a838d02ca2b043ab83b3146a1c147ac8f851f7e3f1401b86ff0529059e27886ad0d5e1bb400c8b8302e251840388e5d1c8101be37681bd003201bc2a784f117da15fc2ee865902c205cc2cd89e31cfa0812037c6ed0dea22240de834b066a0d1c26a806f07862b040b2875707561da40b385230a7e09747e88f59132a3e120b3c3c3158215fc0b3921b0ace31642dc8baa82cf0f0c0b38161241e15cc474860882cf0efc3964165837a0d2c19a83470b0e16140bb816502f214fc38d816713aa56ea0b3c34b068e0ee40d2941d18b208ec18690a507c901be37681bd06960cd41a3806f0756059c2bf816502f21a8400c84f11ca605c44f1850682cf1d5c37686dd0aea1a844448df702e2486c804816682e3) (ReplayFast.packedGroup 6 0x198c352432b850a261c367874d07110c862b38e0885e3068c6f6401d8ace0072075c03b0a6e03aa00ec539079e007468242a7854e07dc0fa905c854f288c8e9428382620a9a0f3c1f3208d01feafe893b2b15017e0fb81f320e9008618c8c79068a4c7c02f802100fe3d640f98fc280ff017c199834d069601fa02fc34b068a4c7c0f3815f18f20ccc1a6805f15b62b0a02fc05f068a0d2c98f86472b4e00341418b4d03ce057c63c8333069a29eca388ac285071a7c6b68b970d71079e98f805f00ea0d141a58aa080bf4c7c63c80750c8e0d141a6834b00be0a0cb0086b72b0a2c4cad3800b03ce03fc9ee93a3145e0adc5238f1906550a0e00981e7868a017c98f864706660a0c2748519207e40e41d8903a81d7168400d405183e6397a010c34506660d2c20783f5076a0104323931f00be0084854901b21423df484684f105e242d419090b9094a42f425190af00a203aa010c34507ea017c98f864707660ed402083ab06960ccc14183d51ede3db47a98f6905e20ef463c8f710042057c2548f7680430e3400981e718263084585802118510f561a283f500be4c7c323834d0696427c19984652026404480686ff077a31e46b39013076a1d5c84f901507aa3f4c80c8523163a0f84519877713525004565446589e24c7c1a58c7908c913c61a283f500be4c7c323834b0d3e0ed42788b7702bd13c61128ac121220bc484543d58c5e0f520f3d3290e32079a1d8c3bd076113a69948e5303cd0ec65658b6d17a20ec459643d58f3e14c41ea43f5a63e103c1a2834b07ea005400984e887eb31e40af931f06960fd484944e9a1224274845900f05e21a8a207c34b18f2424c3bc8641263e297437983f5a01e12a484b43d58e464d3c4a943998c3a41ec0168f8e86f7549448189351002566c39f876129290aae02a801318722c3c61d87c71819074e1d581d2800b0b5c00282aa86db00e451f94f3187a21a209bc1372a0904e62ed85d92ce104de09c81371e350ca627893648627112c28343098c6239320a2c7ed028908b630c822c83fb1f5c0fe42738fd209ca183d3e3002b004c00a42eb841a05ec4c9426b84d62bbc02a8aaa85cf268c46542878732385a116c6110a1d08a61fa822c83c719840f141fd8fc607f20d5c15f0df105ae366811d802651c205ac4971612124202fc05f2b4d0226924836c802b015402086a1016a188c35b811d05ce0bac044830727ba08a4077842b002a015414385f30356247c6a5816b081a33e45bc81d58ada03da0b5c30709aa10ac0b5829f01ee486c3a986d282d710ac5bc816b2b420ca40ea8275165d0bae4ff808885cf0224a3081ab023b02d435b8089002a18b408c8117023a5614173946103210b9e98f86970f1604640778055060e0ae46cf837b2c2a16144e38f270f6e13a205ac089002a1adc112869703ba4a8ca22931f1a96183431d9487016a568415c40b5a8c20c22044c6b701121aaca3c8d4b0c8a1822044c0890d420b9c05a95a127fd08063a2859281131f0400a93ff0d562e0c04482010a3a2602100d5030f8218b402a854f1a96161432387f50ed20d8a044d5030d420b9c3e0862d00aa02242a785751a96191c3fa83630ae21c1c13b83b88113540c35082e70d5600545cc80b50fd2022200ac0550d420a1c13786b72a060804a3c82eb05ce4ffcaee93b504aa003400a840f2bee4bb42a787f5064615c41ea42018d6e196420b80ef0d6e09bc31686a1050e52641008697131a0c4a32cc0550d6e540c2ed846b173118b63218d4a891f1a84143863b0dd6540c24784770cc61e2c6898f7e8c53191416c422580aa089230ec02f00723dda2fcc5f91002200c65545f999be202465745e186c60574a3445d386be2f84a8a45b989720642230c97b08c10f5e33183d6875b019404942c7807e553a15fc2c70cae016c017829110c624c41558865103a21a441786331f62020c33d82bf0ffe0eb22cac4b92aed147e34f85951f2e533400e851f115618443da86f52a25144eaed885309a61f8428945ad8de64692047c08f0ba6171c5c2408f811e3382102c20500f505fe009801902fd164e4dc858482e30f7c0b8425d844e09722b2cf151b891506122823d0441120e31d84828a4f497c1be87ee8a43092c1c38dba8a0f0a04ab843758a9e33a20bdc3750432011c06c80d7003a01542a7817a86eb02f444484b31cca0dd428385211bf200f47488e551d0a14c4aa4886709422474738897104661e7c72f45219d0a02f444484b306ea1f9c3ef834b06a21f0c72c95090266109c2148e911caa390c72f8367077a1e7c63745078a0e0d2c186878e8a0f256462482bc89fb04cc14c8429084a0c34916897301610dd61ab84fd0a0e0dd41c6887d02d20d541a1850d8266109c21484251caa397c1b38b4b177d141e1ba834f026610a42128e59008237e47458d2d15f2195c4e244fd869e39621bac7e70fbe10ac186922d0ede0dd434742498c8609243f944f58376161a012c63b0e320092279d6510c7a1c244c3411395424f74a52811289e303bc09244ef80920d8a21ec80f087913a602a83b9085253d47318fa8887b09dc21e43d58b5a0f5226fc69f0c45030e3f087d907be030a26ec6fd1091135e3dd854d151237dc729869b1a5255ca25ac36306b6011c5c7821900aa04ea24ccad509ca333a249cb110e01))))) (q (q (q (ReplayFast.packedGroup 6 0x52450d8b550b8202e42ac89b081730ebca199337067a1d240c68f0b0676052450d8b550af215ec28e85c107d602ec02a82ef16f602e456d8aba82934cdc3a4833d28660ebc11f8489083e151c38c93c0817302e40a4423fa66e0cec3a4818d1e160cf405d9433075e015411f841f0a8e15ec2bc851d086e03dc5bd8b7917b2096c27b8b90847f08fca1982af1a3108fea1982af266e06341d78811089e1a141be422ba682087e5fa85c717dd08460028890823b047421f4137800a04da0f1c0051a52151a0e8c00504da2942083c1d1020e335443f8ccf0ff6171c56a9227186d041e00284d50322333c0838f5903c6004c02a93dd294a19346688b3b2b5609dc5c08ca70b922c143108a2107220fbc6698c7d12b632520f1cad5018e30da083c00503a24fa47e284d5017a298c66781e315aa13e403f810704d2203441c890504221e2410f84a10b923f245c0869f0d5e3fbc03d8f4f1c2d087e7e685d901ad08466678ccd0b6a3f342ff85df10124b2c65341e383a206446678055167609940098cd103a2135400a9381106e316a0e8cfcb199e1264271801319a1069e0d38041079a0c640d341c7800a295a0d3cc59038e069c16782c3225d071e62c8f9b1f9e0b140d3c02126b105ee00a80d6827f0d84010835c826703145a840e58e662e2a04ec51900aa2bb40648b0e81371b340f196fa8113469c32a919680ff069c27c4051800a1eec61a4037a6f218448044007834607d40a94005800e396401081331bf20014160809b1d15001603f8e91000a53946fc8089006e3a2c3198757000e39640998429084a34b41dc819d12d100de0038e5900fe3a4400284390692364c6bc807f1d2200dc002823f048e564c0284089806e001c72c807f1d220014213823f048e109404487710692397cac98b60811304cc74586571bf218cc01b8dc5000e396403f8e91066e395401c893710ca207433c8863126204bc002864904a208fc21294e529921dcc69689431af2016c15489ef17c62af404e92cc80ff37e401b8dc500720014099863700fe3a2c160893710ce24740448e7f2a2e395437f80e50e4214d4aab8e8481cb04cc6fc8637000e3964072819d038a25a469640e58eae001c72c8429084a0ee2044c1331bf201fc74582c1006e371401c893710d2211443188df000a1bf429787d11396496c3cc85890b7e07a46f18e8480ff37e401b8dc50c6e00e40038e59026619c404d8ef1147e34b443188671262237c48e807f1caa545c73f86fd026214bc3e884dd0a0a53cc3fb84230112196a03fcdf9006e371404d8a3f10ce2474434884510c6237c09389310266001c72c8ef11a5a016c33886370072342409786ff26a604fc73f852f0fa20c4c4e594e724b61374a7987f703a2108c12c807f01ca0f2209fc133000e39647788d2d00b637e401b8dc5013628fc43180050c7e18dc01c8427085614eca86922b1af2364c005844929d639c47359553088e0274721409b800a54444ac403791120012003c0071d1600dc0028c79000e3a2c04d8e91000a0e349168dc50eae04cc6fc82bd0c6e28fc4318867024e247426e8e7f2a2e5a5472a409b800e3a2c3b7813e806f00dc1c68005049a08fca8881c7042100de9168004800f0e340028133049a109c11f8247084a19c416280371caa001c04d833d1cbe564c242872f042253940e3409b8ce200dc72a80071b8a545c73f80051d2218bc3ae84dd125e21ac4a08c791bf1001e1c68429084a05ec19f83431b26001a01bc005006e15740998367058a19c41c684291d221cac3ae8bca806f04cc1b38317071a00146e2809b006e3a4450a85232a0e0d7a04dcdc502660b141c6821e806f5394002c133084e08fc1238429084a399404d822b1cb20b1401b84b31af2001472a817b2a120d9c6e28e4307663a441a98e5f077a31ac60983f907f62d9c63787bb0445087e126823f085234b40e38af6806f026c099822b1cb20b1411f8247017a0a4401b8e9106a60d041ab821f0a1900de1488e65006e08ac72c809b0c6204cc33e8a091caa2464a8b833f1182159422b42919cca00dc05e809b026608ac72c82c5085237e46c9829110ca207415f8041033a06ec6e281591cfe545c72a836717450afe1158e591cca026c31881331a5a282402d9561057d08ae7328021045635e42548e79076237fc0af43b19cca00841158d79095239e40ee815e845702f41d8409b8456397c0998299084e1fc46598e8b079e12cc099824d084e08fc2148e431af239540bd83bd013637140108ff91cb2071c696836703462c6a1e7ce65094612a47388d331cf101465ad80511b8908ae1e78e8b1cca371401d822b1af212cc04d95091caa0d4c0108e431d223fe47568e590c6a14dca808b171a5908ae73284a91cf21bcc11543cf9d1605ec6bc84fd0457399425684a31d0a39c43e08a2c800f1cac11540058266195c73284b3000e37e404d803d126e05ec4318db51afe24c41b38004876714dc50a4007800e0ec60bd809a8623004c18843458e12402208ac54d125a04542be857f05421dcc12180b12a52183430b9624822b064426084bf0b7215342b3856f0ada11c41a28a97076250dc1d9811508da08dc3d485dd0c8616ba1d9c54d0fce16dc42f43b18a9a16e42b38191097e15b41a28a9709822a143f387bb10bd0d1628b886e8667) (ReplayFast.packedGroup 6 0x3364b3b859b063d0ace34f8d0b00090a8e4968004853f1c243dd84a92ae628a4376831e847308e495d4115822a0012056c0472a9d018e031806105d5029e05780ad014d04de02382190a9e06bc09b426b806200ec68e425b8be217bcac040a79c92029c77942178a9e0af424485450ad2165c12340358dda5802015c63b0de62a7cac2960108c100160028e730056085c6bd84a31ccd00ae0028217005600d412d878311ca1294b2f88d484b700ac07e8e8c806b1e8407e8db2805722246e38e93042e001401593bb2ad60044006800b18f21914a6f8cbb1b8200d4135825b1c26129470f426b9a9a12946ad425b8bda100c43188df0f9a0a8c2f6886311be1f34252853b1e8500d62f88d9b1ade345c2018863103623141e280a71b2a35dc3508d4b05d21ae43c583cc80571e843c184a51b822352002c9110d3e085c7498d2b0056191c322829f1af63a346fd8e671cda00d412d929b0a4614c474080051d0d00ae34f8d2b0d6a1ae46bd8e8d0f320acc697802b1cce222463c93bb0a76371c6fd852308123a02015c02b0bda17bc2f5929b1d02336466b850b0a2a09aa159c01300321bd4376869f0bde17ac0598d6d0f1201ec66b42a38a763caa102c07b040a166c3c685970cda032a135c6ed0dea0a1a12dc01b047349c423342298452348c1678e2484530b2c1648d5c842f244411482170d3e1ad4323929704b617ac08b8d2f1d1a37ec1668bee845339447338e7304b609ac74982290472148c72280a7119a48bcb4984a11d0214e47434239822204646c480550a620a8c11c8e86854714dc6e3426b9ca21e0c487825b00aa3a4c13585310a5614dc46a875f191e244a135c229104a029c466922f119e21ac749825b00aa5a4c3af84a111aa0f4c64788f7122600ec49e931f1025096e10b84f91221085e2f685eb19b22444114801301ae3a4c10b8e610de63a3437a85eb2272182c64e815f1cb658cc3ae8cde842f004c06b82171b8e517474386f31d1a3944733825b263e37ea12dc535141a258c69742299d2608a44888015015a29f44bc86f3060e358c7338d2f1bf63a340238dc70a6e2832114c911002a13e20d4c043075902de2f885ef08d102ce05980b682273be40d4824681970a8c06540ef8852170200fc0ef263e03bc06680cf00aa01041c6801f04de326422282fd050a0ca44bb811107ea10dc5c989c906c503be00f8055008209bc1c694a527ba044c9ab825b01de08a464c93bd05f908a678583390fb21f842248382803f0e34b5b805500820e3400f84d50242586ca229403019e0d7415995a705f9007e02a8b23003e21fc00a942a803f015455b826b003e08a42d9426b80aa01044a7838d030a1cbc405826b082e09bc089838f0222119498f835a871f4c7c57d426b84d601541c78805156e146c1ca839b16d217242ff8901254e567c2d9451b80aa0e3c4028ab70b6627c42198aea871f01540098b3300aa004c1cd838f164913161868414852311ec26282908a2f01540af450f8eba55747bd41c7807e071a104c03f04120aba260c0550032130403381d08a1b3fe41af450797d2004c66880550a0e14342838921199d14361cd8b3a885b10b461283f90ced141e28685072b12329a286c0551676329ca45827718c209945db83a10026318c33a85c518be03c409284d516bd141e65b948b18c913f63de8237049113c688781f520f913b6201802f0d7d0016002851e840b001410244e9800a299a012c00500491186002846084930014124417f800a05fa089c005022506be00281ae8473001411c40b7800a02da1d3c005074d0ab600282ac89af001426b4379800a0de223bc00508ed0efe00283be8537001414d4279800a09e20bec00502f905be002816e81970014065408b800a022a271c0050ef9084e0028212897f00142764411800a10421bbc00506ed12ce0028dd08953001461a4499800a2b1a244c005143d1216002896a88db00145a94465800a27aa143c005050d053e002814e88a7001454541fd800a07f2224c005176510fe0028e16883b001420e4439800a146a21bc005130910ae00287f48237001408d4429800a2182213c005136910960028cf880f7001403d4423800a1a1a207c0051c450fd60028ddc87df001457243e1800a29921eac0051cd10f3e0028a4c879b001472043c9800a350a1d8c0051b190ebe0028a86872300145094361800a2a921aec00514550cee0028452863f00142364317800a23d2189c00511550bbe00288a285b7001444342c5800a208a160c005103d0afe00287ea857b001438642af800a1e92154c0051d310a46002923084b700143874255800a1bea128c0050bed093600285ba848f001418f423f800a09520c0c0051b090526002880d0f121bea05dd6312cd502e616d80050e9231c499b83af00aa006405d881101720d040a440b9a866060405c8fc70e5e394c05c9337017650cc0c08fc71022015400c8c710e62261c1be4181800a1d241d780bb10224cdc638805500320d0c0a4c77b11ea26c205dc0b928660ebc02a80bb00ca05243318ff9030255f41b141818e621a2a0a4c0050e920ebc20f94330176019402a80b900322584b27876d0bc102ee02a80b90e9202ec1d78a1b0302107c1b5916b230e3f0c167824f0dc102e6002933706761d240c68f0b067a31c41d780550032)) (q (ReplayFast.packedGroup 6 0x34e1178913056621cca9f82ea814f034c053808300c601d411c80050be2045408281b11e9a3b547a38229088614946f9855509423ccc25c8bf68363041408a80d3014e018c7438e81031314945064105822a034c0538063047201ec00285f10bda17bc7128e1b1c3e08bc2928db9008e15546608a631996333423984b903bd034e0418063047217bc0698e251c06159c1678bea81a7018c03a808301a6164424040d38bde159c5f540b78a7a0c82053c08300c608e400285ef054604547848e0b1d763c0c16680a71dfa14f42b383210b22147471894671d3a0d9c5e240a785463c2403182391c160b3431980831d76029c00282a31baa155478480630472382c201886311be0bac1aa40a7834604c429494f2810702dc0318239000a020c40988e50ee60b340538913045e1d7c384853d1a2a14ccab988d4814f0d3c0024083822a020c7a6807b094216547994083800a0d3c08a877300c6020c740822f1bde14940824083800a14f42b3857c80c7029c03180d3010505f60008e6c81a70004736891100f6045c10281bf03620afc0c44063800201ec0318d3710b208d47604063814e018c041c8fb0002351c08a8d5b00f612842ca8d4c80c70004031873b00ce0fdc03d4063800201ec002826b0106376c2aa957f0376018c275408384b608e400080a704d6383c03d8117010600144a0886310d2237c422817d1e2e14f40698533053e3c72069c07b022e00fc06981e902a60bfe0ce804084d708d403d425b800201ec79088e5046a3572053c239000201ec002825b29ca243c7768e0b022e019c10280a72afe07144678dd51d7621ac4a08f0884b701ec00294c91a8108e603d8673000908d608b8083031108be296968512a5062608b8019040a00fc0c440a7921e01ec08b8019040a00fc0538189831251ac2608190832f04f402380552cc227d4101820d0702266c0cb823e840b019cb364105800a254c45d88df05d60cdc6e6400383d23c6a000c00100063a0205bc2a31ccd000e15180031ccd02ae9c58083815202ac2744003800a14f405b80030106546c2f685eb020a2e4c347814919b104160018e8c810700143b78e8c8007000c0418467119221ac0028105040a348c1a78eb11a6d04160418467103622ec464886b000a14f44888953080604146dc8533053e387a082c467119221ac2018031010620c43188671000a14f42f7834f1c06041411487572aca06742c3408388ce206c48a88bb119222a44188631016e001429e807b0fa608bc11a87c90bde0d4c1a683570682000c135820508ae017411c8dcf2122373408282cf0eae020cab283092a3603fc17f839f0f32358c20083bd1b8508e623388c91062001429e891113ee14cc14f8ed0840b001429e89111a3a08e4299829f1ab5000e03d8467103624543388911022e000c18486dd09f102de3218004800710140d3400180f600040258f3900090006001800106523752000c0b700065a0447388e1108e231c12d8e310be217bc19d8f09040a19540ce800108dd08162f88f09078a01046a040b78006148c19480b70a52081478143298006243c03d838305d62384463825b1c620e3c1948d40871f00142f885ef00ba53e42378f090c9e2e4a1c1c00506863a721aac005016e0d0c2ae8e9c816f01ec0028d071ba9000e00185250a5a0d5417588e1118e02da1aacdc700f60d5400242b3856600121aac355026e0aca1aac00506863aca159c3431101000e00188bb1036237cb4080b6800717b42f782b30a061404001860508ad0ace47088c7056602de233825b000a02dc1aa876f1eba36f42aa84f486ab01ec6f988e51c7e0ca608b8e28816f096c05b8d2706520cee7ae800485672384463825b016e001411c82b31aba3d7469342b384722384463825b000a0acc4568f5d11c90ace11c88e1118e096c03d82b3080a38fa159c2b300090af631e876f26f90ace3b786f309fa00920bec52d2d0101ee03d817d000a1eec26d407b82fa17ac5c2807b1af63a1c0fa8dc682fb01ec1028227000a190c3de86b90d3e05f2102c0050f7627ec00286431aaa24442f592610ea21b7437a833b0d9a0e3c54d8383040901ee4888191072a01ec0be80050f7621bc2f38de11222498410d82370c860a7c2d784710a2505f60be8d7b094612b4797407b800a155400289110d3e0af432182b30e124c1c2a483550b3e08dc03d89872c010ace00289110d3e0acc15ec6430f621bd435842b39222001415e83ef0976498434f864305661ef43d3823700f50fbe34f8643155e1ae215ec0051222355425e855b2d320fbc25d82bc872b1554002438f8f76153437886eb0ede10421c1c69d0f76153418f87a286730954346417d8bde17ac66b8339054637546bd85eb02fa0e0c78181f517090e0e0be80050a9a17ac00282a3067237546bd8b8503e61efc76d417d86720a8c6ea83831af600142f685eb071e045466c85d90bae05f47848395286e015456c80c718710e567768467119221ac00285eb0af21dcc75d89411c1651fcb508966871f0a8c1c18d7b0be217ac781838f198612e42528ef2871f0ce477080050be217b42f58cd9198629ac68881db2bc6088411e86431382268c30b84d300f214f42c3859f063d0e0e002892d121d0ce6733855d00090ca623380b71ab90bae38181350a110af600285ed0bd6) (q (ReplayFast.packedGroup 6 0x102013c3df056d007e055841702d2033413680cf004e007c3dd9701038e4c6a066c9df02d209b40ce80cf004e1cdc20b80cd25960cdcafb87bb27d25bac129810f192a062c65383ed186d033e0138417015605a43dd8226819b009c00f80190ce6135c3fc40ab8b6e009a000c0010d2102a6000885c80f3000442d4073a2e6425c0448fcb232e53dc6c58e3c80d70e4415c404b87ca19ac15c8afd1b7d009e0258027082e01ac0b489e706320d8a035c07302ee012c0358d570b0d01ce025806b004e105c00f8019044e082c09f8b9706c6176cb388c7900e6176c05540738082203434980b10b021ab435787ab0e8a01e412386cf0dc501ae0258027082e007c00c806b00822c4c4068073044e0d8cb2f92b70c8202c400586ad0dd625340c04073901a105c13f922d06b602c433186eb04a22522035c16913ce3fe41b1404b803e4b2c025817702d20cd40af806b28161bac1eb83b70e7901ae025801f02be312419a8021071a009c20b92cb00d601cc40696c503562b84b0c406b949601aa039c4170042012c00f815f004e0cd4afb84e718ae2b82035d0df1f96469c1668a348097012c20b8027044e008400f87ab02be1ab423b880d082e04fc1138139003e00643cc81e90df2131cb6286cd12a20b9403983c3149d012e20b813f004e089c09c8021003e1e640f4815f281601cc9048a5f09ce069c1e183711c562caa013c4172596009c025800b008e01241b1806b071a5614a0582b9034e2862035c0270096003c20b8047027e4cfc02483630016007c3cc81e9101a1f0c0af86ad027211dc37c96c500e61b2c36681028097009c20b801f2596012c1c6802100d604fc05485b1019a20341838003184e084c47f80d50c32108cb1894f52be61b340d381032681033620b806b027e009c00f80cc8153105c035813f00960084013801f01520336183891f184d02a64068f4f01cd01ce86f9097181e46a2035c04b004e105c00f92cb043205840bb81691892553c9f483b91256202c4418069852a01f4083404b804e105c025931f043205840bb816906b64cfc5ae85868097105c6af4027882e007c00c804b048a08f41258073004e01a4109822280d302a420b821907e2163c034896c804f01cc02580a9047a091420b801f0032009c10c8161066a26dc2c789e306ed009e1d583a900e6012c054823d048a105c00f8019027e088c19285d90bb6009c035814280e7012c125823d048a105c01f80470092286c7e3822303a65992025c417009601cc02384ee80e7007c00c80730096105c4dd80cd019e066407882190bb612d409f858101b619041bf841e81e3066420b970102ee15fa067c417047e08346af40cd831a0742025c3ab07520e2c1d583a909fe008420b801f027e12347e38373064652e422994fd02be0334025909b019e502c56d8c08819f203489c95330605033600f80192a9e033426393690605033656d940b183e0592039c8ff003f4b2c137801f01e2045c06780cd082e5bac0828db103b601cc6af84d500aa004c39787350e6e5b049fe810f2d3e26f460c8906821f2e342f4913480e7033420b826f2dd604140878db103b627cc07882370702007c088805525960ee409180730e6e0cdcb60832d0b0101ce07892cb003e03340828417046e09bcb75838100aa043c01081171f5201ca087c02110161cbc1d580e6820b03c420b801f04060fd413780cd022209e40bb8104819b007c078821d0bb6033c11b80cd0222114c35d810580aa15fa078c26f00aa0104326401f844a007c076c0131625007e08a80ed01e2004c00f958508f1007e08a810f020a39448d39197231a3f2c08d801f059a45cc092c02121bd046e018863100ba015407f8d1b2b5e148c2b0857e822b09bc09240f184de03c2082c26f01ba03c6078812482070adc0d3889e81df1b3c3a68c750161034e34f801300321abc3e080d30d9a261c248964902ea4a7cb10800d2456129a069c6af0d3e004c00c842513720f3c37c40ad911602c2055c6b708d603bc2c340a782562a9c4ee8cb1159a401c4af8901046250ea041cce115b22e146558c390ffa1b0411882d480f714f47044075862e1ae2001c07b00ea000c00980190ede1aa203dc773000501d637680030c860c7c34e88fc80073944009800311fe1bcc37680ab02be2a34408811b0161000e728800280c73e9411540058ef62a343a488dc8007000c4088fa10d9e252c0098681263e25740c393b9000a018c1b883e480c7004cabb81a70bfa0c0c44f83d3183d001600980031f421a049dc86cf12964c7c4ae81872aee00140d385fd176a018c1698bd107c60f4c1814063834e004c44f9154800b000c7d086cf002623fc7f140038dd6084400980190d06120a000c00102fa0af40024001800201ec002800300c6532477640638002000c002807500c60d3c6ed4063847200040018e0f1e42018c1178f1701063c742998a0c8107001429e8709258201d600080031e421cec031807b000a01d478e854d026e376c117829f1e2d01d600080031d823c8403182391c1e01d46ed853311e101d60008003000a01d429e807b2abe065c25080ad1e1d01d600080031e42018c11c8e0f03123c5a001c0a711ca018c151890f0472204c319808310b201d4081889500f60014069875f068a02dc48981290346104c42180ff0005) (ReplayFast.packedGroup 6 0x45c6e087c1020202f45eb86470d6a044434f811d17f5045e3e087bb02021ed4089809d2c66007c28c80552b0a247c0c8842117ae191cb0086b50a4e1a7c2718806813b007c08b811b013a044c3da87bb084102760ce809c82371eec3ab87c10b621e642a5854f0a32423c21e811b03e62e147888b74823746e47cf91b4822f007c28c80550b09045606b90528203004c00f810082271ed43d582550c761a3410886eb2c01044648f95850f8208dcb0086b505de1a7c75e82e68203035c56240e58d6e1d2421483e8817f109435b402b84220ce2008c63f1116004401540a1823a02fc2a585530a76017c366947b09a2091407c80e505be4a6405082450b561f8404c94bd1ca208f4110824b0026006402f8671277a26c4ae68b7114760dac567810102072b7456f8ad9159a2794556410189ca1a22072c0bf00be5bec36684928073415c82a905b0072408a05fcadb1ca214ec2a5805f023a5964a0d87e90fb61f8c05f855101ca1a045e68120817f544422e80bf001a16ac21c40e58fd20154728805f2c2e5732050c95d0b4e16ac12292bd153902468d291a32352437c01c909680bf39446e080e5022a31e449686452182222c005805f012207840818d6501421adc07d81110dea04048d241118dc63e4a080c0130202412a050c6452776222c005805f020602842bb8e5308f50286322888b001624b402f81030142039408986cd0026044423d85850cd206ac2a3411182060442089c0e503223b1c37c41118ada01d2048c6451116002c02f809102071edc3d6816f079215b421286cd2c01028638c86b108f615b418b409180be191444580110016222408a8ca501221adc6fb8e530b4e261c23d84790ada091c22886f50a8229ea048c69f0c8a222c0068495098600440058ca50c521edc1d3405f82261914445800d18f2222486092012776148c0728115125a0284081811100be18dc6c7879f1c5a24bc3e8886b12ae3d4c166901a80bf427c02f813102ae1dac4338117023602447c185891ada47ba08dcf65059a41da08bd4cb126e0bcc83b4111925a31e444480e52182044c08a80a102064eec29190910262044482f91d71fca07d431982cd11c5044629180e518f200e457889832435040e0888103204a12940c7954d21d9044681784ab094a4434aa69104820748040819081201618bc25584a50222553483c41039c5a18bc81684ab094a442caa691028143112c322888b001a31e490093bb0a460784050902b21e241fc88b91151b0e04c437e862f107e237c3e685050b1215846b682a12202432c04f84870205028690084630142424439491d523a604c451f87d10dfa18dc431886729e6237c48e87cd0a0a13743bf94c50eb64cbc47540a18142427c8fe907502622f3a050d20108c618dc08b8131014231543b5907310ce100a08bc22720320bcc0fc40a18dfa112c098925b1b0e5ab40aa82a703e236a4622819f0806102443183ff11be538c3e685050b1253146b688f320da028403c4113822a46ac08981152091044e08a84ab094a044a072c0e526f504562b3853b0609044e8ce954d234504461cc907b1c5a43ba050c05701420a32081c27d28a1039631f866108ba1a34005857529d1033e2168240812b007c35b404b8af615e4980400582062044067801300320e34002842f01ca025418b869d0d424dbc02540e58206033c0098019071a10bc0028811107a007c35981110a8e0384b198a8d167e4d143a4830f0c8e36ec5e4804b081617d45f080e508da083c14a849c8223033c081838d0e4a0ebc002c041071a040c067801f016231e4322881111121acc6fb8f350d42222c1af800f0009033e0678103871a20f417140cf80820e3408180b10cc6004c00c8767019e1a141c68041020602c4009801902220e343b386851022010408180b10cc6044c1be8332822701041c681030162198c342881106fa0e343b386850082040c0588663003e14846ba923a8223261c193832a819f0ad41c48a832be60844152945480d301041c6810301620e74020838d020602c43318069056a0e2454195f3083a09fc10881fd039d01a60b981610d0a007c03486cf1aea1c6a034c38d0026010408180b10e921dbc0b9866302c2262c0bb88110d0a0adc1998195090a033c0344103a45a0444408838d18f2040a088c38d022218fc9928ca282230e34b5b894e821f00549d141078c5e0b341b64105a34e0b3c7e541038ede1d9c1af8317084d03c6350827105d1039e8b98fcb212e463422191a281c31dec546874907c9036e0098389077220540d5406180c2134a06ac2470f1a10e2067c0130032051cafa86c9019d0336009801f01ad00e601c80cc819f0a1c21f8313146e15a42d140cd947e21a4422886311be1f443e685bf24b500fe066854d179a5394009803f077e033c37987d4819f53945e6863d0ede0dbc7ae8a78807f1dbcb18863d019e0334a728bcd06de14f45c985771eba28e400980f30aaa15347fc8359065e52f45e6835906de070451c865f0d96580cb18803f0dee044c04582ad04b900fe5e68a39002603cc1ac832f0cc200fc44b83db08ed00fe5e68a39002603cc1ac832f0382258400c80d5007e036c1f080e1016a026a06dc3d904b9035600982af07ba11da067c737019b004c3b78b9301e602ec32f866102925b04b2e40aba786)))) (q (q (ReplayFast.packedGroup 6 0x45cca7387792af1024e8d1803b23520144916918d0a56024a02dc05b21bd024e916918d003a437c1eb805a810f468c01d91a9245a46342958051245a463486f801d066a016e57d8d1480a300ec8d491a3003a014484b805b231a14ac091827f234d01de0678c2480b701440f5909680a300ec02895070221014601d91a9234614bc00e91a72a0e048a01dd1a3007601441ab8117212d014602891732346007486f8afb00b6425c03b922d231a0d0c8b2887310c6049c9cf83671eba44aa03bc0050aba463202dc01d1f96437c017805115f645cc0a581a301ce4dec8d3894110d220bcab2805f232d014601d91a3003a3f2c1a79097005a14b4098918d0c924dec1a49203066e469c8238021022a292c8b290df10ae38441408dd70c66218c43480a310660eec3c9807723364904aa9805f28f500ee00e803b00a2008414b8f5d10ad014601d91a3003a3f2c8b98afb020a0b0c1ab876f26f644ac84b918d03460d0432591f906ae425c8b991650e06391c1a9836508760e5a01dc03b212e15748c68d1506ae437a021d18d003a469c09180048077468c098801d1f9600b401d917303460554420876b1056219c02191a71a7e100c8c6950721bd010e00e82bd010e3f2a01dd1a300764634021937b234d010e01d918d2a0e437c324833722ca1c0c00e8fcb080618cc43195cf11be0454a8c936b234a24cc8cd403b9a2a049200ecbcd003a544400e94e5235200ec86f8637061a425c8b98045234e25043ae8867123a1374ab191a28077184c00ed173061a425c8c680eb000a469c021801d22ca00ec8d483b3075a44aa01dc30d212e03ac8c680050086010402a81c10076148c29692f7234603cc2cc82ae807746348d3803b0236593c074401d861a425c075918d000a00741a091a8803b4634186909701d6469c0028043007614dc08d83ad01d100160028455061a024a002c45501262e4486f863922e63f2c00e805b208e048425389650a9e04ac00f821b14964f840d2819d000a014446c829c82572b44099927e80b72e4422a8093234e437c01e804700b603640d780af06ea0c0a02dc01f04322fd48d285cd023500767e5805b00ba44ac8cb921b0dc619b40388455012604ac00e8055036e06345c789650d3e245c6ef829118a504ae2538303008e55dc1839380803b11540498b91234e437c01e8455243604ac4b2801d2346046c150852b24be0d0c8d4412b8a9e0f4c5c78219008e460c2649445002a027409d8abe81272e440499096824746347e58671006200848b981050235021604283672255046e8c6811b212e18c468a90df004245cc09191a9068245940978b731a7e06740208fca82471d7445e411ba31a18c422b8d15117e437c48e833f06ae45948d486ff00423b7c8b941178a5a541c8c64115a08e07cc1a49182822703ac088876f0c7a463408a91a2822318ec8d491a301d63f2c8c686350222044c0108115a1be14b468a9325052d044e8c691a30a5a04c47e582f122e504463ab8779051e45ca075d18d007603ac8d18101235218d4088875705fe29da088c0eb234604048d4918d0a5a077401d9603008225840ce81c10506162424b830312ca082450b40eb81d604063b7803f0d1d03ae7fc918d235214dc31a8bcd22e6077401d80eb25b2311c02080f322ca198c08840eba1be46345e691731ba6465c0a588730202218c30686170c32198c498912b01d6196c8b28365028e0bb435c4101a1be46344398869108a2e4c8d485370202468c020819d1a9204a4097916502231c54025932c82030bfc0ac4093a1be46344398869021a024c080410da34e45cc41790df02963f2c0738c09034627dc50392f7232e44ac2b3801d08f9040686f918d10e6219c48e81012352052c08687570222148c97b852d23461c24ab941119a2a4632086d0df231a21cc433891d234e04048d48865103a218c46f8639047654aca9491a30ac204c42968503021a238c30385bd0cf2469436e87508203469c8b9918d21be18e43ae84dd0a6e08ec8d1952b1811024e8d3917321be46344398867123a18e401d864f012646a43ae850f0a6e1c7c36e87990e31024e86f918d0202019c0208093033a003c0ac80b72345040630c91a721be463443988691182052c11d87572576148cab992f6810f55948cb4059a34e3f2c0d1802d22ca04bc0a5918d0c6234fc507852d0a464bdc8d491a30e1202141b28087232e016497f408791f2159ca9c9569099d02168b2812f231a34fc291814b25ee068c50791a90a5a468c3848353230614cc0168e7700ae0544420889b074a01663ab957280af068c016812f03e207b40f98057105220b4093889d06360e9442883a280af0214043805700b202a2075c367231a21cc4318931024e196c9cf91971ba6468a072c52321364c6414a409d813a01243e0843d00aa2c7a04ec18505de1eac3da809d00aa004c0728d96813b004c31d96010055012600f809d0202044c3e087b50f761e646e08111032213e402a84210baa153c29c8bd7211e191c0759601023254cc02482ef04e6103a088cdc1013a1f043d587bb0f3204442ea854f0a72423c07580d702f654cc21e8bd7030a01241e093b1023a2db48db40eba0b6414482a86fd01d5044604e810102261ed43dd842100aa2b6c08a409d82261ed43dd809d2c66007c28c80550b0e) (q (ReplayFast.packedGroup 6 0x1dd422f82168037001c8c6803b0a460004002800f235214c48d28537212e006c00e87750ef215e410b91731f6e323c034821b2d6e19745258726803b001c8c6803b0a460004002800f235214c48d28537212e58c434796032632165c23b400f8ede2e4c05d96c102921a3a002c03b003615ac00385230002001400781290046005c09e81470326425c00e9603193e463497b8537235213cc1bc401b8076001c291851d003604a400b8141027a15f400ec01d1f96425c016916500021dbc3bc8da5235200dc8b9953b21be2bec0ff912a8037001c291803b0a3a000400e93010e2258c416e82110ef2034407740058cc2159ca758475002e4c0430887112c6228c41084001800e000484b80050036010c8d4853700be4632021c01d1f96469c86f90970a4600ec20188690e1202dc0078f39021a4b0497b401b800e148c01d80050ace14748b28001212e469c00e8fcb006e37941a691730b22041404240058002469c003801d1f96001401b834d00360b3c8b94037a12e001c8d480510dd1006e0038001000a00747e591a7232e425c0168523007639dc1a6864b22e601cc0d189f70ac220b403d851d0ed604a48b2815106a6460c0f981f7208e015c901836700b244aa002d097234e437c319827b003a215c7e5919700ba111c016803b09f639dc201810b09da218c434886504c205340cf881b105e207440c840701be029404f80a88003469c0038523007600747e5804d21be215c017800122e600148c6804f006e465c00d80338eba5642000c34f235206f48d3804d21be18cc00e88570076001c7e58e77068e0cd48c1916508061bfc433891d0066159c021871d0f3a1e6c2018865103a271430186510ca60002021c5230eae1602019c01d1f96469c86f840310ca2074434882f10c6206c319802f04f6215c01d84fb1cee465c044810b088e0da41e28e4d121a101c3ac875b0d8a1a54000401b9e7246a2003c007212e006c019804f007614fc22d4033a34e0074021401b800e425c00e8fcb245a4634018803300da1d5c3b791a90c6a016c00d833f117e55bc8b2406d8066001c84b922d00b61904262405ba31a007402d4033803a3f2c0039097245a4634018834f069646a486f8713118621ac1a3918312fe24f468a904722aa0a5ca3c801500d9001e00e8fcb000e068c8b98021003a3f2c00381a322e600cc01d90df00f246340488d1480f3067429d950d024201f2019c01d1f96001c0d191730342067c01d84fb1cee469c01090df0126021c3b591970112100c08589c510c6206ca7c83c5296e038c47788f3107201e40198108810f021c8b2803b0ace469c00e8fcb000e068c8b9819d21be024c319891d181214ec2c187570ee653748d440878076159c8d3801d0a3a14ec021c1231811001e00e8fcb000e437c04391a90086041c8d34043815e00ec00e8fcb005a010c3b580070296055409791650252054c051851d0ad6033c57f85792572241c992838d0fde246a067c71505120a5c57d866306e20cc4315832f25e60b8424540a3a1be00ec00e853b0a7246348d28d1503ee028a057c007010e46a486f801d1f96041c31d91a681472bec1989182810f001c86f80430ed600747e5802d02aa054c0979165066e2bec68a833d231a460ca6481e6800f010c3b5801d1f9600b4003834102aa04bc8b24007807600740288123234e1904043801d1f9600b48d48051003622ec40d8123234e19048c6803b232e283c8b280070a3a2cec2b0857925024c948954007803a052c0288123234e19048d480430ed624747e5802d007614e48d280a3025a00848b984150eae15ec0a980070e3e2cf40fb86e68087010c049c8bf10ce00ec00e8fcb21be024c8d4853d0e1202bc3248403234e1dbc6ec868f0e72003c5c981492d8102be389918c8127437c45f8867003a3f2c0168a3f10ae0a5c57d87790616006a021c8bf003a3f2c016803b008646a46f2801b80364632043c591078e02c468640519bca00ea021c64b069a007402880430ede1052028c03b0a7a541a01dc01d0076148c02891a90aa2021c3258123234e1dbc04984148147055484b40938042021e00e8fcb007601448d48555212e00b42a88523010e469c42b811a810f00ec02891a90aaa1544089909680a300ec00e8fcb00a2021c86f829322e6024c2a99097147e215c14b87790615024e0438051007600742918c09003a3f2c86f829322e64634439809187ae0a5a043c7170076148c00e8c790246469c08890970a9e0c0c25380af14e101460288c7900a21c5c01d8523003a048c8d3811104fe425a028c867123a21a446087170076468c86f8051010e044484b854f234a129c1818d8f0466460a043c637003a3f2c0178867123a21a4422886311be468c37e803b0a46154c2a590971ab24692028c03b0a4600747e591a710ae254c8c685530a96024201dd1a3003a3f2c01d91a90dfa014486f802f0c6e021c84b81310a5e024c431886910ce237c422891d1396055c5cd858903d216fc3cc85e52349024e043909700a2437c01d91a9003a3f2c1498a3f22e6215c14b877906160442043c01d1f96014486f8087234e100c04391a7007646a48d1801d1f9621a446088891ee64632043c01d1f96014486f802f007646a48d1922d231a14ac0439165026a024c895829714160b5c431836711be) (ReplayFast.packedGroup 6 0x2c145ba40639476019400f806280cf1354567811d28f612fc0d340639ca60084136838d00aa0ea41da815f00d64cb403181a7159d019600f805500ca076c921801d03b2091451d838d02be29ec18081ad10763bbc79493af04ce4fdc66c40658a2e007c02b805500ca000434f8acf139e069a032c26d00aa0004567811d02d60edcb6a81a7139e01c4336920d0521014e307861f0d3e178a025c05700ce012c0008bcd0ef201940108013003218ec37586ad08ee014cb6a82ef2c62123c3c480d707862b0405a8fa280cf012c0008779036a070c02b80130d5a11dcb6a878909320072032c7792c06007c75b40578ef23fd2024c0551c420122029c65f26590126029804909aa1fa43ec947d002a01540098cfd0b0a0b043a788990322201c34f805719da080426f80451ad2191c1198275003628d202bc0130c2901263f4941b0091014e007805505c5011604e858e806b056c16582c91ec5008e011801f043d008e0f7805716a2014c2d888790b9e2ff40328ab9018a4a2406b8067207e035c3c489e90d5e00d40348023113e01144d1945880d31e2400080358d5a1abc3de880d006a1bcc12389b917e6057c0304067849e00ea02bc05316a221e42e7805717f9019602b8055160209640098c0717be2eb494493ad0192136445888b5115e2fe4476889310aa234c43b821505a2019c0e481e503f62f540a582d317721cdc0c28315053201a45f980651b06157c23f8455000e12ba034c789101615d43c38c0312ce1d045e340678026301c9d688b111da0154580809909f6142c601818314be158c3e793ca80cb13ec28594b71805014e2e48b50809b0174037403d8b0e014c5b54031806200f47c2404b8de6502a01fc145007d0116313822c808701140f0403f83361122016c0112ad9009e142811e804b010c20c4005a18201040258523004a00fc0dd8bcd06320014013916d211e2514020819d0e8e29b47ef81a722ea10142e989ec804f009c01f802d04ad012e0138025007e01040dd802d179a0c6400294430096095c59b404b808206740258055123630dc1b185d3077e27b2025c94516f6246c847916d1fbe45d2013c025007e010402a80f303762f3418c80050af615e43408a8d2886009c408843f0a8606e2013c0410af6510c012803f00aa03cc0dd8bcd06320014025860d0c22009a025cbcd004a001402083190376015400c8363077e012c15887c10d3e090c56d8a588097010402a857b2886009401f80f303762f3418c80050e322364013d311009606e2012cbcd0632001402081bb00aa006431d804d0ece1dd418b8027004a2782026c63b08be01040dd805506321a3cb01932d0de2197c4b18eb7079e0d84247825c80870f441af403f80822f3405c803f0c762ad201fc043003e37dc729804100aa258c5e6803f017225840dd8319000a0d7c191948f00ca06449c093c10cce02ac3f787e10099019600096ab023a02aca2f93c0808701040d9802d179a00fc2278319000a06ec02a801916aa12cc1b1403f80822f3418c8005037601544b086b7003e51ac01f958527820d8c206948f2702010a01fc01f008202e402a83190cce019c5f9402d863200145e680411476530ca39805503761edc3ec871911b22584021802d01564f040789380805b010402a80f3093d00961ea845f004a1d9c2124027805a1b92002c0050d6e009c0344005802601040e28019007e001401394e509ae258c03681cc800b009c3218041020201cc03286ed038a0644002805b05b101ce1fb81dd0032040402081c5004e539403284d700da1822032c1dd09f1009e020805500f6009c37a84f8804f190c020806500aa01ec03c81c500e6009c34e83af1fed009e142864307be009c6768c310536064203dc04100aa01e420280650c860714039828529ca135c7298ced039901ce142861900e60ae203cc06525f610140d487a70f620ec41ef87bd046e1eec3218097277201cc618825c80e7187c3858eb880d307749dc85570f7a08dc39782490f76190c860809712c606ec034805b0c1101a66a5825c809b01a40098acf00fe1bd402682470eaa2744370406d8026069c04b81b3038206ec4b080f321821a7c02d8c5305b21834308864300da15ec2a3804b00e60bec5f44073829e5aaa036c013058e1a7c4b0849718a6025c0d981c1037601a40ed95e3049a0a447cb93f1029e5aac2b9406997e6004c033cae300c34f6c81e405b8d5e01846298ac900b50186009800d016602b202dc01300321a7c3578aa309361b340bf96b109aa03340268081003e069c5f9857d00362b4439b93da80b312fc05840578f1217544fe40518ff659f2027c3ff04be172c2fd87cb277d013651d84f880930374000404780260252021c4f72412000201dc4f9000100de70e8384805b077400c88110d061a140798097061a1dbc3b38779005a1bbc25b850d01720b12016c0010d06077404b85790ece258434288110032135401686cd01aa026a016c1dd28e1008e34f86b90d6a1edc069401d89aa2b6cb7d9470803727b400d8c790ba1006e02489ed0c8e1ae434f89a714fd003e009949c800f1354050400580ce0182000c03b0002034401d80070a460004002800f2352463429b8531212e469400d8047003a58c4b298964803b4634003803b0a460004002800f235214dc84b8531234a))) (q (ReplayFast.packedGroup 6 0xf3200bc05f0016584c00ac005016100460c88000801f0004006c00d001e01542db400f801e00340c2800b013a10940088048801f002c007800d226e01540088015263e0b8c00b400f86c600340089137030a011c02a85872cee05e40c8800f0232103c06c8bc10795003e02a82e3000e1742006c00d002633740068047001e331c02a8aef09aa008c655400d801e13540068047005e006c02785cb13ba004c656401b96ea135400d400d808e135402a8029005a00340188af314862df2006c013001a32fa018c04700520154577802f002624a426a8601121622dc9108cb0805b004c5f8887b16b218845f24029805e011c26a8013291600a45f88b591776097c41b4029a91609dca57804709aa01540098029173a2bcc5b28b9f04ca00ca014d48b00aa004c014802d168d00a6a458277295e00c4a458277295e011c26a801319fe00a41bd85c3191100c626a825f00261b44300964d0d8631a41d086de805f011c26a801318762d6c12f802f176200c46198277295e522c6288c11006719d41c9403180aa2c5426a839b1e3d00be023800f16b6004c61d82f9104d00b602a8511163100a60098b9d18ce00c46504023924e1f2c61c8ce1011e3132006c4d5002630ec006801b87f6280a006c013173a003430d401789aa006c18040118022138400f841a8023002c0c2872f000e07740098011002e069c17e82110ece19043c5931f013a1094a528a410d32163200bc80b030a1cbc00993451a32202c08780e08023202c0c2872f002e0114123878b0f12107c270801f00aa2bbc33884d50026008c2838cd100ee0042011c01305ba001c21580e4802f138440581850e5e001c02a841715de008c6d08275083e2a34b1981a706a21d0c07083b105ee005c447850680470fac00384d5002619c410882dd0f121ebc072850719a200463618207127e32d2003c92d000d00360098c3b173a0fe465f400980160182003cdc1000e4304728800b008200340088c79277655ac29d8043004600d400490011f220b2c7ed400d800e430472886452776222c29d8c14800f31e49dd8007005a4304444805f1ca2002c291853b0a9655ac006802921d218940114029a40200cc0149117005e4462019d08120fe00be16780228053068c0149029222243f427882cf009900a60d18781050644542c4858b1ada440a003c02d11123944005937b01a2597c22e8c790022148c003800d0052443488390e7204e41ec88481a3094a0a0c87f85891ad900b6860800b051600b4017937b0022001c57d402f801600b41458624805b236c9dd80230a96001c017800b006600e401691fd002247d201cd1f7002247c2019d1cf0022471a016c6fd0c6e152c0038523005e22244d782930f32219c48e87210eae00cc8f990bd005a068ca7940338a96001c32285ad03ad00be017888900be394400582cd0c66015c46d93bb0a46152c01f804b00661bf401c829329c23b7a01cc28b211e00e406095ce80af0b34011403fa3a223c484f4033809600fc8478033216500fe13d8a3f007e218a025d1cb006647aa01fc44b02621e0440c805d238500d601a8b0280630b4c219959f03960fcc3e2884e804303e42a080f502c5002e0058001007e057a005c03f15b6012c039811d007e2b6c26a804100c637dc72980650a46015c01f80970d9a008400c81a7076e11345ab84cb01b600c4676836506e2115c382808d11761bfc093831d19ce0eec094945f0dc60adc0058c0a80af00fc02b4065807e2b6c03288110b0e015e9dc805680cb00fc56d811d0d9a5062031c03f15b6047436684d52d610106322800708b100fe01f8021001e015402080150026018c1129445000202f4023806f00ca1f8c1f38b6d1df62fc45ed8ba917a221d45da93812d11019600780550082018c1128e51004201bc2268047007e03fc0328c591f0e3f0c86b96912249019608780550082018c00982252c365114ac2835d056d018e01f8021002a004c03483c300c900fe00a801300c600fc034806700ca043c03580c300d900fe00986b700c6015402087b70f5a109403c9445004201540208013007e01bcb0d800118b20aa4b444079804201540208015047a01bc91d800101863164039406380c61a6c02a8041002a004c090862300d60192031c0470026018a039cacf0026297a037cb1300971bc4025406b804203f47eb83c324da07740358bf102ce12b41fe406b80d200540ee84cd00d2008400a838d001e019c03283c324da03f40ee80c300d6059c1fe806d095a3f5a036ccbb017d01ae00a806a80cf01a407e8021001e005402a84d5071a50340d38bf100ce01ae1e183eb17b6135421894b3177101a6023806280cf2bd45d38263174101960ee801509aa13341554063a8165614a4386b7002a018c46b82b680c750340d38b0680af015c406804b0a2e015440680010df21b34a38404b8ef20f3c025405780aa057c03380570042018c51d838d00aa1a7c034859d0b4a11dc06b851900ca2b3c0478c4480d3490c02b406780ae091453d806700ae018c51d81e50832012c02b81e51476015421a8a3b00c60dac20c80211df5019e1da8055071a28ec03180570392091453d8065086a572422885f905ea040c78882d51709015e729805700c628ec1c6805503860b6c0328acf00ce1b5c0d3406585f2023c0419347014e) (q (ReplayFast.packedGroup 4 0x33437980130016001459785191eb24134167903c802300440008003000e033437980130032002c24d86ad0d5e1bd4366820106c2109421d82e30ba1000e00880010dea1b34004800b003648e426980f9000e009c72980030fc20c4415d87871b2d000e01480090022006c36684d3047a092c0008e530006009c00386f50016110407c80f50de6004c00c82470046078c32386430b0e5544010803d004a1782014c0111ca6001c36680090036134c07c823d048a48e4009800b2afa0162001c0270022000400386f500161b34004801b09a603e41258013000659b42c280b10582032c2b4949f048e3aacade8b2a804f004436680090036134c07a80f90016004c00c815d000a289a00dc00500021bcc009869f08fe002c35c864719d62ea45598bf517de031c13485c70962014200bc00928f6004c00c80530d9a1abc3c4897502e1002600580092c26006c004801714e90026002800880471bd403a40098d9a0024005863b0de200acb6a869d084e00dc90d801a8013002c00486e30037001c05840098d9a005c00980190016075407d80f728c21a842b7856708e2486c1c3801b0dea16e4123852701160f6c32386431d3e2d140f18ceb0b522fcc0048ae3004e59ca00dc00b2dcd005e009801900161abc02f80170d9a001405880711cba) (ReplayFast.packedGroup 2 0x4001800b01da0014039800e800b077467581dd001a05b2001cadb00750006004800109aa04740018e530d9a1344a3d800724ae002c00a400380021354004811d0d9a004c00e84930032014c00586af101a1e2400b8477048e016c10040018002004451d8003003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35769 : (runProg 6 (evenMask 217) (s35769,get4 s35769 0) p35769).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h38 h84 h86 h88 h90 h100 h102 h108 h112 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35769 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3270 63),Z6871,(R u1 Z3 1)⟩,⟨Z695,(R Z4282 u86 86),Z695,Z695⟩,⟨(R Z1522 u26 26),(R Z5297 u84 84),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R Z2479 u44 44),Z6186,(R Z2479 u44 44),(R Z2479 u44 44)⟩⟩,⟨⟨(R Z163 u36 36),Z3540,Z7050,(R Z163 u36 36)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4644,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1873 38),(R (R Z5614 u36 36) u100 100),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2673 u36 36),(R (R Z6379 u24 24) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z366,Z3759,Z7268,Z366⟩,⟨(R Z1153 u24 24),(R (R Z4933 u84 84) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2104,Z5879,Z2104,Z2104⟩,⟨(R u49 Z2929 49),Z6554,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z518 15),Z4048,(R (R Z7514 u24 24) u88 88),(R u15 Z518 15)⟩,⟨Z1387,(R (R Z5150 u36 36) u100 100),Z1387,Z1387⟩,⟨(R (R u108 Z2291 108) u112 112),Z6052,(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨(R u63 Z3128 63),Z6748,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3324,(R (R Z6903 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z719,Z4340,Z719,Z719⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5352 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2535 113),Z6220,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3591,Z7104,(R u1 Z207 1)⟩,⟨Z927,(R Z4716 u112 112),Z927,Z927⟩,⟨(R u38 Z1929 38),Z5706,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6414,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R Z402 u88 88),Z3829,(R (R Z7307 u24 24) u88 88),(R Z402 u88 88)⟩,⟨(R Z1260 u26 26),Z4984,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2135,Z5962,Z2135,Z2135⟩,⟨(R Z2989 u26 26),Z6591,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z576,Z4114,(R (R Z7545 u24 24) u88 88),Z576⟩,⟨Z1414,(R (R Z5193 u84 84) u86 86),Z1414,Z1414⟩,⟨Z2339,Z6076,Z2339,Z2339⟩,⟨(R Z3198 u54 54),Z6769,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3413,(R (R Z6949 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R u79 Z746 79),(R (R Z4476 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1657 u88 88),(R (R Z5393 u86 86) u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2571 113),Z6292,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3639,Z7173,(R u38 Z256 38)⟩,⟨Z974,(R (R (R Z4789 u36 36) u86 86) u100 100),Z974,Z974⟩,⟨Z2010,(R (R Z5761 u36 36) u100 100),Z2010,Z2010⟩,⟨(R u63 Z2814 63),Z6459,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3873,Z7380,(R u65 Z447 65)⟩,⟨(R u90 Z1323 90),(R (R Z5019 u36 36) u100 100),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2167,Z5991,Z2167,Z2167⟩,⟨(R u63 Z3037 63),Z6658,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4174 u112 112),Z7651,(R u108 Z609 108)⟩,⟨Z1455,(R (R (R Z5237 u36 36) u84 84) u100 100),Z1455,Z1455⟩,⟨(R u38 Z2359 38),Z6110,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u118 Z3223 118),(R (R Z6794 u24 24) u88 88),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3467,Z6993,(R u65 Z115 65)⟩,⟨(R u15 Z763 15),(R (R Z4560 u36 36) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1763 u102 102),(R Z5490 u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2623 113),(R (R Z6359 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3699,(R (R Z7211 u24 24) u88 88),(R u15 Z308 15)⟩,⟨Z1064,Z4876,Z1064,Z1064⟩,⟨Z2040,(R (R (R Z5785 u36 36) u100 100) u112 112),Z2040,Z2040⟩,⟨(R (R Z2881 u24 24) u54 54),Z6500,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u90 Z491 90),(R Z3984 u84 84),(R (R Z7491 u24 24) u88 88),(R u90 Z491 90)⟩,⟨(R u90 Z1339 90),(R Z5086 u86 86),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2189,Z6026,Z2189,Z2189⟩,⟨(R Z3096 u44 44),Z6727,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4226 u84 84),Z7756,(R u79 Z658 79)⟩,⟨Z1494,(R Z5265 u84 84),Z1494,Z1494⟩,⟨(R Z2397 u112 112),Z6139,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3253 127),Z6835,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3274 63),Z6882,(R u1 Z18 1)⟩,⟨Z706,(R Z4294 u86 86),Z706,Z706⟩,⟨Z1530,(R (R Z5308 u84 84) u112 112),Z1530,Z1530⟩,⟨(R u49 Z2518 49),Z6194,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R Z167 u36 36),Z3555,Z7067,(R Z167 u36 36)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4660 u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1891,Z5651,Z1891,Z1891⟩,⟨(R Z2695 u84 84),(R (R Z6388 u24 24) u88 88),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R Z377 u24 24),Z3763,Z7274,(R Z377 u24 24)⟩,⟨Z1171,(R Z4939 u86 86),Z1171,Z1171⟩,⟨Z2109,(R (R Z5899 u24 24) u88 88),Z2109,Z2109⟩,⟨(R u113 Z2946 113),Z6559,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4056 u84 84),(R (R Z7521 u24 24) u88 88),(R u79 Z539 79)⟩,⟨Z1392,(R (R Z5155 u36 36) u100 100),Z1392,Z1392⟩,⟨Z2295,Z6059,Z2295,Z2295⟩,⟨(R u127 Z3153 127),Z6753,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨Z35,Z3351,Z6911,Z35⟩,⟨Z723,Z4360,Z723,Z723⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5360 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2539 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3604,Z7125,(R u65 Z221 65)⟩,⟨Z940,(R Z4751 u84 84),Z940,Z940⟩,⟨(R u38 Z1937 38),(R (R Z5712 u36 36) u100 100),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2744 113),Z6423,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z406,Z3842,(R (R Z7311 u24 24) u88 88),Z406⟩,⟨(R u90 Z1267 90),Z4990,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2143,Z5968,Z2143,Z2143⟩,⟨(R u90 Z2995 90),Z6604,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4126 u86 86),(R (R Z7551 u24 24) u88 88),(R Z590 u44 44)⟩,⟨(R u90 Z1423 90),(R (R (R (R Z5198 u36 36) u84 84) u86 86) u100 100),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2343,Z6085,Z2343,Z2343⟩,⟨Z3209,Z6776,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3432,(R (R Z6953 u24 24) u88 88),(R u65 Z67 65)⟩,⟨(R u79 Z750 79),(R Z4498 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5412 u86 86) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2575 113),Z6311,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3651,Z7181,(R u38 Z267 38)⟩,⟨Z984,(R Z4796 u86 86),Z984,Z984⟩,⟨Z2022,(R (R Z5767 u36 36) u100 100),Z2022,Z2022⟩,⟨(R u127 Z2834 127),Z6467,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z455,Z3878,Z7396,Z455⟩,⟨(R u90 Z1327 90),(R (R Z5057 u84 84) u86 86),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2172,Z5996,Z2172,Z2172⟩,⟨(R u127 Z3051 127),Z6670,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z618,Z4182,Z7670,Z618⟩,⟨Z1470,(R Z5244 u84 84),Z1470,Z1470⟩,⟨(R u38 Z2363 38),(R (R Z6116 u24 24) u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3235 63),(R (R Z6798 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3495,Z7000,(R u65 Z126 65)⟩,⟨(R u15 Z767 15),(R (R Z4572 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1787 u36 36),Z5508,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2634 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3716,Z7234,(R u15 Z320 15)⟩,⟨(R Z1074 u86 86),(R Z4905 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2050,(R Z5832 u112 112),Z2050,Z2050⟩,⟨(R (R Z2885 u24 24) u54 54),Z6519,(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨(R u90 Z497 90),Z4000,(R (R Z7498 u24 24) u88 88),(R u90 Z497 90)⟩,⟨Z1355,Z5116,Z1355,Z1355⟩,⟨(R u108 Z2218 108),Z6031,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3107 108),Z6733,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z671,(R (R Z4238 u84 84) u112 112),Z7767,Z671⟩,⟨Z1499,(R (R (R Z5270 u36 36) u84 84) u100 100),Z1499,Z1499⟩,⟨Z2401,Z6147,Z2401,Z2401⟩,⟨(R u127 Z3257 127),Z6844,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3295 127),Z6888,(R u65 Z22 65)⟩,⟨Z711,(R Z4302 u86 86),Z711,Z711⟩,⟨(R u90 Z1538 90),(R Z5326 u86 86),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2527 113),Z6200,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3572,(R (R Z7084 u24 24) u88 88),(R Z189 u100 100)⟩,⟨Z887,(R Z4680 u112 112),Z887,Z887⟩,⟨(R Z1918 u102 102),Z5661,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2699 u84 84) u100 100),(R (R Z6398 u24 24) u88 88),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨Z383,Z3773,Z7280,Z383⟩,⟨(R Z1179 u88 88),(R (R Z4948 u86 86) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2116,Z5931,Z2116,Z2116⟩,⟨(R u113 Z2955 113),Z6572,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4072,(R (R Z7527 u24 24) u88 88),(R u79 Z550 79)⟩,⟨Z1400,Z5177,Z1400,Z1400⟩,⟨Z2318,Z6064,Z2318,Z2318⟩,⟨(R u127 Z3164 127),Z6758,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3359,Z6917,(R u1 Z39 1)⟩,⟨(R u15 Z732 15),Z4440,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1628 u24 24),(R Z5371 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2544 49),Z6255,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3616,Z7136,(R u65 Z232 65)⟩,⟨Z963,(R (R Z4768 u84 84) u86 86),Z963,Z963⟩,⟨(R (R u38 Z1948 38) u54 54),(R (R Z5716 u36 36) u100 100),(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6434,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R u1 Z415 1),Z3854,(R (R Z7319 u24 24) u88 88),(R u1 Z415 1)⟩,⟨(R u90 Z1315 90),(R Z5008 u112 112),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2153,(R (R Z5976 u24 24) u88 88),Z2153,Z2153⟩,⟨(R u90 Z3006 90),Z6616,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z599,Z4140,(R (R Z7563 u24 24) u88 88),Z599⟩,⟨(R u90 Z1432 90),(R (R Z5207 u84 84) u86 86),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2348,Z6090,Z2348,Z2348⟩,⟨(R u118 Z3214 118),Z6781,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3452,Z6972,(R u65 Z71 65)⟩,⟨(R u79 Z754 79),(R (R Z4516 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5417 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2595 49),Z6326,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3672,Z7199,(R Z294 u86 86)⟩,⟨Z1023,(R Z4855 u112 112),Z1023,Z1023⟩,⟨Z2028,(R (R Z5771 u36 36) u100 100),Z2028,Z2028⟩,⟨(R u127 Z2846 127),Z6479,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z480 u26 26),Z3883,(R (R Z7402 u24 24) u88 88),(R Z480 u26 26)⟩,⟨(R u90 Z1331 90),(R (R (R Z5063 u36 36) u84 84) u100 100),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u108 Z2176 108),Z6003,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3062 127),Z6700,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4202 u84 84),Z7684,(R u15 Z633 15)⟩,⟨Z1480,(R (R (R Z5248 u36 36) u84 84) u100 100),Z1480,Z1480⟩,⟨Z2367,Z6124,Z2367,Z2367⟩,⟨(R u63 Z3242 63),(R (R Z6805 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3517,Z7026,(R u65 Z130 65)⟩,⟨(R u79 Z787 79),(R (R Z4584 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1808,(R (R Z5598 u36 36) u100 100),Z1808,Z1808⟩,⟨Z2647,(R (R Z6370 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u79 Z335 79),Z3722,Z7244,(R u79 Z335 79)⟩,⟨Z1084,Z4919,Z1084,Z1084⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z5847 u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u118 Z2896 118),Z6538,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4012 u36 36) u100 100),(R (R Z7504 u24 24) u88 88),(R u90 Z501 90)⟩,⟨Z1369,(R Z5134 u112 112),Z1369,Z1369⟩,⟨(R u108 Z2225 108),Z6036,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3112,Z6738,Z3112,Z3112⟩⟩,⟨⟨Z683,(R Z4248 u84 84),Z7819,Z683⟩,⟨Z1504,(R (R (R Z5274 u36 36) u84 84) u100 100),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6156,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),Z6852,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3317,Z6897,(R u65 Z26 65)⟩,⟨Z715,Z4320,Z715,Z715⟩,⟨(R Z1550 u86 86),(R Z5345 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2531 113),Z6208,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3579,(R (R Z7089 u24 24) u88 88),(R (R Z193 u84 84) u100 100)⟩,⟨Z917,Z4708,Z917,Z917⟩,⟨Z1923,(R (R (R Z5668 u36 36) u100 100) u112 112),Z1923,Z1923⟩,⟨(R u49 Z2719 49),Z6408,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z394,Z3799,Z7291,Z394⟩,⟨Z1248,Z4965,Z1248,Z1248⟩,⟨Z2130,Z5956,Z2130,Z2130⟩,⟨Z2968,Z6580,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z557 79),Z4092,(R (R Z7535 u24 24) u88 88),(R u79 Z557 79)⟩,⟨Z1404,(R Z5189 u112 112),Z1404,Z1404⟩,⟨Z2328,Z6070,Z2328,Z2328⟩,⟨Z3177,Z6764,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3395,(R (R Z6932 u24 24) u88 88),(R u1 Z43 1)⟩,⟨(R u79 Z742 79),Z4464,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1653 u88 88),(R (R (R (R Z5378 u36 36) u86 86) u100 100) u112 112),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2551 49),Z6267,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3620,Z7160,(R u65 Z239 65)⟩,⟨(R Z967 u84 84),(R (R Z4780 u84 84) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2004,(R Z5748 u112 112),Z2004,Z2004⟩,⟨(R u118 (R (R Z2804 u86 86) u102 102) 118),Z6454,(R u118 (R (R Z2804 u86 86) u102 102) 118),(R u118 (R (R Z2804 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u65 Z437 65),Z3863,Z7356,(R u65 Z437 65)⟩,⟨(R u90 Z1319 90),(R (R Z5013 u36 36) u100 100),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u108 Z2163 108),Z5984,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3012,Z6632,Z3012,Z3012⟩⟩,⟨⟨Z605,Z4160,Z7642,Z605⟩,⟨(R Z1445 u84 84),(R (R Z5218 u84 84) u112 112),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u38 Z2353 38),Z6103,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3219,Z6789,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3462,Z6979,(R u1 Z90 1)⟩,⟨(R u15 Z759 15),(R Z4538 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5465 u36 36) u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2607 49),(R (R Z6354 u24 24) u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3684,(R (R Z7205 u24 24) u88 88),(R (R Z298 u86 86) u102 102)⟩,⟨Z1045,(R (R (R Z4864 u36 36) u100 100) u112 112),Z1045,Z1045⟩,⟨(R u38 Z2033 38),(R (R (R Z5779 u36 36) u100 100) u112 112),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z2852 127),Z6494,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z485 u26 26),Z3976,(R (R Z7408 u24 24) u88 88),(R Z485 u26 26)⟩,⟨(R u90 Z1335 90),(R Z5072 u84 84),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2180,Z6014,Z2180,Z2180⟩,⟨Z3073,(R (R Z6717 u24 24) u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z647 79),(R Z4212 u84 84),Z7741,(R u79 Z647 79)⟩,⟨Z1490,(R Z5257 u84 84),Z1490,Z1490⟩,⟨Z2384,Z6134,Z2384,Z2384⟩,⟨(R u127 Z3249 127),Z6822,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z149,Z3531,Z7045,Z149⟩,⟨(R Z810 u112 112),Z4632,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R Z1814 u100 100),Z5606,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2669,(R (R Z6374 u24 24) u88 88),Z2669,Z2669⟩⟩,⟨⟨(R u79 Z344 79),Z3738,Z7254,(R u79 Z344 79)⟩,⟨Z1141,(R Z4926 u84 84),Z1141,Z1141⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R Z5869 u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R Z2910 u88 88),Z6544,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4034 u112 112),(R (R Z7509 u24 24) u88 88),(R u90 Z505 90)⟩,⟨Z1376,(R Z5144 u112 112),Z1376,Z1376⟩,⟨(R u108 Z2278 108),(R (R Z6046 u24 24) u88 88),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u108 Z3117 108),Z6742,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z691,(R Z4268 u86 86),Z7839,Z691⟩,⟨Z1514,(R (R Z5288 u84 84) u112 112),Z1514,Z1514⟩,⟨(R Z2475 u44 44),(R (R Z6178 u24 24) u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3266 63),Z6862,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3271 63),Z6873,(R u1 Z5 1)⟩,⟨Z702,(R Z4284 u86 86),Z702,Z702⟩,⟨(R Z1525 u26 26),(R (R Z5299 u84 84) u112 112),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2509 49),Z6187,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R Z164 u36 36),Z3542,(R (R Z7054 u24 24) u88 88),(R Z164 u36 36)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4648,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1874 38),(R (R Z5615 u36 36) u100 100),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2678,(R (R Z6380 u24 24) u88 88),Z2678,Z2678⟩⟩,⟨⟨(R Z374 u24 24),Z3760,Z7269,(R Z374 u24 24)⟩,⟨(R Z1154 u24 24),(R Z4934 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2105,Z5883,Z2105,Z2105⟩,⟨(R u49 Z2932 49),Z6555,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z519 15),Z4050,(R (R Z7515 u24 24) u88 88),(R u15 Z519 15)⟩,⟨Z1388,(R (R Z5152 u36 36) u100 100),Z1388,Z1388⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6054,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u63 Z3140 63),Z6749,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3325,Z6905,(R u65 Z31 65)⟩,⟨Z720,Z4344,Z720,Z720⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5353 u36 36) u86 86) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2536 113),Z6222,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3595,Z7108,(R u1 Z211 1)⟩,⟨Z934,(R Z4718 u112 112),Z934,Z934⟩,⟨(R u38 Z1931 38),Z5707,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2738 113),Z6416,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3830,(R (R Z7308 u24 24) u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1262 90),(R Z4987 u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2136,Z5963,Z2136,Z2136⟩,⟨(R Z2990 u26 26),Z6598,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z579,Z4116,(R (R Z7546 u24 24) u88 88),Z579⟩,⟨(R Z1415 u26 26),(R (R Z5195 u84 84) u86 86),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2340,Z6078,Z2340,Z2340⟩,⟨Z3200,Z6771,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3417,(R (R Z6950 u24 24) u88 88),(R u65 Z64 65)⟩,⟨(R u79 Z747 79),Z4482,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1659,(R (R Z5399 u86 86) u112 112),Z1659,Z1659⟩,⟨(R u118 (R u113 Z2572 113) 118),(R (R Z6294 u24 24) u88 88),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨Z261,Z3641,(R (R Z7174 u24 24) u88 88),Z261⟩,⟨Z978,(R Z4791 u86 86),Z978,Z978⟩,⟨Z2015,(R (R (R Z5764 u36 36) u100 100) u112 112),Z2015,Z2015⟩,⟨(R u63 Z2815 63),Z6460,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3874,Z7385,(R u65 Z449 65)⟩,⟨(R u90 Z1324 90),Z5040,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2168,Z5992,Z2168,Z2168⟩,⟨(R u127 Z3045 127),Z6659,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4176 u112 112),Z7656,(R u108 Z610 108)⟩,⟨Z1456,(R Z5240 u84 84),Z1456,Z1456⟩,⟨Z2360,Z6111,Z2360,Z2360⟩,⟨Z3226,(R (R Z6795 u24 24) u88 88),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3488,Z6994,(R u65 Z116 65)⟩,⟨(R u15 Z764 15),(R (R Z4562 u36 36) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1765,Z5491,Z1765,Z1765⟩,⟨(R u113 Z2624 113),(R (R Z6360 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3703,(R (R Z7212 u24 24) u88 88),(R u15 Z309 15)⟩,⟨(R Z1070 u86 86),(R Z4885 u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u38 Z2044 38),(R (R Z5786 u36 36) u100 100),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R (R Z2882 u24 24) u54 54),Z6504,(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨Z492,(R Z3986 u86 86),(R (R Z7493 u24 24) u88 88),Z492⟩,⟨(R u90 Z1340 90),(R (R Z5092 u36 36) u100 100),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R Z2212 u44 44),Z6027,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3099,Z6728,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z659 79),(R Z4228 u84 84),Z7758,(R u79 Z659 79)⟩,⟨Z1495,(R Z5266 u84 84),Z1495,Z1495⟩,⟨(R (R Z2398 u102 102) u112 112),Z6140,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3254 127),Z6836,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3291 127),Z6884,(R u65 Z19 65)⟩,⟨Z707,(R Z4296 u86 86),Z707,Z707⟩,⟨(R u90 Z1532 90),(R (R Z5309 u84 84) u112 112),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2524 49),Z6195,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z172,Z3557,(R (R Z7068 u24 24) u88 88),Z172⟩,⟨Z864,Z4664,Z864,Z864⟩,⟨Z1897,(R (R Z5653 u36 36) u100 100),Z1897,Z1897⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R Z6390 u24 24) u88 88),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R Z378 u24 24),Z3764,Z7275,(R Z378 u24 24)⟩,⟨Z1174,(R Z4940 u86 86),Z1174,Z1174⟩,⟨Z2110,Z5915,Z2110,Z2110⟩,⟨(R u113 Z2947 113),Z6566,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4058 u86 86),(R (R Z7523 u24 24) u88 88),(R u79 Z543 79)⟩,⟨Z1393,(R (R Z5156 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2300,Z6060,Z2300,Z2300⟩,⟨(R u127 Z3154 127),Z6754,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3352,Z6913,(R u1 Z36 1)⟩,⟨(R u15 Z727 15),Z4424,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5361 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2540 113),(R (R Z6240 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3613,Z7131,(R u65 Z225 65)⟩,⟨Z941,Z4757,Z941,Z941⟩,⟨(R u38 Z1939 38),(R (R (R Z5713 u36 36) u100 100) u112 112),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2745 113),Z6424,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3847,(R (R Z7313 u24 24) u88 88),(R u1 Z408 1)⟩,⟨(R u90 Z1268 90),Z4991,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2144,Z5970,Z2144,Z2144⟩,⟨(R u90 Z2998 90),Z6607,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4128 u86 86),(R (R Z7553 u24 24) u88 88),(R Z591 u44 44)⟩,⟨(R u90 Z1424 90),(R (R Z5201 u84 84) u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2344,Z6086,Z2344,Z2344⟩,⟨(R u118 Z3211 118),Z6778,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3434,(R (R Z6955 u24 24) u88 88),(R u65 Z68 65)⟩,⟨(R u79 Z751 79),(R Z4500 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5413 u86 86) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2576 113),Z6312,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z268,Z3661,Z7184,Z268⟩,⟨Z985,(R (R Z4839 u36 36) u100 100),Z985,Z985⟩,⟨Z2024,(R (R Z5768 u36 36) u100 100),Z2024,Z2024⟩,⟨(R u127 Z2837 127),Z6470,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z459,Z3880,(R (R Z7399 u24 24) u88 88),Z459⟩,⟨(R u90 Z1328 90),(R Z5060 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u108 Z2173 108),Z5998,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3056 127),Z6672,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4188,Z7674,(R u15 Z621 15)⟩,⟨Z1471,(R Z5245 u84 84),Z1471,Z1471⟩,⟨Z2364,Z6118,Z2364,Z2364⟩,⟨(R u63 Z3238 63),(R (R Z6799 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3496,Z7009,(R u65 Z127 65)⟩,⟨(R u15 Z768 15),(R (R (R Z4574 u36 36) u100 100) u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1788 u36 36),Z5587,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2635 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3718,Z7235,(R u79 Z328 79)⟩,⟨Z1075,Z4910,Z1075,Z1075⟩,⟨(R Z2055 u36 36),Z5835,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u118 Z2886 118),Z6534,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z498,Z4002,(R (R Z7501 u24 24) u88 88),Z498⟩,⟨Z1356,Z5125,Z1356,Z1356⟩,⟨(R u108 Z2219 108),Z6032,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3108,(R (R Z6734 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨Z676,(R (R Z4240 u84 84) u112 112),Z7783,Z676⟩,⟨Z1500,(R (R (R Z5271 u36 36) u84 84) u100 100),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6148,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3258 127),Z6845,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3297 127),Z6890,(R u65 Z23 65)⟩,⟨Z712,(R Z4304 u86 86),Z712,Z712⟩,⟨(R u90 Z1539 90),(R Z5340 u86 86),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2528 113),Z6203,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3575,(R (R Z7085 u24 24) u88 88),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z888 u26 26),Z4684,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1919 u102 102),(R (R Z5664 u36 36) u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2700,(R (R Z6399 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨Z386,Z3774,Z7282,Z386⟩,⟨(R Z1180 u88 88),(R Z4950 u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2121,Z5939,Z2121,Z2121⟩,⟨(R u113 Z2956 113),Z6575,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4078,(R (R Z7528 u24 24) u88 88),(R u79 Z551 79)⟩,⟨Z1401,(R Z5179 u112 112),Z1401,Z1401⟩,⟨Z2319,Z6066,Z2319,Z2319⟩,⟨(R u127 Z3165 127),Z6760,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3378,(R (R Z6918 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R u15 Z737 15),Z4452,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1629,(R Z5372 u86 86),Z1629,Z1629⟩,⟨(R u49 Z2545 49),Z6256,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3617,Z7141,(R u65 Z233 65)⟩,⟨(R Z964 u84 84),(R (R (R Z4774 u36 36) u84 84) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1977,(R Z5728 u112 112),Z1977,Z1977⟩,⟨(R u118 (R Z2801 u86 86) 118),Z6435,(R u118 (R Z2801 u86 86) 118),(R u118 (R Z2801 u86 86) 118)⟩⟩,⟨⟨(R u1 Z420 1),Z3858,Z7336,(R u1 Z420 1)⟩,⟨(R u90 Z1316 90),Z5009,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2154,Z5978,Z2154,Z2154⟩,⟨(R u90 Z3007 90),Z6619,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u108 Z600 108),Z4142,(R (R Z7565 u24 24) u88 88),(R u108 Z600 108)⟩,⟨(R u90 Z1433 90),(R Z5211 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2349,Z6091,Z2349,Z2349⟩,⟨Z3215,Z6782,Z3215,Z3215⟩⟩⟩,⟨⟨⟨Z87,Z3454,Z6975,Z87⟩,⟨(R u79 Z755 79),Z4522,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5436,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2596 49),Z6334,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3677,(R (R Z7202 u24 24) u88 88),(R Z295 u102 102)⟩,⟨Z1025,(R (R Z4860 u36 36) u100 100),Z1025,Z1025⟩,⟨Z2029,(R (R Z5772 u36 36) u100 100),Z2029,Z2029⟩,⟨(R u127 Z2847 127),Z6482,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z482 u26 26),Z3885,(R (R Z7403 u24 24) u88 88),(R Z482 u26 26)⟩,⟨(R u90 Z1332 90),(R Z5066 u84 84),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u108 Z2177 108),Z6006,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3063 127),Z6713,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4204 u84 84),Z7727,(R u15 Z634 15)⟩,⟨Z1481,(R Z5251 u84 84),Z1481,Z1481⟩,⟨(R u38 Z2368 38),Z6130,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3244 63),Z6812,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨Z139,Z3521,Z7031,Z139⟩,⟨(R u79 Z789 79),(R (R Z4588 u36 36) u100 100),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1809,Z5601,Z1809,Z1809⟩,⟨Z2656,(R (R Z6371 u24 24) u88 88),Z2656,Z2656⟩⟩,⟨⟨(R u79 Z340 79),Z3724,Z7245,(R u79 Z340 79)⟩,⟨Z1093,Z4920,Z1093,Z1093⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5849 u112 112),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u118 Z2897 118),Z6539,(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R u90 Z502 90),Z4020,(R (R Z7505 u24 24) u88 88),(R u90 Z502 90)⟩,⟨Z1370,Z5136,Z1370,Z1370⟩,⟨Z2241,Z6040,Z2241,Z2241⟩,⟨(R u108 Z3113 108),Z6739,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z688,(R Z4262 u86 86),Z7827,Z688⟩,⟨Z1508,(R (R (R Z5275 u36 36) u84 84) u100 100),Z1508,Z1508⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6159,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3263 127),Z6855,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3318,Z6898,(R u65 Z27 65)⟩,⟨Z716,Z4324,Z716,Z716⟩,⟨Z1553,(R Z5347 u86 86),Z1553,Z1553⟩,⟨(R u113 Z2532 113),Z6211,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z194,Z3582,(R (R Z7091 u24 24) u88 88),Z194⟩,⟨Z922,(R Z4710 u112 112),Z922,Z922⟩,⟨(R u38 Z1925 38),(R (R Z5671 u36 36) u100 100),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6410,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z397,Z3800,(R (R Z7293 u24 24) u88 88),Z397⟩,⟨(R Z1256 u26 26),Z4979,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2131,Z5958,Z2131,Z2131⟩,⟨Z2977,Z6586,Z2977,Z2977⟩⟩,⟨⟨Z562,Z4104,(R (R Z7539 u24 24) u88 88),Z562⟩,⟨Z1411,Z5190,Z1411,Z1411⟩,⟨Z2329,Z6071,Z2329,Z2329⟩,⟨Z3184,(R (R Z6765 u24 24) u88 88),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3397,(R (R Z6946 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R u79 Z743 79),Z4468,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1654 u88 88),(R (R (R Z5379 u36 36) u86 86) u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6272,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨Z244,Z3632,Z7162,Z244⟩,⟨Z969,(R Z4781 u84 84),Z969,Z969⟩,⟨Z2006,(R Z5749 u112 112),Z2006,Z2006⟩,⟨(R u118 (R (R Z2805 u86 86) u102 102) 118),Z6455,(R u118 (R (R Z2805 u86 86) u102 102) 118),(R u118 (R (R Z2805 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u65 Z440 65),Z3864,Z7359,(R u65 Z440 65)⟩,⟨(R u90 Z1320 90),(R (R Z5014 u36 36) u100 100),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u108 Z2164 108),Z5986,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3018,Z6639,Z3018,Z3018⟩⟩,⟨⟨(R u108 Z606 108),Z4164,Z7645,(R u108 Z606 108)⟩,⟨Z1447,(R Z5221 u84 84),Z1447,Z1447⟩,⟨(R u38 Z2356 38),Z6104,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u118 Z3220 118),Z6790,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3463,Z6981,(R u1 Z91 1)⟩,⟨(R u15 Z760 15),Z4542,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5466 u36 36) u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2610 49),(R (R Z6355 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3689,(R (R Z7206 u24 24) u88 88),(R (R Z299 u86 86) u102 102)⟩,⟨Z1046,(R (R Z4865 u36 36) u100 100),Z1046,Z1046⟩,⟨(R u38 Z2034 38),(R (R Z5782 u36 36) u100 100),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2855,Z6495,Z2855,Z2855⟩⟩,⟨⟨Z486,Z3978,(R (R Z7410 u24 24) u88 88),Z486⟩,⟨(R u90 Z1336 90),(R (R (R Z5078 u36 36) u86 86) u100 100),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2181,Z6015,Z2181,Z2181⟩,⟨Z3082,Z6719,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4214 u36 36) u84 84) u100 100),Z7744,(R u79 Z648 79)⟩,⟨Z1491,(R (R (R Z5258 u36 36) u84 84) u100 100),Z1491,Z1491⟩,⟨Z2393,Z6135,Z2393,Z2393⟩,⟨(R u127 Z3250 127),Z6823,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z155,Z3533,Z7046,Z155⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4634 u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1815 u100 100),Z5607,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2670 u36 36),(R (R Z6375 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u79 Z346 79),Z3739,Z7256,(R u79 Z346 79)⟩,⟨Z1142,(R (R (R Z4927 u36 36) u84 84) u100 100),Z1142,Z1142⟩,⟨Z2083,(R Z5870 u112 112),Z2083,Z2083⟩,⟨Z2912,Z6546,Z2912,Z2912⟩⟩,⟨⟨Z507,(R Z4036 u112 112),(R (R Z7511 u24 24) u88 88),Z507⟩,⟨Z1381,Z5146,Z1381,Z1381⟩,⟨(R u108 Z2284 108),(R (R Z6047 u24 24) u88 88),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3119,Z6744,Z3119,Z3119⟩⟩,⟨⟨Z692,(R Z4270 u86 86),Z7841,Z692⟩,⟨Z1515,(R Z5291 u84 84),Z1515,Z1515⟩,⟨(R Z2476 u44 44),(R (R Z6179 u24 24) u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3267 63),Z6863,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3272 63),Z6878,(R u1 Z9 1)⟩,⟨Z704,(R Z4288 u86 86),Z704,Z704⟩,⟨(R u90 Z1527 90),(R (R Z5303 u84 84) u112 112),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2511 49),Z6188,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R Z165 u36 36),Z3543,Z7058,(R Z165 u36 36)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4656,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1875 38),Z5636,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2684,(R (R Z6386 u24 24) u88 88),Z2684,Z2684⟩⟩,⟨⟨Z375,Z3761,Z7271,Z375⟩,⟨Z1167,(R Z4935 u84 84),Z1167,Z1167⟩,⟨Z2107,Z5887,Z2107,Z2107⟩,⟨(R u113 Z2940 113),Z6556,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z530 15),Z4052,(R (R Z7518 u24 24) u88 88),(R u15 Z530 15)⟩,⟨Z1389,(R (R (R Z5153 u36 36) u100 100) u112 112),Z1389,Z1389⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),Z6056,(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨(R u127 Z3151 127),(R (R Z6750 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3327,Z6906,(R u65 Z32 65)⟩,⟨Z721,Z4348,Z721,Z721⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5356 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2537 113),Z6223,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3596,Z7112,(R u1 Z212 1)⟩,⟨Z935,Z4724,Z935,Z935⟩,⟨(R u38 Z1933 38),(R (R Z5709 u36 36) u100 100),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2739 113),Z6418,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z404 u88 88),Z3831,(R (R Z7309 u24 24) u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1264 90),Z4988,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2141,Z5964,Z2141,Z2141⟩,⟨(R Z2991 u26 26),Z6600,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4122 u84 84),(R (R Z7548 u24 24) u88 88),(R Z588 u44 44)⟩,⟨(R Z1418 u26 26),(R (R Z5196 u84 84) u86 86),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2341,Z6079,Z2341,Z2341⟩,⟨(R Z3201 u54 54),Z6772,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3418,(R (R Z6951 u24 24) u88 88),(R u65 Z65 65)⟩,⟨(R u79 Z748 79),Z4484,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5400 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R (R Z6295 u24 24) u88 88),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R u38 Z262 38),Z3642,Z7176,(R u38 Z262 38)⟩,⟨Z979,(R Z4792 u86 86),Z979,Z979⟩,⟨Z2016,(R (R Z5765 u36 36) u100 100),Z2016,Z2016⟩,⟨(R u63 Z2820 63),Z6462,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3875,Z7387,(R u65 Z450 65)⟩,⟨(R u90 Z1325 90),(R Z5052 u112 112),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2169,Z5994,Z2169,Z2169⟩,⟨(R u127 Z3049 127),Z6660,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u108 Z611 108),Z4178,Z7660,(R u108 Z611 108)⟩,⟨Z1464,(R Z5241 u84 84),Z1464,Z1464⟩,⟨Z2361,(R (R Z6114 u24 24) u88 88),Z2361,Z2361⟩,⟨(R u63 Z3232 63),(R (R Z6796 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3489,Z6995,(R u65 Z117 65)⟩,⟨(R u15 Z765 15),(R (R Z4564 u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1785,Z5492,Z1785,Z1785⟩,⟨(R u113 Z2632 113),(R (R Z6362 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3704,(R (R Z7214 u24 24) u88 88),(R u15 Z314 15)⟩,⟨(R Z1071 u86 86),Z4886,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u38 Z2045 38),(R Z5819 u112 112),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R (R Z2883 u24 24) u54 54),Z6507,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R u90 Z495 90),(R Z3988 u86 86),(R (R Z7494 u24 24) u88 88),(R u90 Z495 90)⟩,⟨Z1341,Z5101,Z1341,Z1341⟩,⟨(R Z2214 u44 44),Z6028,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3100 108),Z6730,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4232 u84 84),Z7763,(R u79 Z660 79)⟩,⟨Z1496,(R Z5267 u84 84),Z1496,Z1496⟩,⟨(R Z2399 u102 102),Z6143,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3255 127),Z6838,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3292 127),Z6886,(R u65 Z20 65)⟩,⟨Z708,(R (R Z4298 u86 86) u112 112),Z708,Z708⟩,⟨(R u90 Z1533 90),(R (R (R Z5317 u36 36) u86 86) u100 100),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2525 113),Z6196,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z178,Z3559,Z7079,Z178⟩,⟨(R Z885 u26 26),Z4672,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1911,Z5656,Z1911,Z1911⟩,⟨(R (R Z2697 u84 84) u100 100),(R (R Z6391 u24 24) u88 88),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R Z379 u24 24),Z3765,Z7277,(R Z379 u24 24)⟩,⟨(R Z1176 u88 88),(R Z4941 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2113,Z5918,Z2113,Z2113⟩,⟨(R u113 Z2952 113),Z6568,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4060 u86 86),(R (R Z7524 u24 24) u88 88),(R u79 Z544 79)⟩,⟨Z1394,Z5173,Z1394,Z1394⟩,⟨Z2313,Z6062,Z2313,Z2313⟩,⟨(R u127 Z3162 127),Z6756,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3355,Z6914,(R u1 Z37 1)⟩,⟨(R u15 Z728 15),Z4426,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1606,(R (R (R Z5363 u36 36) u86 86) u100 100),Z1606,Z1606⟩,⟨Z2541,Z6244,Z2541,Z2541⟩⟩,⟨⟨(R u65 Z226 65),Z3614,Z7133,(R u65 Z226 65)⟩,⟨Z960,(R (R Z4758 u36 36) u100 100),Z960,Z960⟩,⟨(R u38 Z1942 38),(R (R Z5714 u36 36) u100 100),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u118 Z2781 118),Z6426,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u1 Z411 1),Z3848,(R (R Z7316 u24 24) u88 88),(R u1 Z411 1)⟩,⟨Z1273,(R (R Z4992 u36 36) u100 100),Z1273,Z1273⟩,⟨Z2145,(R (R Z5974 u24 24) u88 88),Z2145,Z2145⟩,⟨(R u90 Z3001 90),Z6608,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z594,Z4132,(R (R Z7556 u24 24) u88 88),Z594⟩,⟨Z1426,(R (R (R Z5204 u84 84) u86 86) u112 112),Z1426,Z1426⟩,⟨Z2345,Z6087,Z2345,Z2345⟩,⟨(R u118 Z3212 118),(R (R Z6779 u24 24) u88 88),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3437,(R (R Z6956 u24 24) u88 88),(R u65 Z69 65)⟩,⟨(R u79 Z752 79),Z4502,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5414 u86 86) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2577 113),Z6314,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z275,Z3666,Z7185,Z275⟩,⟨Z986,(R (R Z4849 u36 36) u100 100),Z986,Z986⟩,⟨Z2025,(R (R Z5769 u36 36) u100 100),Z2025,Z2025⟩,⟨(R u127 Z2840 127),Z6472,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z463,Z3881,(R (R Z7400 u24 24) u88 88),Z463⟩,⟨(R u90 Z1329 90),(R Z5061 u84 84),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u108 Z2174 108),Z5999,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3057 127),Z6691,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4190 u84 84) u86 86),Z7677,(R u15 Z622 15)⟩,⟨Z1478,(R Z5246 u84 84),Z1478,Z1478⟩,⟨(R u38 Z2365 38),Z6119,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3239 63),(R (R Z6802 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3498,Z7012,(R u65 Z128 65)⟩,⟨(R u79 Z785 79),(R (R (R Z4576 u36 36) u100 100) u112 112),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1789 u36 36),Z5591,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2636 113),(R (R Z6367 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3719,Z7240,(R u79 Z331 79)⟩,⟨Z1081,(R (R Z4911 u36 36) u100 100),Z1081,Z1081⟩,⟨Z2066,(R Z5839 u112 112),Z2066,Z2066⟩,⟨(R u118 Z2888 118),Z6535,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R u90 Z499 90),Z4004,(R (R Z7502 u24 24) u88 88),(R u90 Z499 90)⟩,⟨Z1364,(R (R Z5128 u36 36) u100 100),Z1364,Z1364⟩,⟨(R u108 Z2223 108),Z6034,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3109 108),Z6735,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z677,(R Z4244 u84 84),Z7799,Z677⟩,⟨Z1502,(R (R (R Z5272 u36 36) u84 84) u100 100),Z1502,Z1502⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6154,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),Z6847,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3299 127),Z6891,(R u65 Z24 65)⟩,⟨Z713,(R Z4306 u86 86),Z713,Z713⟩,⟨Z1542,(R Z5341 u86 86),Z1542,Z1542⟩,⟨(R u113 Z2529 113),Z6204,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3577,(R (R Z7087 u24 24) u88 88),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z889 u26 26),(R Z4696 u112 112),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z1920 u102 102),(R (R Z5665 u36 36) u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2717 49),(R (R Z6400 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z390,Z3793,Z7287,Z390⟩,⟨Z1181,(R Z4951 u86 86),Z1181,Z1181⟩,⟨Z2122,Z5954,Z2122,Z2122⟩,⟨(R u113 Z2958 113),Z6578,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4080,(R (R Z7530 u24 24) u88 88),(R u79 Z555 79)⟩,⟨Z1402,(R Z5183 u112 112),Z1402,Z1402⟩,⟨Z2326,Z6067,Z2326,Z2326⟩,⟨(R u127 Z3166 127),Z6761,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3392,Z6920,(R u1 Z41 1)⟩,⟨(R u15 Z739 15),(R Z4456 u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1630 u24 24),(R (R (R Z5374 u36 36) u86 86) u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2549 49),Z6260,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3618,Z7149,(R u65 Z237 65)⟩,⟨(R Z965 u84 84),(R Z4776 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2001,(R Z5734 u112 112),Z2001,Z2001⟩,⟨(R u118 (R (R Z2802 u86 86) u102 102) 118),Z6438,(R u118 (R (R Z2802 u86 86) u102 102) 118),(R u118 (R (R Z2802 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u1 Z426 1),Z3860,Z7340,(R u1 Z426 1)⟩,⟨(R u90 Z1317 90),Z5010,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2155,Z5982,Z2155,Z2155⟩,⟨(R u90 Z3009 90),Z6628,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u108 Z601 108),Z4146,Z7633,(R u108 Z601 108)⟩,⟨(R u90 Z1436 90),(R (R (R Z5212 u36 36) u84 84) u100 100),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u38 Z2350 38),Z6098,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u118 Z3217 118),Z6783,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩⟩,⟨⟨⟨Z88,Z3456,Z6976,Z88⟩,⟨(R u79 Z757 79),Z4530,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1712,Z5447,Z1712,Z1712⟩,⟨(R u49 Z2597 49),(R (R Z6350 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3680,(R (R Z7203 u24 24) u88 88),(R (R Z296 u86 86) u102 102)⟩,⟨Z1031,(R (R Z4861 u36 36) u100 100),Z1031,Z1031⟩,⟨Z2030,(R (R Z5773 u36 36) u100 100),Z2030,Z2030⟩,⟨(R u127 Z2849 127),Z6483,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z483 u26 26),Z3886,(R (R Z7404 u24 24) u88 88),(R Z483 u26 26)⟩,⟨(R u90 Z1333 90),(R Z5068 u84 84),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u108 Z2178 108),Z6007,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3068,Z6714,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z645 79),(R Z4206 u84 84),Z7729,(R u79 Z645 79)⟩,⟨Z1482,(R (R Z5254 u84 84) u112 112),Z1482,Z1482⟩,⟨Z2380,Z6131,Z2380,Z2380⟩,⟨(R u63 Z3247 63),Z6814,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z141,Z3527,Z7033,Z141⟩,⟨(R u79 Z790 79),Z4624,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1812 u100 100),(R Z5604 u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2665,(R (R Z6372 u24 24) u88 88),Z2665,Z2665⟩⟩,⟨⟨(R u79 Z341 79),Z3733,Z7251,(R u79 Z341 79)⟩,⟨(R (R Z1100 u24 24) u54 54),(R (R Z4921 u84 84) u86 86),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z5859 u112 112),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u118 Z2899 118),Z6540,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨Z503,Z4028,(R (R Z7506 u24 24) u88 88),Z503⟩,⟨Z1371,(R (R Z5138 u36 36) u100 100),Z1371,Z1371⟩,⟨(R u108 Z2271 108),Z6042,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3114 108),Z6740,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z689,(R Z4264 u86 86),Z7829,Z689⟩,⟨Z1509,(R (R (R Z5276 u36 36) u84 84) u100 100),Z1509,Z1509⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6168,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3264,Z6859,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3320,Z6900,(R u65 Z28 65)⟩,⟨Z717,(R (R Z4330 u36 36) u100 100),Z717,Z717⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5348 u86 86) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2533 113),Z6212,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3585,(R (R Z7092 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z925,(R Z4712 u112 112),Z925,Z925⟩,⟨(R u38 Z1926 38),(R Z5694 u112 112),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6411,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R Z400 u88 88),Z3823,Z7296,(R Z400 u88 88)⟩,⟨(R Z1257 u26 26),Z4980,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2133,Z5959,Z2133,Z2133⟩,⟨(R Z2987 u26 26),Z6587,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z565,(R Z4108 u112 112),(R (R Z7540 u24 24) u88 88),Z565⟩,⟨Z1412,Z5191,Z1412,Z1412⟩,⟨Z2330,Z6072,Z2330,Z2330⟩,⟨Z3190,Z6767,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3399,(R (R Z6947 u24 24) u88 88),(R u1 Z45 1)⟩,⟨(R u79 Z744 79),Z4470,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1655,(R (R (R Z5380 u36 36) u86 86) u100 100),Z1655,Z1655⟩,⟨(R u113 Z2569 113),Z6280,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z247,Z3633,Z7167,Z247⟩,⟨Z972,(R Z4782 u84 84),Z972,Z972⟩,⟨Z2007,Z5750,Z2007,Z2007⟩,⟨Z2806,Z6456,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z441 65),Z3866,Z7361,(R u65 Z441 65)⟩,⟨(R u90 Z1321 90),(R (R (R Z5017 u36 36) u100 100) u112 112),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u108 Z2165 108),Z5988,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u63 Z3024 63),Z6643,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u108 Z607 108),Z4168,Z7646,(R u108 Z607 108)⟩,⟨Z1452,(R Z5235 u84 84),Z1452,Z1452⟩,⟨(R u38 Z2357 38),Z6107,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u118 Z3221 118),Z6792,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3464,Z6989,(R u1 Z92 1)⟩,⟨(R u15 Z761 15),Z4546,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R (R Z5469 u36 36) u100 100) u112 112),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2621 113),(R (R Z6356 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z300,Z3690,(R (R Z7207 u24 24) u88 88),Z300⟩,⟨Z1048,(R (R Z4866 u36 36) u100 100),Z1048,Z1048⟩,⟨Z2038,(R (R (R Z5783 u36 36) u100 100) u112 112),Z2038,Z2038⟩,⟨Z2859,Z6496,Z2859,Z2859⟩⟩,⟨⟨(R u90 Z488 90),Z3980,(R (R Z7489 u24 24) u88 88),(R u90 Z488 90)⟩,⟨(R u90 Z1337 90),(R Z5081 u86 86),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2182,Z6019,Z2182,Z2182⟩,⟨Z3086,Z6720,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4216 u36 36) u84 84) u100 100),Z7750,(R u79 Z656 79)⟩,⟨Z1492,(R Z5261 u84 84),Z1492,Z1492⟩,⟨(R (R Z2395 u102 102) u112 112),Z6136,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u127 Z3251 127),Z6825,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z158,Z3536,Z7047,Z158⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4636 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1817,(R (R Z5610 u36 36) u100 100),Z1817,Z1817⟩,⟨(R Z2671 u36 36),(R (R Z6376 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z349,Z3756,Z7259,Z349⟩,⟨Z1145,(R Z4929 u84 84),Z1145,Z1145⟩,⟨Z2084,(R Z5871 u112 112),Z2084,Z2084⟩,⟨(R u49 Z2920 49),Z6547,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z512,Z4040,(R (R Z7512 u24 24) u88 88),Z512⟩,⟨Z1382,Z5147,Z1382,Z1382⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R Z6048 u24 24) u88 88),(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨Z3124,Z6745,Z3124,Z3124⟩⟩,⟨⟨Z693,(R (R (R Z4274 u36 36) u86 86) u100 100),Z7850,Z693⟩,⟨Z1516,(R (R Z5294 u84 84) u112 112),Z1516,Z1516⟩,⟨(R Z2477 u44 44),(R (R Z6180 u24 24) u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3268 63),Z6866,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3273 63),Z6880,(R u1 Z12 1)⟩,⟨Z705,(R Z4292 u86 86),Z705,Z705⟩,⟨Z1529,(R (R Z5307 u84 84) u112 112),Z1529,Z1529⟩,⟨(R u49 Z2515 49),Z6192,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R Z166 u36 36),Z3553,Z7062,(R Z166 u36 36)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4658 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1879 38),(R Z5648 u112 112),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R Z2694 u100 100),(R (R Z6387 u24 24) u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R Z376 u24 24),Z3762,Z7272,(R Z376 u24 24)⟩,⟨Z1168,(R Z4936 u84 84),Z1168,Z1168⟩,⟨Z2108,Z5890,Z2108,Z2108⟩,⟨(R u113 Z2943 113),Z6558,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4054 u84 84),(R (R Z7519 u24 24) u88 88),(R u15 Z531 15)⟩,⟨Z1390,(R (R Z5154 u36 36) u100 100),Z1390,Z1390⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),Z6058,(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,⟨(R u127 Z3152 127),Z6752,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3335,Z6910,(R u65 Z34 65)⟩,⟨Z722,Z4352,Z722,Z722⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5359 u86 86) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2538 113),Z6232,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3602,Z7117,(R u1 Z213 1)⟩,⟨Z939,(R Z4734 u84 84),Z939,Z939⟩,⟨(R u38 Z1935 38),(R (R Z5710 u36 36) u100 100),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2743 113),Z6422,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z405 u88 88),Z3832,(R (R Z7310 u24 24) u88 88),(R Z405 u88 88)⟩,⟨(R u90 Z1265 90),Z4989,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2142,Z5967,Z2142,Z2142⟩,⟨Z2992,Z6603,Z2992,Z2992⟩⟩,⟨⟨(R Z589 u44 44),(R Z4124 u84 84),(R (R Z7549 u24 24) u88 88),(R Z589 u44 44)⟩,⟨(R u90 Z1421 90),(R (R Z5197 u84 84) u86 86),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2342,Z6080,Z2342,Z2342⟩,⟨(R u118 Z3208 118),Z6775,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3420,(R (R Z6952 u24 24) u88 88),(R u65 Z66 65)⟩,⟨(R u79 Z749 79),Z4496,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5404 u86 86) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6310,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨(R u38 Z263 38),Z3644,Z7177,(R u38 Z263 38)⟩,⟨Z980,(R (R Z4795 u86 86) u112 112),Z980,Z980⟩,⟨Z2019,(R (R Z5766 u36 36) u100 100),Z2019,Z2019⟩,⟨(R u63 Z2826 63),Z6464,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3876,Z7392,(R u65 Z452 65)⟩,⟨(R u90 Z1326 90),Z5055,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2171,Z5995,Z2171,Z2171⟩,⟨(R u127 Z3050 127),Z6663,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z612,Z4180,Z7669,Z612⟩,⟨Z1465,(R (R Z5243 u84 84) u112 112),Z1465,Z1465⟩,⟨(R u38 Z2362 38),(R (R Z6115 u24 24) u88 88),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3234 63),(R (R Z6797 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3493,Z6997,(R u65 Z118 65)⟩,⟨(R u15 Z766 15),(R (R Z4568 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1786 u36 36),Z5507,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2633 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3706,Z7231,(R u15 Z317 15)⟩,⟨(R Z1072 u86 86),(R Z4904 u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u38 Z2046 38),Z5820,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R Z2884 u24 24),Z6512,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z496,Z3998,(R (R Z7497 u24 24) u88 88),Z496⟩,⟨Z1343,Z5115,Z1343,Z1343⟩,⟨(R u108 Z2217 108),Z6030,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3105 108),Z6731,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z669,(R Z4236 u84 84),Z7765,Z669⟩,⟨Z1497,(R (R (R Z5269 u36 36) u84 84) u100 100),Z1497,Z1497⟩,⟨(R (R Z2400 u102 102) u112 112),Z6144,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3256 127),Z6842,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3294 127),(R (R Z6887 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z710,(R (R Z4300 u86 86) u112 112),Z710,Z710⟩,⟨Z1536,(R (R Z5323 u86 86) u112 112),Z1536,Z1536⟩,⟨(R u113 Z2526 113),Z6199,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3560,(R (R Z7083 u24 24) u88 88),(R Z188 u84 84)⟩,⟨(R Z886 u26 26),Z4676,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1912,(R Z5659 u112 112),Z1912,Z1912⟩,⟨(R (R Z2698 u84 84) u100 100),(R (R Z6392 u24 24) u88 88),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨Z380,Z3771,Z7279,Z380⟩,⟨(R Z1177 u88 88),(R (R (R Z4942 u36 36) u86 86) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2115,Z5919,Z2115,Z2115⟩,⟨(R u113 Z2953 113),Z6571,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z545 79),Z4070,(R (R Z7525 u24 24) u88 88),(R u79 Z545 79)⟩,⟨Z1399,(R Z5174 u112 112),Z1399,Z1399⟩,⟨Z2315,Z6063,Z2315,Z2315⟩,⟨(R u127 Z3163 127),Z6757,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3357,Z6916,(R u1 Z38 1)⟩,⟨(R u15 Z730 15),(R (R Z4432 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1627 u24 24),(R Z5366 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2543 49),Z6248,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3615,Z7134,(R u65 Z227 65)⟩,⟨Z961,Z4761,Z961,Z961⟩,⟨(R (R u38 Z1947 38) u54 54),(R (R Z5715 u36 36) u100 100),(R (R u38 Z1947 38) u54 54),(R (R u38 Z1947 38) u54 54)⟩,⟨(R u118 Z2790 118),Z6428,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u1 Z414 1),Z3849,(R (R Z7317 u24 24) u88 88),(R u1 Z414 1)⟩,⟨Z1287,(R (R Z5002 u36 36) u100 100),Z1287,Z1287⟩,⟨Z2146,(R (R Z5975 u24 24) u88 88),Z2146,Z2146⟩,⟨(R u90 Z3004 90),Z6615,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u108 Z595 108),Z4138,(R (R Z7561 u24 24) u88 88),(R u108 Z595 108)⟩,⟨Z1430,(R (R Z5206 u84 84) u86 86),Z1430,Z1430⟩,⟨Z2347,Z6088,Z2347,Z2347⟩,⟨Z3213,Z6780,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3451,(R (R Z6958 u24 24) u88 88),(R u65 Z70 65)⟩,⟨(R u79 Z753 79),(R (R Z4514 u36 36) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5415 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2594,Z6323,Z2594,Z2594⟩⟩,⟨⟨Z284,Z3670,(R (R Z7188 u24 24) u88 88),Z284⟩,⟨Z990,Z4851,Z990,Z990⟩,⟨Z2027,(R (R (R Z5770 u36 36) u100 100) u112 112),Z2027,Z2027⟩,⟨(R u127 Z2841 127),Z6478,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z472,Z3882,(R (R Z7401 u24 24) u88 88),Z472⟩,⟨(R u90 Z1330 90),(R Z5062 u84 84),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u108 Z2175 108),Z6000,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3061 127),Z6698,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4192 u84 84) u86 86),Z7682,(R u15 Z632 15)⟩,⟨Z1479,(R Z5247 u84 84),Z1479,Z1479⟩,⟨(R u38 Z2366 38),Z6123,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3241 63),(R (R Z6803 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3500,Z7018,(R u65 Z129 65)⟩,⟨(R u79 Z786 79),(R (R Z4580 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1791,Z5597,Z1791,Z1791⟩,⟨Z2645,(R (R Z6368 u24 24) u88 88),Z2645,Z2645⟩⟩,⟨⟨(R u79 Z334 79),Z3721,Z7241,(R u79 Z334 79)⟩,⟨Z1082,(R Z4917 u112 112),Z1082,Z1082⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R Z5843 u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨Z2891,Z6536,Z2891,Z2891⟩⟩,⟨⟨Z500,Z4006,(R (R Z7503 u24 24) u88 88),Z500⟩,⟨Z1366,Z5131,Z1366,Z1366⟩,⟨(R u108 Z2224 108),Z6035,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3111 108),Z6737,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z682,(R Z4247 u84 84),Z7816,Z682⟩,⟨Z1503,(R (R (R (R Z5273 u36 36) u84 84) u100 100) u112 112),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6155,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),Z6848,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3316 u112 112),Z6895,(R u65 Z25 65)⟩,⟨Z714,(R Z4310 u86 86),Z714,Z714⟩,⟨(R u90 Z1545 90),(R (R (R Z5342 u36 36) u86 86) u100 100),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2530 113),Z6207,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3578,(R (R Z7088 u24 24) u88 88),(R (R Z192 u84 84) u100 100)⟩,⟨(R (R Z913 u84 84) u86 86),Z4700,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z1922 u102 102),(R (R Z5667 u36 36) u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2718 49),Z6406,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z392,Z3794,Z7289,Z392⟩,⟨Z1235,Z4955,Z1235,Z1235⟩,⟨Z2125,Z5955,Z2125,Z2125⟩,⟨Z2965,Z6579,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4084 u36 36) u100 100),(R (R Z7532 u24 24) u88 88),(R u79 Z556 79)⟩,⟨Z1403,Z5186,Z1403,Z1403⟩,⟨Z2327,Z6068,Z2327,Z2327⟩,⟨Z3175,Z6763,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3394,Z6929,(R u1 Z42 1)⟩,⟨(R u15 Z741 15),Z4460,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1631 u24 24),(R (R (R Z5375 u36 36) u86 86) u100 100),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2550 49),Z6264,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3619,Z7159,(R u65 Z238 65)⟩,⟨(R Z966 u84 84),(R Z4777 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2002,Z5736,Z2002,Z2002⟩,⟨(R u118 (R (R Z2803 u86 86) u102 102) 118),Z6448,(R u118 (R (R Z2803 u86 86) u102 102) 118),(R u118 (R (R Z2803 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u65 Z434 65),Z3861,Z7350,(R u65 Z434 65)⟩,⟨(R u90 Z1318 90),Z5011,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2156,Z5983,Z2156,Z2156⟩,⟨(R u90 Z3010 90),Z6631,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4152 u36 36) u100 100),Z7636,(R u108 Z604 108)⟩,⟨Z1439,(R Z5215 u84 84),Z1439,Z1439⟩,⟨Z2352,Z6100,Z2352,Z2352⟩,⟨(R u118 Z3218 118),Z6785,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3460,Z6978,(R u1 Z89 1)⟩,⟨Z758,Z4534,Z758,Z758⟩,⟨(R Z1736 u36 36),Z5463,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2598 49),(R (R Z6352 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3682,(R (R Z7204 u24 24) u88 88),(R (R Z297 u86 86) u102 102)⟩,⟨Z1032,(R (R Z4863 u36 36) u100 100),Z1032,Z1032⟩,⟨(R u38 Z2032 38),(R (R (R Z5775 u36 36) u100 100) u112 112),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z2850 127),Z6492,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z3934 u36 36) u100 100),(R (R Z7407 u24 24) u88 88),(R Z484 u26 26)⟩,⟨(R u90 Z1334 90),(R (R Z5069 u84 84) u112 112),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2179,Z6008,Z2179,Z2179⟩,⟨Z3071,Z6715,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z646 79),(R Z4210 u84 84),Z7731,(R u79 Z646 79)⟩,⟨Z1483,(R Z5256 u84 84),Z1483,Z1483⟩,⟨Z2381,Z6132,Z2381,Z2381⟩,⟨(R u127 Z3248 127),Z6817,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z146,Z3528,Z7035,Z146⟩,⟨(R u79 Z792 79),Z4628,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1813 u100 100),Z5605,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2668 u36 36),(R (R Z6373 u24 24) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u79 Z343 79),Z3735,Z7253,(R u79 Z343 79)⟩,⟨Z1129,(R Z4924 u84 84),Z1129,Z1129⟩,⟨(R (R Z2081 u100 100) u112 112),Z5868,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z2902,Z6543,Z2902,Z2902⟩⟩,⟨⟨(R u90 Z504 90),Z4032,(R (R Z7508 u24 24) u88 88),(R u90 Z504 90)⟩,⟨Z1375,Z5141,Z1375,Z1375⟩,⟨(R u108 Z2272 108),Z6043,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u108 Z3116 108),Z6741,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z690,(R Z4266 u86 86),Z7837,Z690⟩,⟨Z1510,(R Z5285 u84 84),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6172,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3265 63),Z6860,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3323,Z6901,(R u65 Z29 65)⟩,⟨Z718,(R (R Z4332 u36 36) u100 100),Z718,Z718⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5350 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2534 113),Z6219,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3589,(R (R Z7094 u24 24) u88 88),(R u1 Z201 1)⟩,⟨Z926,(R Z4714 u112 112),Z926,Z926⟩,⟨(R u38 Z1928 38),(R Z5704 u112 112),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6412,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z401,Z3826,Z7304,Z401⟩,⟨(R Z1259 u26 26),(R (R Z4981 u36 36) u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2134,Z5960,Z2134,Z2134⟩,⟨(R Z2988 u26 26),Z6588,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z567,Z4112,(R (R Z7542 u24 24) u88 88),Z567⟩,⟨Z1413,Z5192,Z1413,Z1413⟩,⟨Z2338,Z6075,Z2338,Z2338⟩,⟨Z3196,Z6768,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3412,(R (R Z6948 u24 24) u88 88),(R u65 Z62 65)⟩,⟨(R u79 Z745 79),(R (R Z4474 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1656 u88 88),(R (R (R Z5381 u36 36) u86 86) u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2570 113),Z6283,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z255,Z3637,Z7169,Z255⟩,⟨Z973,(R Z4783 u84 84),Z973,Z973⟩,⟨Z2009,Z5751,Z2009,Z2009⟩,⟨(R u63 Z2808 63),Z6458,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3868,Z7376,(R u65 Z446 65)⟩,⟨(R u90 Z1322 90),(R (R Z5018 u36 36) u100 100),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 Z2166 108),Z5990,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u63 Z3025 63),Z6652,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z608,Z4172,Z7648,Z608⟩,⟨Z1453,(R Z5236 u84 84),Z1453,Z1453⟩,⟨Z2358,Z6108,Z2358,Z2358⟩,⟨Z3222,(R (R Z6793 u24 24) u88 88),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3465,Z6991,(R u1 Z104 1)⟩,⟨(R u15 Z762 15),Z4548,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1762 u100 100),Z5481,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2622 113),(R (R Z6358 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3697,(R (R Z7208 u24 24) u88 88),(R u15 Z302 15)⟩,⟨Z1063,(R (R Z4867 u36 36) u100 100),Z1063,Z1063⟩,⟨Z2039,(R (R (R Z5784 u36 36) u100 100) u112 112),Z2039,Z2039⟩,⟨(R Z2880 u54 54),Z6498,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z489,(R Z3982 u84 84),(R (R Z7490 u24 24) u88 88),Z489⟩,⟨(R u90 Z1338 90),(R (R Z5084 u86 86) u112 112),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2187,Z6025,Z2187,Z2187⟩,⟨(R Z3094 u44 44),Z6724,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4224 u84 84),Z7755,(R u79 Z657 79)⟩,⟨Z1493,(R (R Z5264 u84 84) u112 112),Z1493,Z1493⟩,⟨(R (R Z2396 u102 102) u112 112),Z6138,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u127 Z3252 127),Z6826,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z162,Z3539,Z7049,Z162⟩,⟨(R u49 (R u1 Z830 1) 49),Z4640,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,(R (R (R Z5613 u36 36) u100 100) u112 112),Z1871,Z1871⟩,⟨(R Z2672 u36 36),(R (R Z6378 u24 24) u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z353,Z3758,Z7265,Z353⟩,⟨(R Z1151 u24 24),(R Z4930 u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2099,Z5872,Z2099,Z2099⟩,⟨(R u49 Z2921 49),Z6548,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z517 15),Z4044,(R (R Z7513 u24 24) u88 88),(R u15 Z517 15)⟩,⟨Z1383,(R (R Z5149 u36 36) u100 100),Z1383,Z1383⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),Z6050,(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨(R u63 Z3127 63),Z6747,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z694,(R (R (R Z4276 u36 36) u86 86) u100 100),Z694,Z694⟩,⟨Z1520,(R Z5296 u84 84),Z1520,Z1520⟩,⟨Z2478,Z6184,Z2478,Z2478⟩,⟨(R u63 Z3269 63),Z6870,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35769 ok35769)
