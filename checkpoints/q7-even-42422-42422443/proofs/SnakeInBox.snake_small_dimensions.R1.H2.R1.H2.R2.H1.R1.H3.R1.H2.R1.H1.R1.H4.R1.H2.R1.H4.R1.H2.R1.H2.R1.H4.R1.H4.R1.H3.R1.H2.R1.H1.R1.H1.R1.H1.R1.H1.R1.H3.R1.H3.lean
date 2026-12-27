import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s31605 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227913) (lf 8117450179329202356244) (lf 57349)) (node (lf 4362346521) (lf 1134986279256981520) (lf 4362346521) (lf 4362346521)) (node (lf 1026937276495052932) (lf 954873077803057198) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1908965) (lf 1004396185324437524) (lf 1908965) (lf 1908965))) (node (node (lf 756683911430455428) (lf 3178821) (lf 7674692312553558081592) (lf 756683911430455428)) (node (lf 128654404575370) (lf 16643981336) (lf 128654404575370) (lf 128654404575370)) (node (lf 100949364644900102929465358) (lf 116555749425204) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788193594314358828) (lf 1004410481391730744) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 936836693155233932) (lf 3178869) (lf 127556503011396) (lf 936836693155233932)) (node (lf 33538930286643) (lf 7896107269240841109532) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327672045589) (lf 117655261069376) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130803) (lf 1099000918584492112) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537361547) (lf 9150287701274697891856) (lf 10537361547) (lf 10537361547)) (node (lf 138001394393267) (lf 94565516607532) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733455517) (lf 9150566961834990714964) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224719069) (lf 8560181037701221892104) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1597579) (lf 3375385) (lf 129752305074196) (lf 1597579)) (node (lf 125355869667460) (lf 1116985074618007576) (lf 125355869667460) (lf 125355869667460)) (node (lf 8486466154191170060422) (lf 117655261069358) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 1062972117538930708) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476885643) (lf 3457359) (lf 7748569360841078079544) (lf 11476885643)) (node (lf 15906218155) (lf 6862963500321660567580) (lf 15906218155) (lf 15906218155)) (node (lf 62128917192783) (lf 927841586313281590) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584194665) (lf 1004410481660166204) (lf 7584194665) (lf 7584194665))) (node (node (lf 14161436819) (lf 3539325) (lf 127557308317776) (lf 14161436819)) (node (lf 31339772698647) (lf 9298113862040845713436) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098995421161226388) (lf 13422690376) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13872496543863466164280) (lf 1099000919389798492) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 85837127663781805736280084) (lf 954842291477266448) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33539064438813) (lf 109962706092076) (lf 33539064438813) (lf 33539064438813)) (node (lf 778319) (lf 1004379691844468744) (lf 778319) (lf 778319)) (node (lf 1007735) (lf 7305658327697637818380) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13221666949) (lf 3211559) (lf 9002947947960004640806) (lf 13221666949)) (node (lf 1035927981128999046) (lf 4295393304) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 110514274869385) (lf 900822184887795764) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108608430249) (lf 1004406082405629994) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 95118293082253) (lf 3440987) (lf 8707746011679214305340) (lf 95118293082253)) (node (lf 3154452497) (lf 85769423536156) (lf 3154452497) (lf 3154452497)) (node (lf 1008921229322158224) (lf 119859250413626) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16846315731) (lf 891820491177246788) (lf 16846315731) (lf 16846315731))) (node (node (lf 85771907383428) (lf 13086752820) (lf 85771907383428) (lf 85771907383428)) (node (lf 31339772813337) (lf 92366493302824) (lf 31339772813337) (lf 31339772813337)) (node (lf 1794139) (lf 1117002666804641864) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 7231790284410349322248) (lf 2056315) (lf 2056315))) (node (node (lf 121508719730829) (lf 100065222246416) (lf 121508719730829) (lf 121508719730829)) (node (lf 103916332482716) (lf 100059182432302) (lf 103916332482716) (lf 103916332482716)) (node (lf 9445746397716005126304) (lf 12818907144) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 1958079) (lf 9002947933666353479692) (lf 1958079) (lf 1958079)))) (node (node (node (lf 7305658333200028598407) (lf 3506485) (lf 127554758180906) (lf 7305658333200028598407)) (node (lf 128105521160359) (lf 116553870213144) (lf 128105521160359) (lf 128105521160359)) (node (lf 12175328519692063694914) (lf 954873077803057204) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846266603) (lf 1004410480989077554) (lf 16846266603) (lf 16846266603))) (node (node (lf 44531361898505) (lf 3342691) (lf 8560280145480326545468) (lf 44531361898505)) (node (lf 11216124835160998084624) (lf 7379535384781250838556) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 120410953375891) (lf 109958679560256) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905641320661) (lf 1004423676470984774) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 18143619751945) (lf 116555749425187) (lf 18143619751945) (lf 18143619751945)) (node (lf 66524279021593) (lf 11275206696) (lf 66524279021593) (lf 66524279021593)) (node (lf 53332555817045) (lf 123159932829786) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727732084797) (lf 9002839845076273135624) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1826977) (lf 109960827043856) (lf 1826977) (lf 1826977)) (node (lf 614467) (lf 102258876825646) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 1004406080392364044) (lf 1990887) (lf 1990887)) (node (lf 17249018081) (lf 6936804515414115024916) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 548869) (lf 3178765) (lf 8560181044298291658772) (lf 548869)) (node (lf 6510092321) (lf 900805692213133336) (lf 6510092321) (lf 6510092321)) (node (lf 98531217785703672605851654) (lf 13825065006) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547845) (lf 1004406080929234964) (lf 16443547845) (lf 16443547845))) (node (node (lf 1812045835) (lf 3293509) (lf 9002857885863061717048) (lf 1812045835)) (node (lf 4094009387) (lf 1008922871206674456) (lf 4094009387) (lf 4094009387)) (node (lf 114912858300559) (lf 1135030259721961524) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135037413930598572) (lf 1004418177973239864) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3422724115) (lf 3375481) (lf 8707908145663846449220) (lf 3422724115)) (node (lf 64325524299827) (lf 113260167282716) (lf 64325524299827) (lf 64325524299827)) (node (lf 134705007206611) (lf 1135026961187029056) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577880279) (lf 1062972121699680338) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698111123) (lf 756683906530738192) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029098) (lf 837764092986343468) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103322218653) (lf 1135023662652325972) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104664527069) (lf 8707800026287440527368) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1409359877) (lf 3522841) (lf 9003056024455457079316) (lf 1409359877)) (node (lf 30239724216359) (lf 954857684640038936) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259987013) (lf 1117015860944044078) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 1004403883113906214) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 3227987) (lf 9002947957855609290808) (lf 1155085)) (node (lf 15906349229) (lf 7822194192156302082076) (lf 15906349229) (lf 15906349229)) (node (lf 53331750363153) (lf 1116992771199991862) (lf 53331750363153) (lf 53331750363153)) (node (lf 1990771) (lf 1004417078730031164) (lf 1990771) (lf 1990771))) (node (node (lf 29139004465171) (lf 107212047761424) (lf 127557442535506) (lf 29139004465171)) (node (lf 101717107957911) (lf 9298275991627431346204) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426781003847) (lf 927851481917931592) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775554745) (lf 1099008066416705644) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 103914386186389) (lf 1116971880478523408) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723839311925) (lf 113261241024556) (lf 68723839311925) (lf 68723839311925)) (node (lf 1827023) (lf 1004396184519131144) (lf 1827023) (lf 1827023)) (node (lf 2105591) (lf 7674674273965792755724) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4764803079) (lf 3195179) (lf 129753513033766) (lf 4764803079)) (node (lf 7046766631) (lf 119852807651352) (lf 7046766631) (lf 7046766631)) (node (lf 128107132035269) (lf 102262098051124) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835670185) (lf 1004413778987139114) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 774698310208405636) (lf 3318163) (lf 7674755365147364638780) (lf 774698310208405636)) (node (lf 7583686673) (lf 837755296490618908) (lf 7583686673) (lf 7583686673)) (node (lf 63228026200147) (lf 8265096210403906191418) (lf 63228026200147) (lf 63228026200147)) (node (lf 2007157) (lf 945863686705791044) (lf 2007157) (lf 2007157))) (node (node (lf 954848892909928580) (lf 107214598438966) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524816023607) (lf 92366493351976) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357961242) (lf 123159127523406) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 81372987424776) (lf 16980599027) (lf 16980599027))) (node (node (lf 8117414157133615939724) (lf 7379535378184181071888) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564735) (lf 426030) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 1062954524547579912) (lf 942181) (lf 942181)) (node (lf 8658067577) (lf 134149814779916) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 22541666230281) (lf 3522871) (lf 7674674294856513683506) (lf 22541666230281)) (node (lf 128105521160329) (lf 136347495432216) (lf 128105521160329) (lf 128105521160329)) (node (lf 120410416439435) (lf 14227767348) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943787) (lf 936853737799548978) (lf 16040943787) (lf 16040943787))) (node (node (lf 5435957257) (lf 3342697) (lf 9003056046445689634876) (lf 5435957257)) (node (lf 63225878470707) (lf 9150422815860589019164) (lf 63225878470707) (lf 63225878470707)) (node (lf 8929188018558074372242) (lf 14227767360) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641205973) (lf 1099000917913403462) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10330428900450345598996) (lf 79168327057424) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 136351858475176) (lf 94561490026540) (lf 136351858475176) (lf 136351858475176)) (node (lf 51133398294557) (lf 15033303136) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329235005) (lf 8117414143935113560072) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1826971) (lf 119856431841296) (lf 1826971) (lf 1826971)) (node (lf 1663171) (lf 102262098051118) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 945860934504169484) (lf 1990851) (lf 1990851)) (node (lf 3195139) (lf 8707691946493453205524) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 286739) (lf 3293453) (lf 8707800032884510294036) (lf 286739)) (node (lf 123156108116112) (lf 1134992876326060056) (lf 123156108116112) (lf 123156108116112)) (node (lf 113812943986823) (lf 15033172014) (lf 113812943986823) (lf 113812943986823)) (node (lf 7047274567) (lf 1004411578487455764) (lf 7047274567) (lf 7047274567))) (node (node (lf 5033385995) (lf 3490121) (lf 8560172056890246201400) (lf 5033385995)) (node (lf 59927477723179) (lf 123152819290136) (lf 59927477723179) (lf 59927477723179)) (node (lf 8781650092566125297862) (lf 12214337590) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 14966784056) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 3539321) (lf 8560226107782356140102) (lf 10134659219)) (node (lf 64325255864341) (lf 123155772080156) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470319253) (lf 136347495825472) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577650871) (lf 14967079004) (lf 16577650871) (lf 16577650871))) (node (node (lf 8043618171440365453450) (lf 774698304234946576) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548349) (lf 837764096207568940) (lf 1548349) (lf 1548349)) (node (lf 9298167940976811344028) (lf 1008926170815397978) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9445872513900345131228) (lf 127552476479496) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630683653) (lf 3490077) (lf 7231970444888118886438) (lf 4630683653)) (node (lf 56628540137479) (lf 4295344152) (lf 56628540137479) (lf 56628540137479)) (node (lf 57729259986953) (lf 837769590141796404) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 12819152934) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9887652997286160605194) (lf 3424597) (lf 129754720993336) (lf 9887652997286160605194)) (node (lf 3154468903) (lf 85765397004316) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573321) (lf 954865381221597242) (lf 123709085573321) (lf 123709085573321)) (node (lf 8255332403) (lf 14966816828) (lf 8255332403) (lf 8255332403))) (node (node (lf 46732801155093) (lf 13086752792) (lf 9003056058540317540434) (lf 46732801155093)) (node (lf 135801968418983) (lf 774711502401011752) (lf 135801968418983) (lf 135801968418983)) (node (lf 12618104422856248573974) (lf 9298113886230101524552) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905641238713) (lf 6936606350433440595976) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 88521223348365) (lf 900799095143563280) (lf 88521223348365) (lf 88521223348365)) (node (lf 33538661785629) (lf 11543642156) (lf 33538661785629) (lf 33538661785629)) (node (lf 12987084341976450695200) (lf 1004403881100640264) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056439) (lf 8117414146134136815628) (lf 2056439) (lf 2056439)))) (node (node (node (lf 10134560903) (lf 3359023) (lf 8560118005998136262698) (lf 10134560903)) (node (lf 3825541129) (lf 100063074762776) (lf 3825541129) (lf 3825541129)) (node (lf 1044949476249747652) (lf 116553870213172) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1117020816129196200) (lf 1004423674591936554) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 5301985295) (lf 3473761) (lf 8560226102284798001212) (lf 5301985295)) (node (lf 7583834157) (lf 963856087936040988) (lf 7583834157) (lf 7583834157)) (node (lf 102157552558725185994768402) (lf 1116994970223247418) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528305913909) (lf 1044942878508122180) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5838675991) (lf 1597504) (lf 5838675991) (lf 5838675991)) (node (lf 35737953542185) (lf 900812289283194920) (lf 35737953542185) (lf 35737953542185)) (node (lf 121510733439131) (lf 119860995244116) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315739) (lf 91268592222216) (lf 16846315739) (lf 16846315739))) (node (node (lf 221207) (lf 9664200720) (lf 221207) (lf 221207)) (node (lf 516143) (lf 7516618798) (lf 516143) (lf 516143)) (node (lf 942147) (lf 1004384090159480844) (lf 942147) (lf 942147)) (node (lf 8658034801) (lf 91269397528596) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 79791760605869319544422404) (lf 3522875) (lf 103366038880306) (lf 79791760605869319544422404)) (node (lf 90068884532267570048622626) (lf 1008916274136809496) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1053955576127045770) (lf 16912449588) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9224444023324234301610) (lf 1004423675128807474) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114908697059465) (lf 3309933) (lf 114362363281476) (lf 114908697059465)) (node (lf 133603213631667) (lf 954848888547180572) (lf 133603213631667) (lf 133603213631667)) (node (lf 51132995625029) (lf 917568) (lf 51132995625029) (lf 51132995625029)) (node (lf 1117027414004498644) (lf 1004423676739420234) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1269787) (lf 79172353589264) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 11543101484) (lf 1531963) (lf 1531963)) (node (lf 68725987057693) (lf 16912449648) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658288700) (lf 7305793433487435923464) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1564815) (lf 138548129792016) (lf 1564815) (lf 1564815)) (node (lf 11953868501719538221060) (lf 116553870213166) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7852597349) (lf 1004423672578670604) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 103364025614356) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3195157) (lf 8560235087493820203028) (lf 1204357)) (node (lf 11611218053) (lf 92363272028184) (lf 11611218053) (lf 11611218053)) (node (lf 127007486173319) (lf 1008922871206674478) (lf 127007486173319) (lf 127007486173319)) (node (lf 6912794663) (lf 14966489108) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476770955) (lf 3293515) (lf 8560181064089500958776) (lf 11476770955)) (node (lf 7315234829) (lf 756690502795198492) (lf 7315234829) (lf 7315234829)) (node (lf 8781650092016033906830) (lf 900819988549009462) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 1062972119954849848) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013723795) (lf 3391869) (lf 120959835799626) (lf 12013723795)) (node (lf 11363716797751741530132) (lf 927827292662120476) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 134704470204565) (lf 116561655005256) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926621024313) (lf 15839518828) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 51131384569877) (lf 819734300642885648) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311931) (lf 954857684640202796) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826911) (lf 1135043453861691504) (lf 1826911) (lf 1826911)) (node (lf 9335178535360133824700) (lf 6272559594774731063308) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10000375941) (lf 3440927) (lf 107763280150566) (lf 10000375941)) (node (lf 127005875314855) (lf 7516569624) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874249) (lf 100063074762804) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751456828358694338600) (lf 1099000915765919782) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 95117487743115) (lf 3473751) (lf 7674728343549600366652) (lf 95117487743115)) (node (lf 4362461229) (lf 900805692213280796) (lf 4362461229) (lf 4362461229)) (node (lf 123159329751240) (lf 1116994970222854202) (lf 123159329751240) (lf 123159329751240)) (node (lf 16443662547) (lf 1062954528037240892) (lf 16443662547) (lf 16443662547))) (node (node (lf 83418980840614172431630340) (lf 900827138327379996) (lf 134155988795496) (lf 83418980840614172431630340)) (node (lf 9076653869361651826838) (lf 900812289283047464) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951430) (lf 9150548940839411433544) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410315284664) (lf 8559919828922833928200) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121506840682637) (lf 1008885487811067920) (lf 121506840682637) (lf 121506840682637)) (node (lf 103916399599773) (lf 9298140892434703007788) (lf 103916399599773) (lf 103916399599773)) (node (lf 123709890896033) (lf 1004410478170505224) (lf 123709890896033) (lf 123709890896033)) (node (lf 2023663) (lf 8560181039900245147660) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13355835527) (lf 3227955) (lf 108863060230186) (lf 13355835527)) (node (lf 12416524455) (lf 1135009369000722456) (lf 12416524455) (lf 12416524455)) (node (lf 1044949476249731208) (lf 7516717108) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315742763) (lf 1098983323848310826) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892706443) (lf 3162467) (lf 120958896275516) (lf 13892706443)) (node (lf 7583637521) (lf 819740898383806492) (lf 7583637521) (lf 7583637521)) (node (lf 133605092925651) (lf 954873077803057216) (lf 133605092925651) (lf 133605092925651)) (node (lf 112434676557187077582389300) (lf 1099000917779185732) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14429642899) (lf 917571) (lf 14429642899) (lf 14429642899)) (node (lf 66524279119897) (lf 92366493450280) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956933029675162) (lf 138552693194836) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 7231952413996934955016) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319067) (lf 1008885487811166224) (lf 1319067) (lf 1319067)) (node (lf 8657575997) (lf 100059853537326) (lf 8657575997) (lf 8657575997)) (node (lf 1925349) (lf 1004400582834143244) (lf 1925349) (lf 1925349)) (node (lf 8657969217) (lf 6789203541226405904404) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 110512261111943) (lf 3440961) (lf 120958225186866) (lf 110512261111943)) (node (lf 129205167038635) (lf 14227767320) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535523139655) (lf 113257214492724) (lf 44535523139655) (lf 44535523139655)) (node (lf 110016824881924623630630956) (lf 860290895269298232) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 114909770817673) (lf 3457393) (lf 8117513256112264724548) (lf 114909770817673)) (node (lf 133053390700723) (lf 1116978477548437532) (lf 133053390700723) (lf 133053390700723)) (node (lf 46734814781461) (lf 1117005965339246656) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147495) (lf 13960208464) (lf 8121147495) (lf 8121147495))) (node (node (lf 6107144219) (lf 702640711002193936) (lf 6107144219) (lf 6107144219)) (node (lf 94905178124558541550665754) (lf 837764092583641132) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890978005) (lf 9150593980134220103758) (lf 123709890978005) (lf 123709890978005)) (node (lf 139105067245789) (lf 8560172030501967134728) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 2214830105) (lf 981863891120898064) (lf 2214830105) (lf 2214830105)) (node (lf 1026937276696404162) (lf 7516717102) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7852564549) (lf 1098983321835044876) (lf 7852564549) (lf 7852564549)) (node (lf 3449251) (lf 7305793440084505690132) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 90117) (lf 3260681) (lf 8560172037099036901396) (lf 90117)) (node (lf 6509830169) (lf 85764994203672) (lf 6509830169) (lf 6509830169)) (node (lf 1630279) (lf 1008916274136809518) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 1004400583371014164) (lf 16443613413) (lf 16443613413))) (node (node (lf 900799099506311300) (lf 3195205) (lf 103366441533496) (lf 900799099506311300)) (node (lf 1053944578930204810) (lf 16912449560) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 100949364644900102929432590) (lf 1135023662652096564) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127639725) (lf 891817741928415288) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 936836693155233928) (lf 3277173) (lf 129755526299716) (lf 936836693155233928)) (node (lf 31339638579221) (lf 8265042150715703230492) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 1117010363385823296) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130791) (lf 14094426194) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550643867) (lf 9297861653864642740240) (lf 12550643867) (lf 12550643867)) (node (lf 103916399583387) (lf 1135001672419278892) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053766813) (lf 1008922872280514644) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224653533) (lf 111059801817096) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 873778601320824964) (lf 3408153) (lf 134150351650836) (lf 873778601320824964)) (node (lf 15302197380) (lf 94561087356952) (lf 15302197380) (lf 15302197380)) (node (lf 8486466157489704943750) (lf 119854284357678) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 1098983322371915796) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624369291) (lf 3490127) (lf 114361557975096) (lf 13624369291)) (node (lf 103915460059277) (lf 774704902110019612) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750412305) (lf 8265096208204882935862) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584194641) (lf 891817742196850748) (lf 7584194641) (lf 7584194641))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 129756331606096) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 1008892085954936860) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002017000365523092) (lf 136352864600136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872528070710259417144) (lf 1062977068226936936) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 85837127663781805736280076) (lf 963849490866225168) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570860061) (lf 7822320301741961707564) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843423) (lf 860268901815189512) (lf 1843423) (lf 1843423)) (node (lf 974959) (lf 91268860657676) (lf 974959) (lf 974959)))) (node (node (node (lf 1613957) (lf 3227943) (lf 9002956955159259398182) (lf 1613957)) (node (lf 126456052375686) (lf 109955995041816) (lf 126456052375686) (lf 126456052375686)) (node (lf 128107132035271) (lf 12482723892) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835899593) (lf 882810541734133802) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 95118293049477) (lf 3490139) (lf 9002893916859104002108) (lf 95118293049477)) (node (lf 7583686697) (lf 1116978477548290076) (lf 7583686697) (lf 7583686697)) (node (lf 123159329702032) (lf 12483166266) (lf 123159329702032) (lf 123159329702032)) (node (lf 16846315699) (lf 1004411581708681284) (lf 16846315699) (lf 16846315699))) (node (node (lf 954848892909928580) (lf 109964249595956) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279136309) (lf 837761893560385576) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398278219) (lf 1135017065582559304) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615707) (lf 7305577260705321746440) (lf 8389615707) (lf 8389615707))) (node (node (lf 6936696433977169445004) (lf 819734304535265296) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 138551150198956) (lf 102258474123310) (lf 138551150198956) (lf 138551150198956)) (node (lf 1153045214564843680) (lf 14966390792) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 1827007) (lf 120955675049996) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1122313) (lf 3359031) (lf 129753781469226) (lf 1122313)) (node (lf 12416524425) (lf 117653516058648) (lf 12416524425) (lf 12416524425)) (node (lf 12175328513094792527882) (lf 1008916274136809524) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726091) (lf 891817741525762098) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140957193) (lf 3178857) (lf 8707854098070271393852) (lf 1140957193)) (node (lf 1466419) (lf 102265050841116) (lf 1466419) (lf 1466419)) (node (lf 133605092909203) (lf 1117002666804314176) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104664576213) (lf 1044943978019749958) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 31337759285257) (lf 123158389456992) (lf 31337759285257) (lf 31337759285257)) (node (lf 94298575369917379513745432) (lf 136350717116456) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 68725987057755) (lf 14630649946) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889558125) (lf 7231970428395444469768) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1269911) (lf 900799097828081680) (lf 1269911) (lf 1269911)) (node (lf 680003) (lf 954865381221548078) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 882810539720867852) (lf 1892547) (lf 1892547)) (node (lf 141304157634784) (lf 7674674278363839266836) (lf 141304157634784) (lf 141304157634784))))) (node (node (node (node (lf 90119) (lf 3195149) (lf 9002902902068126203924) (lf 90119)) (node (lf 10805813393) (lf 10469212184) (lf 10805813393) (lf 10805813393)) (node (lf 98531217821732469624815622) (lf 14227767342) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2007269) (lf 882810540257738772) (lf 2007269) (lf 2007269))) (node (node (lf 2885787659) (lf 3342661) (lf 7305793459875714990136) (lf 2885787659)) (node (lf 3020251149) (lf 116555749425176) (lf 3020251149) (lf 3020251149)) (node (lf 131405666967751) (lf 136347495825460) (lf 131405666967751) (lf 131405666967751)) (node (lf 130307833233580) (lf 12348547128) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 5570207763) (lf 3424633) (lf 9003056050843736145988) (lf 5570207763)) (node (lf 64324987412501) (lf 116558702215196) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510330785941) (lf 123152819290176) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880247) (lf 1098993770618060882) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550627467) (lf 7822176171160722800656) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029082) (lf 7379535393577343860780) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053717661) (lf 9298276022413756923988) (lf 139103053717661) (lf 139103053717661)) (node (lf 139104664527037) (lf 9002947931467330224136) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630585349) (lf 3375389) (lf 6936804525309719674918) (lf 4630585349)) (node (lf 30239724199943) (lf 94565516541976) (lf 30239724199943) (lf 30239724199943)) (node (lf 40136939708425) (lf 136347495825454) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 1004406082137194534) (lf 15503777959) (lf 15503777959))) (node (node (lf 80999653353768227677749252) (lf 3277139) (lf 115461069619256) (lf 80999653353768227677749252)) (node (lf 15906218125) (lf 8264916049926136627228) (lf 15906218125) (lf 15906218125)) (node (lf 62127843385361) (lf 1135007169977909302) (lf 62127843385361) (lf 62127843385361)) (node (lf 7852679251) (lf 945860937725395004) (lf 7852679251) (lf 7852679251))) (node (node (lf 15944596496389) (lf 107212047908880) (lf 129756465823826) (lf 15944596496389)) (node (lf 135802102669491) (lf 774711499179786280) (lf 135802102669491) (lf 135802102669491)) (node (lf 47834326425623) (lf 8265096218100487585864) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775456441) (lf 6124949611188743929864) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 121506572230805) (lf 1134986279256440848) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738221912093) (lf 116559775957036) (lf 35738221912093) (lf 35738221912093)) (node (lf 1843297) (lf 860285394489851912) (lf 1843297) (lf 1843297)) (node (lf 2105583) (lf 101164465455116) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2617368583) (lf 3244331) (lf 134151559610406) (lf 2617368583)) (node (lf 31338833174537) (lf 7516618776) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455598217) (lf 1135009369000722484) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117020816129425608) (lf 945860936517435434) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 774704907278172292) (lf 3375457) (lf 111063291478076) (lf 774704907278172292)) (node (lf 4362444841) (lf 85766202359836) (lf 4362444841) (lf 4362444841)) (node (lf 63228026216531) (lf 981886980865081402) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727597867093) (lf 1004418178778546244) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 116558702747780) (lf 109964249595968) (lf 116558702747780) (lf 116558702747780)) (node (lf 31339772715033) (lf 819747495453573160) (lf 31339772715033) (lf 31339772715033)) (node (lf 104576584825608357357895706) (lf 13825343566) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 8559955857719852957704) (lf 16980599019) (lf 16980599019))) (node (node (lf 8117414155484147122316) (lf 102264245534736) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 532543) (lf 113254932578350) (lf 532543) (lf 532543)) (node (lf 827427) (lf 1098983321566609416) (lf 827427) (lf 827427)) (node (lf 8658067569) (lf 6936723450620822208532) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 40133852274697) (lf 3277113) (lf 101167015591986) (lf 40133852274697)) (node (lf 1044936279962468488) (lf 138546787123224) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 129206509461643) (lf 14630469684) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846250187) (lf 1004418177570586674) (lf 16846250187) (lf 16846250187))) (node (node (lf 82209907356971112272592904) (lf 3178861) (lf 7674737355146901635140) (lf 82209907356971112272592904)) (node (lf 92487031301390908245950482) (lf 9297996768450533867548) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929206032956583854226) (lf 14362001472) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104664461525) (lf 1004418179181199434) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10330428896601853558792) (lf 819734300642705424) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16644513974) (lf 819749693805674540) (lf 16644513974) (lf 16644513974)) (node (lf 68725718605853) (lf 136354475212896) (lf 68725718605853) (lf 68725718605853)) (node (lf 68726792364093) (lf 8560136001704948105224) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1237135) (lf 123154966773776) (lf 1237135) (lf 1237135)) (node (lf 1728707) (lf 1135009369000722478) (lf 1728707) (lf 1728707)) (node (lf 1089999768121016514) (lf 1004418175020449804) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3219847) (lf 9002839851673342902292) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326221) (lf 9002947938064399990804) (lf 77978150488493595035746308)) (node (lf 319523) (lf 92362064068632) (lf 319523) (lf 319523)) (node (lf 127008023060679) (lf 917550) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274535) (lf 1004413777510744084) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033517067) (lf 3162443) (lf 9002893914660080746552) (lf 5033517067)) (node (lf 59926403964941) (lf 136347495825432) (lf 59926403964941) (lf 59926403964941)) (node (lf 8191291231262545068174) (lf 100063074844726) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584211051) (lf 1004423675531460664) (lf 7584211051) (lf 7584211051))) (node (node (lf 10403094675) (lf 3187075) (lf 127556637229126) (lf 10403094675)) (node (lf 64325524299797) (lf 10469900316) (lf 64325524299797) (lf 64325524299797)) (node (lf 134705007206597) (lf 138546787516480) (lf 134705007206597) (lf 134705007206597)) (node (lf 2039929) (lf 15570821224) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 774698305040252944) (lf 1286173) (lf 1286173)) (node (lf 35738222026805) (lf 9150422824656682041388) (lf 35738222026805) (lf 35738222026805)) (node (lf 1135030266232520860) (lf 1135026961187209306) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445872513900345131196) (lf 129751499767816) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 10000343173) (lf 3522845) (lf 103365233573926) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 109955994992664) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874309) (lf 100059853537332) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642281) (lf 14966636582) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9887652997285959254020) (lf 3359063) (lf 134152767569976) (lf 9887652997285959254020)) (node (lf 3154468879) (lf 819740897712652316) (lf 3154468879) (lf 3154468879)) (node (lf 114912858284177) (lf 981886979388473402) (lf 114912858284177) (lf 114912858284177)) (node (lf 7718199347) (lf 990896933999181884) (lf 7718199347) (lf 7718199347))) (node (node (lf 46732801187861) (lf 13087146008) (lf 9003074072938827055186) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 819747494782418984) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164807) (lf 8043744296414825070664) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956185273) (lf 7305541231908302716936) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 103914654638229) (lf 9664102416) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570810925) (lf 136350985551916) (lf 68723570810925) (lf 68723570810925)) (node (lf 106390194929471084095471648) (lf 860290892048072712) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056431) (lf 7674728317161321299980) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11208302727) (lf 3211569) (lf 7231970447087142141994) (lf 11208302727)) (node (lf 7046897705) (lf 1116992771199516696) (lf 7046897705) (lf 7046897705)) (node (lf 936859236700815496) (lf 117653516058676) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1117020815994978472) (lf 1044940128319766570) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 9731956875) (lf 3490145) (lf 8707800054874742849596) (lf 9731956875)) (node (lf 7583670289) (lf 1008892084880834588) (lf 7583670289) (lf 7583670289)) (node (lf 102158438002440724053245970) (lf 1135009369001164858) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329300533) (lf 1062957277017636932) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5838659603) (lf 13087146048) (lf 5838659603) (lf 5838659603)) (node (lf 35737953542169) (lf 11274813480) (lf 35737953542169) (lf 35737953542169)) (node (lf 120410684874907) (lf 123159530176596) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315707) (lf 6936741458422261956616) (lf 16846315707) (lf 16846315707))) (node (node (lf 188431) (lf 954842291477413904) (lf 188431) (lf 188431)) (node (lf 1564859) (lf 136347495333934) (lf 1564859) (lf 1564859)) (node (lf 942115) (lf 1004393985764278284) (lf 942115) (lf 942115)) (node (lf 8658034785) (lf 9002758786880050085908) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 79791760605869320014209028) (lf 3350935) (lf 8117414167024857743410) (lf 79791760605869320014209028)) (node (lf 90068884478223274941366282) (lf 109958679560216) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053962173196812426) (lf 954876376337989684) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1941613) (lf 1044940128856637490) (lf 1941613) (lf 1941613))) (node (node (lf 88520417976457) (lf 3342701) (lf 8560226106682844512324) (lf 88520417976457)) (node (lf 133602945163411) (lf 981870486714056732) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327672045651) (lf 16643981376) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135041812513980628) (lf 1062972121162809418) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1946378259) (lf 1116971880478343184) (lf 1946378259) (lf 1946378259)) (node (lf 33539064487979) (lf 954857684640055340) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718556701) (lf 138555109113976) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672121417788) (lf 7674728314962298044424) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1826959) (lf 9150512881256066826256) (lf 1826959) (lf 1826959)) (node (lf 11953940559313576148996) (lf 117653516058670) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047258181) (lf 1044940126306500620) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 8117414150532183326740) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138823) (lf 3277077) (lf 9002956945263654748180) (lf 1138823)) (node (lf 15369347241) (lf 900812289282998296) (lf 15369347241) (lf 15369347241)) (node (lf 8486466157489772093634) (lf 116555749425198) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040927463) (lf 1004423673115541524) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624254603) (lf 3342667) (lf 9002902921859335503928) (lf 13624254603)) (node (lf 59927477723149) (lf 756690503600504860) (lf 59927477723149) (lf 59927477723149)) (node (lf 1712209) (lf 119858981978166) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 1098983324787834936) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161207443) (lf 3416479) (lf 127556905664586) (lf 14161207443)) (node (lf 11363716799950966136852) (lf 8265096193911231774748) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1098999269653364932) (lf 117661166649416) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13872528070710259515496) (lf 16376127604) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 51131384569869) (lf 79169132544016) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064504365) (lf 94565516705836) (lf 33539064504365) (lf 33539064504365)) (node (lf 794719) (lf 1826879) (lf 794719) (lf 794719)) (node (lf 9445872510601273245884) (lf 81373255860236) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1155205) (lf 3490079) (lf 9002893904764476096550) (lf 1155205)) (node (lf 100066833784966) (lf 136347495284760) (lf 100066833784966) (lf 100066833784966)) (node (lf 12101532530700077023240) (lf 1116992771199516724) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 108807751488355205353373736) (lf 1004400584847409194) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 95118293049483) (lf 3490135) (lf 107764756545596) (lf 95118293049483)) (node (lf 3154485265) (lf 10469359644) (lf 3154485265) (lf 3154485265)) (node (lf 1008921229322158224) (lf 1135009369000771642) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16443662515) (lf 1062972120223285308) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980840616371454885892) (lf 13086752814) (lf 134156257230956) (lf 83418980840616371454885892)) (node (lf 9076653868811560468630) (lf 11274666024) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951382) (lf 981894677446475848) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1121531563521933496) (lf 8707493781512778776584) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 103914386137229) (lf 79172353818640) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100906021037) (lf 1116987273641852972) (lf 139100906021037) (lf 139100906021037)) (node (lf 1153045214564942032) (lf 891817738707189768) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2023647) (lf 8707754992490189996044) (lf 2023647) (lf 2023647)))) (node (node (node (lf 11208417415) (lf 3277107) (lf 8117477213021594533930) (lf 11208417415)) (node (lf 11342766217) (lf 109955995140120) (lf 11342766217) (lf 11342766217)) (node (lf 1663051) (lf 136347495432244) (lf 1663051) (lf 1663051)) (node (lf 8255266891) (lf 1099000916034355242) (lf 8255266891) (lf 8255266891))) (node (node (lf 13892706439) (lf 3228003) (lf 127555966140476) (lf 13892706439)) (node (lf 7583834129) (lf 100066027552796) (lf 7583834129) (lf 7583834129)) (node (lf 118211795902611) (lf 963880277192015936) (lf 118211795902611) (lf 118211795902611)) (node (lf 112434528969722038816768052) (lf 1004413780866187334) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12282159239) (lf 1597552) (lf 12282159239) (lf 12282159239)) (node (lf 35737953443865) (lf 1116985074618204200) (lf 35737953443865) (lf 35737953443865)) (node (lf 9224371956933029609626) (lf 119861129461846) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9298289549712696230074) (lf 7674674271766769500168) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319063) (lf 79172353916944) (lf 1319063) (lf 1319063)) (node (lf 96718788228421268288241696) (lf 900819985864507438) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990885) (lf 860288693293219852) (lf 1990885) (lf 1990885)) (node (lf 8657838145) (lf 6936777493816350752788) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 92918464454789) (lf 3506497) (lf 127555295051826) (lf 92918464454789)) (node (lf 129204227498123) (lf 14630469656) (lf 129204227498123) (lf 129204227498123)) (node (lf 44535523106831) (lf 963886874261880884) (lf 44535523106831) (lf 44535523106831)) (node (lf 13429734148749317144620) (lf 846777891391242296) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 720655664502898824) (lf 3482023) (lf 8560235113882099269700) (lf 720655664502898824)) (node (lf 133053122240658) (lf 1134992876326354972) (lf 133053122240658) (lf 133053122240658)) (node (lf 64327135158293) (lf 116555749425216) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147479) (lf 14966980688) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107127827) (lf 85771570872336) (lf 6107127827) (lf 6107127827)) (node (lf 94905178124558541550600218) (lf 94562295382060) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218715) (lf 1117005965339525198) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067180253) (lf 9002893888271801679880) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 4362346525) (lf 1008885488885170192) (lf 4362346525) (lf 4362346525)) (node (lf 954873085387358340) (lf 136347495432238) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906709733) (lf 1099000914021089292) (lf 15906709733) (lf 15906709733)) (node (lf 3383707) (lf 7674728321559367811092) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155653) (lf 3293449) (lf 9002893894868871446548) (lf 155653)) (node (lf 4362346513) (lf 837755296490422296) (lf 4362346513) (lf 4362346513)) (node (lf 47834058006599) (lf 109958679560238) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676933) (lf 860288693830090772) (lf 15906676933) (lf 15906676933))) (node (node (lf 900812293645844612) (lf 3227973) (lf 8560136028093227171896) (lf 900812293645844612)) (node (lf 128655344099466) (lf 1008919572671741976) (lf 128655344099466) (lf 128655344099466)) (node (lf 114912858300615) (lf 117655261069364) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104127590573) (lf 1004413779926663224) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 936836693155217544) (lf 3309941) (lf 134153572876356) (lf 936836693155217544)) (node (lf 64325255864371) (lf 900805694897848348) (lf 64325255864371) (lf 64325255864371)) (node (lf 12544308438262509879316) (lf 119854284357696) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712130775) (lf 14966997074) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698127515) (lf 756683905322778640) (lf 14698127515) (lf 14698127515)) (node (lf 138001260109979) (lf 819749694476828716) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103322218709) (lf 9150593983432754987092) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224653501) (lf 114358336749576) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1089541) (lf 3424537) (lf 9003001981259928535060) (lf 1089541)) (node (lf 15302230148) (lf 94562295316504) (lf 15302230148) (lf 15302230148)) (node (lf 1646665) (lf 1135026961187029038) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 1099000914557960212) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 3211601) (lf 8560226100085774745656) (lf 13624500363)) (node (lf 130303739125901) (lf 7379472334386467536924) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843434513) (lf 963870383332311094) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584161873) (lf 1004411581171810364) (lf 7584161873) (lf 7584161873))) (node (node (lf 1220629) (lf 3383707) (lf 134154378182736) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 1116978477548830748) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653250196) (lf 138551887888456) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13872528070710125199416) (lf 1099005865245966440) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 85837127663781805736230924) (lf 1008885487811018768) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 35738221977645) (lf 900814490990870572) (lf 35738221977645) (lf 35738221977645)) (node (lf 1827035) (lf 1004384089891045384) (lf 1827035) (lf 1827035)) (node (lf 115457138689183988937637950) (lf 7305676342096147333132) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1105927) (lf 3309863) (lf 120957419880486) (lf 1105927)) (node (lf 1384489) (lf 116553870114840) (lf 1384489) (lf 1384489)) (node (lf 114912455614601) (lf 954865381221548084) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835899561) (lf 1004410480452206634) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 6346382602072256233604) (lf 3539291) (lf 108864268189756) (lf 6346382602072256233604)) (node (lf 4362461201) (lf 1134992876326207516) (lf 4362461201) (lf 4362461201)) (node (lf 1728595) (lf 136351925076026) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 909834889686761540) (lf 16309182643) (lf 16309182643))) (node (node (lf 116558702747794) (lf 13087146036) (lf 116558702747794) (lf 116558702747794)) (node (lf 35737953558569) (lf 92363272126504) (lf 35737953558569) (lf 35737953558569)) (node (lf 67626206978131) (lf 9298276015816687157320) (lf 67626206978131) (lf 67626206978131)) (node (lf 8389615675) (lf 7674512142180183867400) (lf 8389615675) (lf 8389615675))) (node (node (lf 8117288054694580748428) (lf 9150404794865009737744) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 138551150198940) (lf 4295393326) (lf 138551150198940) (lf 138551150198940)) (node (lf 843877) (lf 1004423672310235144) (lf 843877) (lf 843877)) (node (lf 9445859000902036996286) (lf 127552744914956) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 40133852209159) (lf 3424567) (lf 134151828045866) (lf 40133852209159)) (node (lf 15637881001) (lf 123151745286168) (lf 15637881001) (lf 15637881001)) (node (lf 12175328519691862294538) (lf 109958679560244) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15906726059) (lf 1004411580500721714) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361882121) (lf 3211625) (lf 9003002003250161090620) (lf 44531361882121)) (node (lf 32439284441139) (lf 8264979100320919928860) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206034056162730178) (lf 1135017065582231616) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028069) (lf 1062958376529264710) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 84626873552489231146975240) (lf 702640708586242064) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 136901614297257) (lf 954855487496159272) (lf 136901614297257) (lf 136901614297257)) (node (lf 53332555816989) (lf 136354072559706) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329366109) (lf 7674692286165279014920) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269903) (lf 113259361976336) (lf 1269903) (lf 1269903)) (node (lf 1614019) (lf 981886979388424238) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 1004410478438940684) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 101165002326036) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 155655) (lf 3244301) (lf 114359142055956) (lf 155655)) (node (lf 15100813469) (lf 1008892084880637976) (lf 15100813469) (lf 15100813469)) (node (lf 118211393167559) (lf 14362001454) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876165) (lf 1004410478975811604) (lf 1876165) (lf 1876165))) (node (node (lf 5033271307) (lf 3162439) (lf 7674728341350577111096) (lf 5033271307)) (node (lf 7315234859) (lf 117655261069336) (lf 7315234859) (lf 7315234859)) (node (lf 114912858267791) (lf 138546787516468) (lf 114912858267791) (lf 114912858267791)) (node (lf 138554371817644) (lf 12819300408) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 5570256915) (lf 3449251) (lf 9003074065242245660740) (lf 5570256915)) (node (lf 33538930286613) (lf 117658213859356) (lf 33538930286613) (lf 33538930286613)) (node (lf 134704470319301) (lf 1117015860944044096) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781975) (lf 1099000918718709842) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111115) (lf 756683909751963664) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150619963546) (lf 102266124582956) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1135030266232520916) (lf 8265123247394833252438) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139104664395965) (lf 115457848393736) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1409392645) (lf 3391773) (lf 101166210285606) (lf 1409392645)) (node (lf 56628540203047) (lf 3490037784) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874311) (lf 138546787516462) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 1004410480183771174) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887580933094851559428) (lf 3293523) (lf 120958627840056) (lf 9887580933094851559428)) (node (lf 130304812884109) (lf 9150359765465805717532) (lf 130304812884109) (lf 130304812884109)) (node (lf 62128917192721) (lf 900822184887844922) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679219) (lf 1004418178241675324) (lf 7852679219) (lf 7852679219))) (node (node (lf 29139004497941) (lf 107212048302096) (lf 134154512400466) (lf 29139004497941)) (node (lf 101717107859607) (lf 7379472340983537303592) (lf 101717107859607) (lf 101717107859607)) (node (lf 12617996332616565440534) (lf 954873079682203720) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 141303956283625) (lf 6272523563778688778248) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 103914386186381) (lf 819734300642934800) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311917) (lf 119858310889516) (lf 68723839311917) (lf 68723839311917)) (node (lf 12987084341976450695248) (lf 1004400582565707784) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2105567) (lf 7674692288364302270476) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4765048839) (lf 3309867) (lf 6936804527508742930474) (lf 4765048839)) (node (lf 57728185999399) (lf 136347495333912) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595131529) (lf 109955995140148) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117020816129425576) (lf 12819185706) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 3154255887) (lf 3408225) (lf 8117477222917199183932) (lf 3154255887)) (node (lf 7583670313) (lf 10469408796) (lf 7583670313) (lf 7583670313)) (node (lf 50033618214931) (lf 1008908578629353530) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727597867061) (lf 14966882372) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1237015) (lf 524323) (lf 1237015) (lf 1237015)) (node (lf 66524279136297) (lf 9150404808059149271080) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733439179) (lf 136353267253326) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599003) (lf 9002677715489687502856) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117414157133615890572) (lf 837748703044780048) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 516155) (lf 116553870114862) (lf 516155) (lf 516155)) (node (lf 942183) (lf 1099000913752653832) (lf 942183) (lf 942183)) (node (lf 8658067553) (lf 7231871355800711905300) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 79791760533807327459983364) (lf 3359035) (lf 9002839868166017318962) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 13422362648) (lf 1400875) (lf 1400875)) (node (lf 1053962173398212802) (lf 15033172020) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846250155) (lf 12819251250) (lf 16846250155) (lf 16846250155))) (node (node (lf 79724190736521) (lf 3195245) (lf 108864805060676) (lf 79724190736521)) (node (lf 92487031319405306755432466) (lf 900805692213428252) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8929206034056095482002) (lf 14630469696) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863588) (lf 13557555274) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10330428900450345598984) (lf 79169132363792) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 136351858475176) (lf 837764092583591980) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725987057749) (lf 138553498501216) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658419804) (lf 8707709954294892953608) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1564823) (lf 9664593936) (lf 1564823) (lf 1564823)) (node (lf 1613893) (lf 109955995140142) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 12818939916) (lf 1876069) (lf 1876069)) (node (lf 3227907) (lf 7231970434992514236436) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1106053) (lf 3457297) (lf 115458653700116) (lf 1106053)) (node (lf 352291) (lf 92362466721816) (lf 352291) (lf 352291)) (node (lf 118210990497927) (lf 16643981358) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927719) (lf 1004418175557320724) (lf 7449927719) (lf 7449927719))) (node (node (lf 9597722763) (lf 3244363) (lf 7674737348549831868472) (lf 9597722763)) (node (lf 4094009357) (lf 138546787516440) (lf 4094009357) (lf 4094009357)) (node (lf 8781650092566125297806) (lf 1116992771199598646) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584210991) (lf 1044940129259290680) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013707411) (lf 3219847) (lf 129755660517446) (lf 12013707411)) (node (lf 11363464596172608782356) (lf 136349911810076) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 121510330671253) (lf 1135043453861691456) (lf 121510330671253) (lf 121510330671253)) (node (lf 70926621122665) (lf 15571083368) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 33537050976269) (lf 774698308261478416) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222026797) (lf 900814488306450476) (lf 35738222026797) (lf 35738222026797)) (node (lf 1135028616763703452) (lf 1117015860944175200) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445872513900345000124) (lf 134149546344456) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1122437) (lf 3359007) (lf 8117414160427787976742) (lf 1122437)) (node (lf 88859811120682653817520134) (lf 376856) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120437257) (lf 954863182198259764) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205487820872) (lf 1004423674323501094) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 9887652997286160605188) (lf 3408215) (lf 9003002001051137835064) (lf 9887652997286160605188)) (node (lf 3154436111) (lf 837755296490569756) (lf 3154436111) (lf 3154436111)) (node (lf 123709085573265) (lf 1008908577555349562) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577896691) (lf 1004423675799896124) (lf 16577896691) (lf 16577896691))) (node (node (lf 83417800140907063963435012) (lf 136352529055768) (lf 134155183489116) (lf 83417800140907063963435012)) (node (lf 9076653869361651925158) (lf 837761893560336424) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118211661586583) (lf 8265105225299742343240) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315284712) (lf 7674476113383164837896) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 121506840682645) (lf 954842291477315600) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570810909) (lf 138550008840236) (lf 68723570810909) (lf 68723570810909)) (node (lf 12987084341976450596896) (lf 1004406080123928584) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2056415) (lf 107761535320076) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13355786375) (lf 3244337) (lf 103365502009386) (lf 13355786375)) (node (lf 7046766601) (lf 102258876825624) (lf 7046766601) (lf 7046766601)) (node (lf 1044945627757707400) (lf 119852807749684) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1925227) (lf 1062954526829281322) (lf 1925227) (lf 1925227))) (node (node (lf 9731956871) (lf 3514795) (lf 9002947960054632546364) (lf 9731956871)) (node (lf 4362412049) (lf 85769423585308) (lf 4362412049) (lf 4362412049)) (node (lf 102158438020455122562727954) (lf 9298276008120105762874) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329169461) (lf 1062972120760156228) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5838921751) (lf 136352529055808) (lf 5838921751) (lf 5838921751)) (node (lf 66524816023605) (lf 954855485616947240) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956933029675210) (lf 14227996756) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 93467615510536) (lf 16846250203) (lf 16846250203))) (node (node (lf 778263) (lf 963849490866372624) (lf 778263) (lf 778263)) (node (lf 1564855) (lf 138546787024942) (lf 1564855) (lf 1564855)) (node (lf 106994141370981130044981282) (lf 860280996711710732) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034753) (lf 6936741465019331723284) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 92918464454791) (lf 3375425) (lf 9002857882564526833714) (lf 92918464454791)) (node (lf 90068884532266470469812234) (lf 1117002666804314136) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8634058124478159274122) (lf 963883575726948404) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930605) (lf 1062972119552196658) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 114908697043081) (lf 3285391) (lf 8707800059272789360708) (lf 114908697043081)) (node (lf 133603213598867) (lf 1008892084880932892) (lf 133603213598867) (lf 133603213598867)) (node (lf 51132995624981) (lf 16912449600) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982748884) (lf 1099000918181838922) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1946378251) (lf 702640709794234384) (lf 1946378251) (lf 1946378251)) (node (lf 67623924949035) (lf 94565516558380) (lf 67623924949035) (lf 67623924949035)) (node (lf 12839492372788973043740) (lf 8265096221399022469198) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 114852675792886373586534460) (lf 7748515291257270468616) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8191210140627507527822) (lf 954842293356625936) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 97926681115941660810297348) (lf 119852807749678) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 1062954524816015372) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 8560136008302017871892) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3293461) (lf 120956211920916) (lf 1204359)) (node (lf 11544100996) (lf 11274616856) (lf 11544100996) (lf 11544100996)) (node (lf 7896134315035445444742) (lf 1117009263874179118) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577798375) (lf 1044940126843371540) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476787339) (lf 3359055) (lf 7674755362948341383224) (lf 11476787339)) (node (lf 12684992683) (lf 756690506821730332) (lf 12684992683) (lf 12684992683)) (node (lf 53331750412361) (lf 12214730806) (lf 53331750412361) (lf 53331750412361)) (node (lf 131407344877774) (lf 1099000916973879352) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 12013756563) (lf 3441021) (lf 134153975529546) (lf 12013756563)) (node (lf 1499191) (lf 954848890426392604) (lf 1499191) (lf 1499191)) (node (lf 990909030104334484) (lf 119860189937736) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 113643749955258445950943288) (lf 16376389748) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 85835946946058649289785356) (lf 900799095143514128) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 33539064504349) (lf 1116987273641459756) (lf 33539064504349) (lf 33539064504349)) (node (lf 778331) (lf 1564767) (lf 778331) (lf 778331)) (node (lf 1056891) (lf 8559955859918876213260) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13221601413) (lf 3522847) (lf 108862791794726) (lf 13221601413)) (node (lf 126456052383911) (lf 138546786975768) (lf 126456052383911) (lf 126456052383911)) (node (lf 114912455614661) (lf 1135007169977434164) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835915977) (lf 1004403883382341674) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 86321394720901) (lf 3539287) (lf 8117450201319434911804) (lf 86321394720901)) (node (lf 7583686701) (lf 954848888547033116) (lf 7583686701) (lf 7583686701)) (node (lf 114912791167120) (lf 9298059835337991585850) (lf 114912791167120) (lf 114912791167120)) (node (lf 16577880275) (lf 1098983325056270396) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108525670547) (lf 1597486) (lf 9003074078436385194076) (lf 117108525670547)) (node (lf 1515577) (lf 954855485616799784) (lf 1515577) (lf 1515577)) (node (lf 1108007568553853078) (lf 1008916275210747976) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410315186360) (lf 6789068426640514777096) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 121506572181645) (lf 1134986279256490000) (lf 121506572181645) (lf 121506572181645)) (node (lf 139100906021021) (lf 1135001672419770412) (lf 139100906021021) (lf 139100906021021)) (node (lf 1013431976714698912) (lf 1004413776705437704) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2023615) (lf 114358605185036) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13355901063) (lf 3375413) (lf 9002947950159027896362) (lf 13355901063)) (node (lf 15637749927) (lf 524312) (lf 15637749927) (lf 15637749927)) (node (lf 58829979639883) (lf 138546787123252) (lf 58829979639883) (lf 58829979639883)) (node (lf 7181262891) (lf 1004406082942500914) (lf 7181262891) (lf 7181262891))) (node (node (lf 927820697673220230) (lf 3260771) (lf 129754989428796) (lf 927820697673220230)) (node (lf 11215908652483279650832) (lf 819740901605031964) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 133605361361107) (lf 981894675969933376) (lf 133605361361107) (lf 133605361361107)) (node (lf 112434676543674628493180980) (lf 13289119814) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14429642887) (lf 16912449571) (lf 14429642887) (lf 14429642887)) (node (lf 66524816023593) (lf 1134999473396121640) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956382669815962) (lf 14362214486) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 101164197019656) (lf 2072701) (lf 2072701))) (node (node (lf 1319055) (lf 1116971880478670864) (lf 1319055) (lf 1319055)) (node (lf 565315) (lf 12214255662) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 1004403881369075724) (lf 1876163) (lf 1876163)) (node (lf 17249050873) (lf 7674647256766074994708) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 110510650499205) (lf 3522881) (lf 7231970454783723536440) (lf 110510650499205)) (node (lf 102266125508746) (lf 15033171992) (lf 102266125508746) (lf 102266125508746)) (node (lf 61028197556295) (lf 981901273039798324) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429788193594314407980) (lf 1004406083345154104) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 7674566190327676371080) (lf 3506545) (lf 9002956971651933814852) (lf 7674566190327676371080)) (node (lf 133053390676114) (lf 109961632350236) (lf 133053390676114) (lf 133053390676114)) (node (lf 64327672045637) (lf 1117009263874179136) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147447) (lf 1004423677142073424) (lf 8121147447) (lf 8121147447))) (node (node (lf 6107389979) (lf 7822122127965194256400) (lf 6107389979) (lf 6107389979)) (node (lf 103916399648939) (lf 900814488306352172) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890977949) (lf 1135020364117442638) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067049149) (lf 7674737322161552801800) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6509830173) (lf 9150593946049359642640) (lf 6509830173) (lf 6509830173)) (node (lf 1026930679425286276) (lf 138546787123246) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443580645) (lf 1004393986301149204) (lf 16443580645) (lf 16443580645)) (node (lf 3178761) (lf 7748515297854340235284) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 286725) (lf 3326217) (lf 108861583835156) (lf 286725)) (node (lf 6509830161) (lf 85766202163224) (lf 6509830161) (lf 6509830161)) (node (lf 47834057990151) (lf 1117002666804314158) (lf 47834057990151) (lf 47834057990151)) (node (lf 1941733) (lf 860290892853379092) (lf 1941733) (lf 1941733))) (node (node (lf 1138699) (lf 3260741) (lf 8707709980683172020280) (lf 1138699)) (node (lf 1417261) (lf 113257214492696) (lf 1417261) (lf 1417261)) (node (lf 131405666967755) (lf 123152819290164) (lf 131405666967755) (lf 131405666967755)) (node (lf 138554371817700) (lf 936853738202202168) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1204243) (lf 3252619) (lf 9003002007648207601732) (lf 1204243)) (node (lf 33538661834773) (lf 9298059818845317169180) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510330785989) (lf 1117012562409111616) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130743) (lf 1004423677276291154) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550627475) (lf 756683905725431824) (lf 12550627475) (lf 12550627475)) (node (lf 7010609527555859234970) (lf 819749697698054188) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123709890928797) (lf 1117009263874408532) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224522429) (lf 8560226073697495678984) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 872488965) (lf 3490073) (lf 8707908119275567382548) (lf 872488965)) (node (lf 1368103) (lf 11543085080) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 123152819290158) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 1004400584578973734) (lf 16577781959) (lf 16577781959))) (node (node (lf 7453250302387237781643) (lf 3162451) (lf 8707800052675719594040) (lf 7453250302387237781643)) (node (lf 12684992653) (lf 94568469331996) (lf 12684992653) (lf 12684992653)) (node (lf 62128917192777) (lf 1008906379606097974) (lf 62128917192777) (lf 62128917192777)) (node (lf 111225898279995991999184976) (lf 1004413780195098684) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 29138736029715) (lf 3506559) (lf 120960372670546) (lf 29138736029715)) (node (lf 101717107957927) (lf 1134992876326748188) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 7896134315027861192776) (lf 1761367) (lf 1761367)) (node (lf 136905775554793) (lf 1099008064269221996) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 86322065875085) (lf 79172353769488) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738221977629) (lf 9298059827641410191404) (lf 35738221977629) (lf 35738221977629)) (node (lf 1827031) (lf 860280996443275272) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 6936804511016068513804) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2617319431) (lf 3162411) (lf 127554489745446) (lf 2617319431)) (node (lf 2751782921) (lf 117653515960344) (lf 2751782921) (lf 2751782921)) (node (lf 128106595147913) (lf 1008908577555300404) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108474212521) (lf 891817740988891178) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 702640716170477700) (lf 3277149) (lf 8117459208518689669180) (lf 702640716170477700)) (node (lf 7583834159) (lf 819740897712701468) (lf 7583834159) (lf 7583834159)) (node (lf 50033618231379) (lf 138550948364346) (lf 50033618231379) (lf 50033618231379)) (node (lf 9224480056519836713138) (lf 1004413780731969604) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 116558232961156) (lf 138546787147828) (lf 116558232961156) (lf 116558232961156)) (node (lf 35737953558553) (lf 900812289283096616) (lf 35737953558553) (lf 35737953558553)) (node (lf 67626072694859) (lf 119860592590926) (lf 67626072694859) (lf 67626072694859)) (node (lf 8255135803) (lf 7748299118475156291592) (lf 8255135803) (lf 8255135803))) (node (node (lf 8117414157133615939732) (lf 837748699823554576) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 138551150084252) (lf 109955995041838) (lf 138551150084252) (lf 138551150084252)) (node (lf 876645) (lf 1044940126038065160) (lf 876645) (lf 876645)) (node (lf 2105473) (lf 129751768203276) (lf 2105473) (lf 2105473)))) (node (node (node (lf 40133852209157) (lf 3506487) (lf 6936804531906789441586) (lf 40133852209157)) (node (lf 15637749897) (lf 7516717080) (lf 15637749897) (lf 15637749897)) (node (lf 129207314800843) (lf 1135017065582231604) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 1004413779524010034) (lf 16040943819) (lf 16040943819))) (node (node (lf 5435957261) (lf 3309929) (lf 8707908141265799938108) (lf 5435957261)) (node (lf 63225610018867) (lf 837755300114546716) (lf 63225610018867) (lf 63225610018867)) (node (lf 8043744303020015894674) (lf 13825065024) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104933028053) (lf 1062972120894373958) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10330320810210796666888) (lf 79167924404240) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12416630952) (lf 1008898683024703528) (lf 12416630952) (lf 12416630952)) (node (lf 68725718605909) (lf 138553095848026) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329366077) (lf 103363220307976) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1564827) (lf 116557896908816) (lf 1564827) (lf 1564827)) (node (lf 1630403) (lf 1008908577555300398) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 891817738975625228) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 8560117993903508357140) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 155659) (lf 3260685) (lf 8560226080294565445652) (lf 155659)) (node (lf 15100813457) (lf 85769423388696) (lf 15100813457) (lf 15100813457)) (node (lf 127007486189767) (lf 14630469678) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892455) (lf 891817739512496148) (lf 1892455) (lf 1892455))) (node (node (lf 2885804043) (lf 3342663) (lf 107764488110136) (lf 2885804043)) (node (lf 33538124898317) (lf 119854284357656) (lf 33538124898317) (lf 33538124898317)) (node (lf 113813078204559) (lf 900819985864589366) (lf 113813078204559) (lf 113813078204559)) (node (lf 138554371768492) (lf 12348809272) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 5570453523) (lf 3506553) (lf 114362497499206) (lf 5570453523)) (node (lf 64325524332597) (lf 119857237147676) (lf 64325524332597) (lf 64325524332597)) (node (lf 117112149942421) (lf 1135030259721961536) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781943) (lf 14765514844) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698373275) (lf 774698303832293392) (lf 14698373275) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 7822257251347178405932) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1008927827197329564) (lf 1008923971792142422) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 139104127525053) (lf 9002956938666584981512) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4630618117) (lf 3440925) (lf 8560118003799113007142) (lf 4630618117)) (node (lf 56628003266567) (lf 100059182383128) (lf 56628003266567) (lf 56628003266567)) (node (lf 44535120453641) (lf 1135043453861691438) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 1004413778718703654) (lf 1908841) (lf 1908841))) (node (node (lf 9887652990688889487364) (lf 3342675) (lf 127555697705016) (lf 9887652990688889487364)) (node (lf 1062952877763674252) (lf 9297933718055750565916) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12396716465226540187664) (lf 12482773050) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8255332435) (lf 12819333180) (lf 8255332435) (lf 8255332435))) (node (node (lf 46731190542357) (lf 13086654488) (lf 9003002015344788996178) (lf 46731190542357)) (node (lf 135802102669463) (lf 94569274638376) (lf 135802102669463) (lf 135802102669463)) (node (lf 12618104422856248672278) (lf 9150539933640156676168) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303956283577) (lf 6789032397843495747592) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 121506572230797) (lf 79169132593168) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311901) (lf 123156845821996) (lf 68723839311901) (lf 68723839311901)) (node (lf 12986944728738600452128) (lf 860288693024784392) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105535) (lf 103363488743436) (lf 2105535) (lf 2105535)))) (node (node (node (lf 9597689991) (lf 3326251) (lf 101166478721066) (lf 9597689991)) (node (lf 57727112241161) (lf 100059853537304) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035209) (lf 524340) (lf 128107132035209) (lf 128107132035209)) (node (lf 1049465172316979368) (lf 14966669354) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3154239499) (lf 3440993) (lf 7748569363040101335100) (lf 3154239499)) (node (lf 4362444817) (lf 954848888547082268) (lf 4362444817) (lf 4362444817)) (node (lf 102158438020456222141603906) (lf 9298167921729048674362) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66528306044981) (lf 1004423676336767044) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 3691192343) (lf 548928) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136281) (lf 837761893963087912) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003542139091) (lf 138552290541646) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980598971) (lf 6936723444023752441864) (lf 16980598971) (lf 16980598971))) (node (node (lf 270359) (lf 900799095143661584) (lf 270359) (lf 270359)) (node (lf 516151) (lf 123151745187886) (lf 516151) (lf 516151)) (node (lf 942187) (lf 860268902083624972) (lf 942187) (lf 942187)) (node (lf 8658067521) (lf 7748380189865518874644) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 79791760605864921497911300) (lf 3506491) (lf 7674692309255023198258) (lf 79791760605864921497911300)) (node (lf 90067113590792198824411146) (lf 927851479636181016) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 981897982089117834) (lf 917556) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15772246187) (lf 14966734898) (lf 15772246187) (lf 15772246187))) (node (node (lf 114908697059469) (lf 3244397) (lf 8560181070686570725444) (lf 114908697059469)) (node (lf 102816619585683) (lf 10469507100) (lf 102816619585683) (lf 102816619585683)) (node (lf 1744981) (lf 15033172032) (lf 1744981) (lf 1744981)) (node (lf 1135043461982863572) (lf 14966931530) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10330428900450345582600) (lf 954842291477086224) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16644513960) (lf 94562295332908) (lf 16644513960) (lf 16644513960)) (node (lf 53332555767837) (lf 16643981424) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658419772) (lf 9002857859474782650376) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1826967) (lf 136349106503696) (lf 1826967) (lf 1826967)) (node (lf 11953940565910847266882) (lf 524334) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7315726437) (lf 14966423564) (lf 7315726437) (lf 7315726437)) (node (lf 3252619) (lf 7674692292762348781588) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 3178773) (lf 8117513229723985657876) (lf 1138821)) (node (lf 417827) (lf 819747494782369816) (lf 417827) (lf 417827)) (node (lf 118211393151111) (lf 16912449582) (lf 118211393151111) (lf 118211393151111)) (node (lf 7986798631) (lf 12819005460) (lf 7986798631) (lf 7986798631))) (node (node (lf 10403029131) (lf 3260747) (lf 108863999754296) (lf 10403029131)) (node (lf 7315365933) (lf 756690502392545308) (lf 7315365933) (lf 7315365933)) (node (lf 8781650092566125265038) (lf 109963377180726) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449731119) (lf 1062954527768805432) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161191059) (lf 3375485) (lf 114362765934666) (lf 14161191059)) (node (lf 11363716799950966136882) (lf 138548935098396) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 134705007206549) (lf 113263120072776) (lf 134705007206549) (lf 134705007206549)) (node (lf 66528306077753) (lf 15839256684) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 51129237020685) (lf 79168327237648) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738222026781) (lf 11543248940) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135030266232471708) (lf 1135030259722092640) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 9445872513899808129212) (lf 6124985642184786214924) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13221568645) (lf 3408159) (lf 7748515307749944885286) (lf 13221568645)) (node (lf 100616656707719) (lf 123151745138712) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259970569) (lf 963870381587218484) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807456308923179341512744) (lf 1062972118746890278) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 86321394720907) (lf 3424599) (lf 8707908139066776682552) (lf 86321394720907)) (node (lf 91277957943849737030778894) (lf 85766202310684) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123709085524113) (lf 102262098100282) (lf 123709085524113) (lf 123709085524113)) (node (lf 16846332147) (lf 1044940129527726140) (lf 16846332147) (lf 16846332147))) (node (node (lf 83418980732527781374738436) (lf 756690501989851164) (lf 129757942218856) (lf 83418980732527781374738436)) (node (lf 9076653869361651925142) (lf 92363272077352) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 963880278936961096) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445854497302812360888) (lf 76974940848136) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 103914654638221) (lf 963849490866274320) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570745373) (lf 954857686519414828) (lf 68723570745373) (lf 68723570745373)) (node (lf 141302345474257) (lf 882810539452432392) (lf 141302345474257) (lf 141302345474257)) (node (lf 2056383) (lf 108861046964236) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11208351879) (lf 3162419) (lf 8117414162626811232298) (lf 11208351879)) (node (lf 57728185999369) (lf 102262098051096) (lf 57728185999369) (lf 57728185999369)) (node (lf 1044949476249747592) (lf 123151745286196) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7315742795) (lf 1062972119015325738) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892722831) (lf 3539297) (lf 115461338054716) (lf 13892722831)) (node (lf 7583834153) (lf 1134992876326256668) (lf 7583834153) (lf 7583834153)) (node (lf 120410953392339) (lf 13422362688) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434676557187077582389332) (lf 1098986074036666436) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12282159251) (lf 14630469667) (lf 12282159251) (lf 12282159251)) (node (lf 31339638497305) (lf 1008898681950699560) (lf 31339638497305) (lf 31339638497305)) (node (lf 8191345281055680184474) (lf 136353669906516) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 6936804508817045258248) (lf 16846250171) (lf 16846250171))) (node (node (lf 86441664369572614215221262) (lf 981863889644290064) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 4362575929) (lf 837769590141796398) (lf 4362575929) (lf 4362575929)) (node (lf 1892581) (lf 1004396184787566604) (lf 1892581) (lf 1892581)) (node (lf 8657969249) (lf 93468420816916) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 110510650499207) (lf 3408193) (lf 9002947954557074407474) (lf 110510650499207)) (node (lf 102815948431499) (lf 1135017065582231576) (lf 102815948431499) (lf 102815948431499)) (node (lf 1695823) (lf 981897974504865844) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314408036) (lf 1099000916571226162) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 114909770817677) (lf 3441009) (lf 115461874925636) (lf 114909770817677)) (node (lf 102266796662930) (lf 85769423683612) (lf 102266796662930) (lf 102266796662930)) (node (lf 64327135158341) (lf 113257214492736) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147507) (lf 1004418179583852624) (lf 8121147507) (lf 8121147507))) (node (node (lf 3959660571) (lf 702640710196887568) (lf 3959660571) (lf 3959660571)) (node (lf 94902964506261946789871642) (lf 1135001672419229740) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 12839492374438441811996) (lf 8265105228598277226574) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139105067245805) (lf 107761266884616) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1318945) (lf 963849492611383312) (lf 1318945) (lf 1318945)) (node (lf 11953940565910645915652) (lf 123151745286190) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315693637) (lf 1062972117002059788) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 9002857866071852417044) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204363) (lf 3326229) (lf 127553281785876) (lf 1204363)) (node (lf 15302230184) (lf 92366493253656) (lf 15302230184) (lf 15302230184)) (node (lf 8486430125394151096454) (lf 1135023662652096558) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257863) (lf 1062954525352886292) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624270987) (lf 3440975) (lf 111063023042616) (lf 13624270987)) (node (lf 11611234445) (lf 774704901304713244) (lf 11611234445) (lf 11611234445)) (node (lf 62127843434569) (lf 136351656640566) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722695761) (lf 882810542942093372) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161240211) (lf 3506557) (lf 9003074068540780544074) (lf 14161240211)) (node (lf 31339772796967) (lf 9150539909450900865052) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269653364884) (lf 123158724870216) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13872528070710259515448) (lf 1062972122370768988) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 85837127537679366701088780) (lf 9664053264) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723570860085) (lf 1135001672419377196) (lf 68723570860085) (lf 68723570860085)) (node (lf 778327) (lf 860264503768612872) (lf 778327) (lf 778327)) (node (lf 1056887) (lf 8707529812508821061644) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1220741) (lf 3162407) (lf 111061815083046) (lf 1220741)) (node (lf 126455112851590) (lf 100059182432280) (lf 126455112851590) (lf 126455112851590)) (node (lf 128106595147973) (lf 102258876825652) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915945) (lf 860290894329774122) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 95117487743109) (lf 3391835) (lf 8560172059089269456956) (lf 95117487743109)) (node (lf 4362461225) (lf 1008892084880785436) (lf 4362461225) (lf 4362461225)) (node (lf 123159329751184) (lf 116560715481146) (lf 123159329751184) (lf 123159329751184)) (node (lf 16577880243) (lf 1099000917242314812) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108525670533) (lf 13087146030) (lf 9003074085033454960744) (lf 117108525670533)) (node (lf 35737953558581) (lf 1008898681950552104) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798001593970114710) (lf 9150593976835685220424) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410180968632) (lf 6936642379230459625480) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 121508719730837) (lf 819734301314039824) (lf 121508719730837) (lf 121508719730837)) (node (lf 139100905906333) (lf 9298276000423524368428) (lf 139100905906333) (lf 139100905906333)) (node (lf 1153045214564941984) (lf 1004418174752014344) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1958111) (lf 8707800028486463782924) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13356032135) (lf 3424565) (lf 120957688315946) (lf 13356032135)) (node (lf 101716168335497) (lf 113254932676632) (lf 101716168335497) (lf 101716168335497)) (node (lf 50033081278475) (lf 13422362676) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040960235) (lf 882810542271004722) (lf 16040960235) (lf 16040960235))) (node (node (lf 1187857) (lf 3309923) (lf 134153036005436) (lf 1187857)) (node (lf 11216124825265393434640) (lf 837755296893321244) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 120410819158163) (lf 1008916274136809536) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104933028083) (lf 14966898758) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429905047) (lf 16913031292) (lf 14429905047) (lf 14429905047)) (node (lf 66524816023577) (lf 900812291967615016) (lf 66524816023577) (lf 66524816023577)) (node (lf 1810525) (lf 138552827412566) (lf 1810525) (lf 1810525)) (node (lf 68727732084845) (lf 8560117987306438590472) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1564833) (lf 1134986279256588304) (lf 1564833) (lf 1564833)) (node (lf 581699) (lf 100063074762798) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 860290892316508172) (lf 1925351) (lf 1925351)) (node (lf 17249050849) (lf 97866467393556) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 110512261177481) (lf 3547567) (lf 7305757431078695960632) (lf 110512261177481)) (node (lf 128655344107691) (lf 917528) (lf 128655344107691) (lf 128655344107691)) (node (lf 43435743043599) (lf 1008922871206674484) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429788191944845590572) (lf 882810542673657912) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 936828446616682632) (lf 3539313) (lf 120959433146436) (lf 936828446616682632)) (node (lf 1089973376620322962) (lf 7600959364060951412764) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 51132995510293) (lf 1135023662652096576) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986667575) (lf 1062972121565462608) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361555) (lf 702640714223419408) (lf 10537361555) (lf 10537361555)) (node (lf 103916399648923) (lf 954857684640104492) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053766869) (lf 963886876006727764) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224719085) (lf 108860778528776) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 2214797329) (lf 1116971880479064080) (lf 2214797329) (lf 2214797329)) (node (lf 8412670170696942895236) (lf 13422362670) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 860280997248581652) (lf 15638241477) (lf 15638241477)) (node (lf 3211529) (lf 107762072190996) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p31605 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6dc0628fe50062140c8e4819302fe466444188870fd61fc4472881b02760c2c10e906b048a096c08c902d03ea184c35080ed0c6e472e2128082a39300d4065483f848a096c31b8613205903160db81bb22f603b4062404f8bba005400e804f0c0e42c441f90830c1a423c01780311f563f9415381bb018a1bd410e483f80a640b412485ed0c1642cc0228053205a015484b8611003a013c8e6904f0c1a423c0178fab239610a400a883f0fce238c31b869f239120fe14886590006084c2ed883f108e215c11a8275000a0c741b882ff20d5473602785d90c1a423c01791ce809f1764027904f239a473e7d5829f05014736027904f00a640b4306908f0c0e42c402a9097085218441ef8045003a17b41f988810fce223420484770532181c85882130c1642cc2ee85d900a2195c238909e80a317b41f988810fce236430390b10baa471c356876720d60524841404f80a640b4306908f0c0e42c402a90970852084c30883df008a182c85985ed0cb2013c143805123970a1c32c8213054e420c3b386a104920ac433c823322c623aa027c60d211e181c858865900aa425c21483df0c1642cc2f6804f21060a443b391c6a393428c07a80c8a38f0fcc33f91c5910a2cb648388ee809f014c816860d211e181c858865900aa425c214821307be17b4146804f00a33eac04583f311021f9c42382b104e5013e029902d00a2013c00e80150bba3a3474881b703ea06b406286f500ee092459641b7836e03cc06251c38c1a423a8e0c7670db946fe17d906aa37b1a8431b51b3a366211a010c425004146ee23b8485212e18440248408a37342b42a690aa8a6b0b8c10b85ed0bba175c74686ad0baa18443099097205a017c2118535048246ae388815f066d14d612d8f5d01c60a6405741498bb60df417e40218042427c052809b209e3eac0a484698526467a0a4c021213e11a444287ef101a026c7d58535010e46ac0574021a36e14d40a488810fce224c1ee85d7010e008400d8429212e107c23b84630cae467e30390b08a6b00bc0158fab1eba467c30090a3086642ba0a4c1490c1642ca0a4c3dd0bda0fdc277919909fa13dc7f290ad215605248dc9096829300842ed801f09d6063427485d70036005c7468e91083e14d406c81f5036a05228dcc429236f1804857446987ba17b42ed8021003e026c7d5802f07ee13bc2349097085242bc2fe90b309fa13dc85691afa1561534275446989de176c2eb8021003e006c20f848508d2428c2758433215642bc27b85fd216546b62eb80870c1a1804303908f215e42c41ee8659235e3eac04d909f236e0fcc44087e7112646b28dbc433086e428c8cf8f5ca36b224c8d9c913110146be30090af0c1a423c2eb8021003646cc21984292146425c20f84850036005c30090af0c1a423c8d984332146175c0108429212e107c24680a907ba182c859826d003e427c8d783f72332029c2778fe5030205228d9c60721621964306908f07ba180485783f3110a1fbc47791a2a363038c7ae51af8bae22043f38893010e19748d6c46308ee46a425e90a2a357026c7d585d70042006c07390a30c0242bc2149097090a107a8d4c021003611dc23c841f212d469e27590aaa34b195c8d1c6a10cf5468600d80170105467e00d8017233b03d4041519b87ba46647f2801f002e0fbc1f984fd005e42b47d581bd028546662fc80310a060fda8cbc4fb021604ea8cac71102be14ea8c9c1fd03ae16c441a8925119546462a0854d21560f8c355810b09a9463e47a881aa31b224c48988088e5b1c9c39687c4a31700f41fe518982a21bec0b68723230f209c46a890ea30b0f3c0a786fd064a1c8c4318925121145fe3a685588297180410f4145829600640a245c38b46170a340c3e922fd19f634085c70cf9460e8bd8140a303195c33f517f8cde0294238517d8eae0e228bdc113022207d28b9c28d22e545de12c821c8003184c00086390f3745dc41f47998f321e9c3cd44958b5212528b3d167108d45e64898892a2d71f9c4464001800e00043098232800b001c002830922d545de48988e291330f9444c51759226211a8b9c0070006196413948ab8fe222aa8b8c611081145be3f588e4a2db18e42e686d6a2d70dcc35682ec90b71fc442d51698c1a08928b3c91311d5210648a88409133182428c84008feb1fd444c5165908224544245163922620fa42cc8591097241c42551618c2618e240ac8d111f62052347c15902ba008a346c68f0bb21a328afc15b02ae008a8aec74d030a15628acc11505f51bd603a807b00451bbe37a85db0ddd455e8ab915922b70d641a18a4ea2b3455c64a834114d1455e1aa833f06a6294a1cdc39b1961455684784f1215542de35286a3216d454e08a86bb05f545460ed81e3039141a68a8915320d20c248545153861e0c0483b5151a0de420418290d4a29f07740f281c892a710a421b8f7e927f0c9c1b5493ba17610d42198f6a925b1784178824292571ebc3d38277071924a6494895312560b2449d4929925224fc162892c927b24f44a8514d822a008c2f482fca297330c1728c9ca2931a8c35290e692b7256c8a389e19a3e12b44f05147894e127c6a4495b9ad227b42548d20926b0d4c1aa893492530b1c16d8928927b24f4163895a93530b1c16d89a8a28b00f42005143807205228a0c20907b5) (ReplayFast.packedGroup 6 0xd7c61d4a4d868e0d3c62d4a3fa2ae293451f83491481476601f8140a3af1ec43d3873ca3ab358c6b885631ad1474e3e58770a3a300bc8e451cf87a61adc35d8388a39b08540498274a3970a9c8dc51c98bee0fda8d9c5f70cb20f7410a808b005e09d48d983f69113232444451c38c1a010c11151bf8c161bb240ec8c9103946ee01d821ca37300ec11251b79116207e439881ea35f04cc0d051ad8f9e0f6a8d4c5f50ece19fa8d3c7ff0fba1f128cfc3e70b52169c211519b8e561ccc3e24857812609ca082c91310ad03fe08281dd01fd464601f8222a2e30b0c16b899a9f67035c07e4d1b8bd61b7c34349e5824213b2191c3cf06452566086888291df00ac0138fb291db00ac1f948e58046457c179833691a7026c237488d895a12844f24851924a2142423c59b0b66067c41fc8cd1037246c41647ff8e961d242f547fb8cce1a723fcc09b08e11fc62fe87310c991fbe04d847289bb1d4426e85588fd7160c1df87988fcf21ec39fc8d511a51cee3a3817d06f118ee2d185870b7d17462d283d30eb21f122e6c04107f9154e1118043007e149229ac63d0e69133e3738794891f1b1409082fa839b1ad42f587030de1072e0e581d9039911a62ea883f0cfd054e1858503021204ea0a4c0a10bc6177c14281870045043648a87fe801b00348db40e180720502010c4b70b8500360108f5d04aa0032027c73f0f521cea006c6072162182c85980211eba18348478437009e003484f865707c217b41f988830fd6239444287ef11de1a842f6863b0cee1b34637404f8056470a006c04f0bba176400683dd07be423c84b8605216211c424290a30d3e2562006d1c3009e17742ec800d08e501b6459892510410036006860b216611a402780211eba10dc0a488810fce22341f6862f0bba17642eb84712376116468c851b0a4a13142a984d7024a346c0368045009223b2036c62f07da008430590b3009e3d7421b814911021f9c44691bb08b211dc44187eb0ffe17742eb9171212e01b4210815100be01c4127902c80db00847ae85dd0bae3a347488e8f212e14b4210848f1166017402f87fb03ea40b441081f7049e05a4038400d8c1642cc234804f00423d7421b814911061fac3ff88810fce229c44683ed0c5e17742ec8e8b1d1e14d42a0854d232242ac35584d5099e00340a9810d08e246ec85184590abe34642c0857f0af22bf46928d1f03fa1f342d89193119e03843fc806d104a05a229ac04f0bba176423944698a0613f427b8fe5215a42ac08b919a829317b42ee85d907ea13f427b91b908e5013e0108f5d0c1642cc2f6860d211e10dc40d919f110a1fbc40688810fce2364446884700423d74306908f086e0f7404d8fab004e02948278469042a021c00f860b216619640278149214641ac8dd853480a31d9433f404f804e03940574021a386013c0288fab0132413c30590b30bda008440d88810fce211c303860b21661fc4356906b0ba6173c0278087003e42c414681498bb60522028c60b21661fc4356906b0ba617442e785cd009e021c00f85ed0bb60084303881b216222043f3884700a2413c149814984ea0dc417e4051805e01440a4829b2105466e2ee85db09de13dc8d748938f1e1a323f8d19f009e021c30590b30bda183484783dd0042206c44088850fce1fbc46c87f1101a23bc84f80a50136413c7d582150cb200bc14980af0baa19ec06f86110d3e46b484b84452145206e1ee83ef09de466a3f8c7f10cae013c306908f07ba021c00f801b0c1642cc2f6889311b2118c23b91a9212e184421485d5234e085440d904f21061d9c04c867f05363eaa8d4c5dd0bae111420f481b842a085c827814920d51fc632b804f0c1a423c1ee80870c1642cc31785ed0bae428c219869f234e19ec14387f10fce224c40d846308a246a23f8c04f002e17b447187f09037182c85985ed0cae1a7c027860d211e10cc8d3867b050e0f74043801f0036005c2ee85db0bae224c453846508c6150423b8423237e13ac27783ef1036220a8dfc5270c1a423c1ee85db1d2242ac8ca84f709a6043c8df51a787ba021c00f85ed0bba176c47588ef0fce1fbc449888508ca0fbc2a084ef09ee469a41fc8eb122623620dbc5d90501031632b867a809f013c30590b30bba181c01a90b10046031435082870c1a423c30390b10bda06dc7d582a7053e420c82787670cb219e447588ef0fce1fbc42b888507ba46648e48fe5000a045483541b7850e00bc8e488850fde23bc33e867b0ece1964841829d209d031602785dd006a008c30390b10c1a423c30590b30bda17640628fab005e06dc41f80df2392220c3f5821d10a6091412d902d05320b7c1588281209d47261ee919907ee3f9427b81172155467632c82930cf520fe306908f005e041c1ee80350c1642cc2f6883f1fca045408b906b21561ab427b83f71102220c3f387eb114e239426985270fe217742eb8425085223b62109096907f183484783dd006a182c85985ed2332220c3f588e5052e472c41f4297806a08720dbc6070d4242c2062c6072162031484181b7052e1a8430390b10c1642cc3b388ed0cf90a5e8418607052e42c2476c0350bda23b440dc7eb11ca1fc641f821c836f013c01a860d211e1094219919d2145031602785dd006a008c083860d211e0f7430390b10c1642cc2f68e8d1d22)) (q (ReplayFast.packedGroup 6 0x180411151db82a205a28e4c8dd1195471e3fb88caa35b1fcc41d51938bf619328c2c1d70f4945c62fc9216a2db17ec8215141881a14f2797c1210d8a0bf268dc8e10ee9249e24d8925815203fa491c7710bea1dca48dcf2f047d23961ea88e49233180c68d49158b36464a489c3dd238d24362f8916c908f07f442345b18fa616c2028c5f500a1241e1a791849207168c90448fb8b4a481247cc59d23ed0d3601591da868b0d341a248ed85b245c246ac3cb235923261ee91c891870f7447648578cba215a0a9c03102a514d63818534899f1f742674271842a09c2139c21504e516ce2cd85b288170f7c2054325879e0c9211ac213046908ce109823288c70f8423142b787a20ada176c21705d921fe1e5914087b70f2c1ed43f387ba0fca1f7c3dd07dd0fde1ee83f689a70f8c269440987be1022268c3e309a1152e2ce854a89031684240483990fe20e243ec87f10f921c643f887090d321fc434482990fe20a20ebc8d503ad20c646a883091472354451489191aa230a439c8d51121209e46a8826802721cc009481390e6204a403c873100d1fce46487f29023232440848ad919222b247ac8fb11f1228647d88a091632434458485f921a217a45bc90d116d238648d8918917f246c45f48dd924a23723fbc9250fed22ce49288b2913b249444e486d924a21b2431c92510c5237e47a8902918f23d4463486b91ea21aa44ac907112921564838854901b241c40648a5922a2292429c91510a5236648988d88fcb244c3f248a79226229a3d2c9270f49237649187a48bab23742ea48db91b6175246cc8d90ba920f647085d49077237c2ea41d79076075a41cc83d03ad20d641c81d68fef20d40eb40138fee004a3f9c7f300251fb63f680128fd31fa400947e58fca004a416c1fd0b3616cc466891b105a05dc0d089190e8a1dc4465892510da0c2c1bc5227808214542004377879a0dda1bcc3cd06f10dee1e6837a8a9316742a4452f8b3e14ba296c59f0a5914c62cf853089071684241446587c21192230c3e108c113561f184d4a44b166c2d845ad8b3616b22d7c59b0b5d484e1f29212a4231694908520b8412482a8fec25b23f944be1e9912ea2ff16948bf4b4d84b62d328ffc7b323fd45161f2914494a70f9452951f587a647d2900c3eb2401473632e91cc91a70fa446949e58d8a27923f7c3e90fdd46661ee91988c77083431d473b879a1cea3fcc3e90ff117361f285cca3170f948c544dd8b4a13728bec3d322f945762c1915ca2ef00fc8bb44998b5212621ffc3e507fd0ff61f283fc8aab16942aa43fb87ca0fea200c3e508010fe61f283f888eb0fa423a446f87d211ba236c3e908d9124e2d48492892316a424844978b52125a19ac3d506690ce61ea833886770f5419d44e587d613921c7c3d3071d0e261e98388870f0f4c1c344ed87d613b2273c3eb09cd10861f384208a7f169c29f453d8b4e14f229dc5a70a750cce1ea8332866f0f5419b442387ce108a20fc3e7083d106e1f3841a883b0f9c20e447187d211c2239c3e908e513ae1f584ea8a73169c29c45bf8b4616fa2aec5a50ab915662d285588aaf16942ab455b8b4a156a2dec5a30b7916ee2d185ba8b83168c2e0520d87ce48325adc60716b547ee1f591faa447182c8c851958b4e46528d5c3d5235522660208898a44305a490fc8cf104b24344124837906e075a90ec03107e922ee46a88ba90cb2434432521b8306070a90cc23b047a00542eb8222a42f1b6c1fa888912093f3608484e8992b3f3464a5215903a2412909c605080148460c6917ea41f014c02f8454a41b017c3158422942f20fc50b43f587ba0fd2905c59b0fb616c2904c5850b7d24ae0c5892aa06f13bc1a58fcea02b1f6c2b7812f142e20fc9034fcf9f9e13ec27b8ffe9f9f405428190f686970fac1a54fcd9f9a3f3c28190369f9b13ec27b8fcca3fb00d48fe82218bae0882903c1fb072e05dc0d050f989f643e287dc50309f643ea902c18d01a607d2901c1fd11ae0684419c87f106547de0be8747098e1522897c74f071116d62cd85b49697233c485c90d1215285e2cd81fd0ade16c21a6c34d169628641a48a1696970d7c1a78b4a869b0d841a6835d149d441e67d8d01098e3412821c6210c9902060298033010140ee812910709f244ba5c9c7a90f621e42274c3dd006204e48db83f486971b14274434586960d12556cb9315f22ba41ca8aac9fa7169c38684130a7932567e9904309f240ea5cece251e1a13e476c44e9824213a25c9d1f7173a0e5c5c94b5b80760aac110438b87a60e2a5a6c03500a60202427c873109d0d2e1a5835b068e2d321a5cb5b06963252529c04308010d165298a21068a29a2900c11709d547fe3d5865f0f2d47f60298240a3f716942d384e48c5318a431287c485d7085c17551f985922fea8fbc3a1075632e28fac74f071533166798b15072e33128f9c3eb09d147c64738805919220128f7c62104790e361e9838ca3db0f4c3a7838ca3d7060c0e442838cde029414151e98b12130a8f3c7c90d9a1dc28f2c20b018204028f1c60b044947862f9863884df0854045826e87e30f741f84275842a022c13a51df88b211542458422a3bb4774880843121d946ce14991b2a3bb10dc2159112a3b710dc2f983f49e5f096419b82429877039c0748f2e949b455c51f8a4d1866) (ReplayFast.packedGroup 6 0x4e341ea860f0c22090c0298dbaa7470f4c9d0c66f014a0a129ccc8bb0f4928fe3068a3e993f196446c4a3f947e327c7185397903a04ea64fc7af07aa1ef46e09341089a097c39e8a4d1d1928fe71887af07aa1ef49cb93990892327c70b939f0e7a3a340b18a3ea73f09649a4539d85b64e4e1648bee993f1ebc1ea87bd11321cd41b58c9ea71309648c84c9f8f5e1ef439a83d51d1a4e245409393193d4e6e00c8400a733010c1fe539783be018c0f881031df203a49cac9d1133e0b1c4f65393868e0d3c679539187a60f549b85359a6b218e29c7c96b069225b29c6c3d5271718ac02f8242a3df09748f753899d1a3c6c38b8f12a70f177c00d8242a70b198c3f753838bfe11242e653818bfe489a9bfc05508414516304914490cf219c4138168a28b144c8a2537d87a60f549bdc1210d8a0bfa9bcc6630d0d00de01b83fca6b70f4c9ad528787a64a1a90ac349068e04e490a86daa6ef17bc8d1537583760f029b9cc59058a2f429b8c6bb05f14d869b783d303be079c154878f26c14dbe30382ab23714db61cb8c4aa6d7022c0595369803e051a9b3c3730cb209d29b2c6b926c717f43785143837a450a9a7c605269d4d860e283c0a6bf070c0ca935d95962b241cc8ad6a6b7026413e42e985d223629acc71306d5102e21886110092102a9abc7af0f7a1cf25e3cbc7058e31929aac117028d4d4e3d787bd0e714d461e983d505f20bdc2ed801904450da69a38368889b00dc22683fca69f00dc200534d8f160f0a9a5c6b924014d261ea8366a68f1ebc3de8734a68b00d49a1c60b04454d061ea805304754cfe1d488d4a67b0f343a288dca6774cec626839918814cee1cf83a919594ce643188748d87138c29f46bf8d861afa99bc3550d9a42a299ac60923154cce37d871aa66312d43d585c2a52b034494a532f8df60544298532d831e1d642ac532b8fba1b9c39c52e18f9a4b82994c7e10e714c9e06980d500454c962c393238fc248b21bcc1770e8a0de2990c3bb23d94c7e387833aa63b054437d852ea637233c468890b11ea1c8c3d186a690d316d4192886911ad4c66347853c9633129c24e8b18a62f1284582530f869e4c3a192c34f029e1bf4192531582be14fa914c74324514c4e101816ca6231bec38f530f829e4c1a986d0dd0d42436a08fc11f023607d2985c4df0b254c2626b8538a60f1f4c93bc20324ed332e3a287431995474e00a801b0195159e3a1856723a54c1610083a90f9e0d4c1ed52fd87a6060c0fa4d7983060e326a6c49b0b824bf46b58d6f094235324f9c9f31b2a27fc2518d7a93e727cc25684a51af127ce4fe84a113e54bf624d85c113de126c2e0820b01ae040c03f92fc836706cc8bd52fd9ade4bf46b553038cca0a02950c3bd25414c066b792fd894e348a4f7d2fd13dd4bfe0c191f4a5fb35ac2568d6ea5f71aec378465382f215a48d746518ca2175c32952f982aa1bfc0eb886706454bde26b853aa38f166c0a891c70b6920d641a882502c94bd630186eca5e7011c11a52f183a20592977c12d03f206823b9c7430ee54bb64138866a5d721bc0d0433382ae0cca974c8a111a14b9e2b6820325c14b9608a82f6a5c7057c29e52e1a44a485e90b8770a4531f3491452df803a050296ec6d50266409291ad235033949f693e889ea5b723942f552d9831207d2437c83110dd4b5e4128834905b15c441652d5879a21b43fb8379029a0b8c19b52d389ae4652968c0af259f204c44552638fe62132094c12924c54b3631c92cba2de220a964c063044e18bc13552c78396453c0e480fd006601dc95152c5807a484a961d17b028d4b063ab827907194a4e1e99292a57f437c7f8850321754af690b9224a57707940814021841e1f7c01052b98c4e108295bc1850afa072295ac115028d4ace10787df0b854ac62ec85e50de14a9e13b92a6a55f04bc0cf52ad917e2332955c83110f517063ef85c0a55322cc46585b4a54f0bbc01152438fbe490a952c17f03021bd2951c17f0302008a950c18323d94a7e2da921f02dd4a763d487b10f2d4a6e40988f2a533097491152978e121f1294ac69709014a4e3a9838b0d7f1afc3e25291807e0892947c02f01654a363ab838ca51715c43e685b2a51305dc3a2837aa50f199413f528584121f6c2da52838ee64a064708876a4ff22442a4527d916e14c293dd16f101549e6103806b24ef16d490f816ca4eb0ce45265273807a0fea938c57b0b7d49be03d80bf01fd49b61ed922f02d949ae8af8338a4d301fc07f526781a2120a932c7590ab9498e0b981a0a4c302fc05c8022a4bf15742ad84d70b2d497637f81550a61316e3a98c5a991703540814c5b830e0bd41c74bd39916316c1638bd29243063c2ad4837903620da419c8331241496e029823ea4b308fc19d5229a45216ca92bc621047d495630283f8a4a705440b645c1841a16242e05251841a170a10fc607043d493e0c2855aa49b18ac210524b83ca03f22a5c1790ad61d0c2a55249831e1d642ad524790f61cfc2da52458b4e135c8ae52438b1248b2920c035044548fe3f385b2a47b1d342ad523b8fca220291cc20f0b7d48de01a91f6a46b206c4115233896e48c610785c2a45f209c43d522d841a16fa21dc405087546ee15391baa45717fc1fc52298ee6485e47088cca413222441d484f909e20f2902c03f23ef))) (q (q (ReplayFast.packedGroup 6 0x13526e7c7890c061bca6e5d35b1c8509c615882709b930b241194d9f87322dea61ec07307a60dcc1588bc2986321f4488408f80e6084c3db87af07aa1b243b3879317aa11a41168c3c8097084c047804b00252b1e1e983d5186230cc1cb8ac6928f150c26a49019112466236ccf2726fa01cc10983d307aa383c9c88dc905ee0be49a8801f0d5217942ed82850db238c47118df91e1639641ee91cb09f2196475e82b112023a6c13182651b9637a47924901861a470236cc3d307aa0bdc17c85db0bca007c14286a9020e37249c88e0f1e4e01cc6cf8dcf0db2472c6f189011ba91b6670793911b920f541e982f90bb6179417b801f050a367c6e786a9020e19cc793937d0f6e1ebc3c986d91c86392c6f38e3e8db30c4403986590db21d9c74f89018562140c018831107aa2f0490a8bc48db301cc10983d517aa317461e8947045a0d2446c89010db1373e33980730f6e1ebc6e78dff23961e4c703830f1be5367e1e983d505ee0be42ed85e5003e0a149a88dc90ce64e4470780730f6e1ebc6cf8dcf1c0a37fc8e582650f26381c70e876705621a846164d9f87a60f5417b82f90bb6179400f82850d52041c9a88dc90ce64e44793937d00e61edc3d78d9f1bc6390c8e587931bb63a7a6f9c76705622f526cfc67300e61edc3d785031b3e472c3c98df51d56392c6edc2b106261d9c5ea4d9f87ba01cc1098ddb1baa098c13286591b3e37a46f94df58a060f74339807304261edc3d787931bce39e471f826304ca19646d98eb71bd30d3430992089bcf140c01883d306261d9c7238c4b18ba24141cb93969b934e447728e0f229637a470f8df50a06372474b83111bcd395614f935a9bcf01cc1e983d505f217942ed8de7239639548f78eb89b930f7403983d307aa0be49a885e5048a098c1328de71b923c8c9a08e549bd30f74707937d00e639cc9b78de91baa13dc90c8ddb26a2091413182651b3e37cc9a0c047069a184c158888122c608ca90cc3d324320aa49b083c2a433373c1888e731baa01cc6ef91ef856247061eb8bc49e4f3c9c2fc85f52297378c9b78ed29e4f0f4c1ea8e310bee4dc4772cdf926de3c9a771c6590cf53a8e00d80c8818f006400f80c69d070fdc731d1c50cf5394e2fd864a9c8f13ec35591c09c630b8c9d54e0f87a60f549724de787a64ea2028c65900a1371e2a184649b7710e430880490c6e01bc25284089b57007c17f4da7816615ac8c04da380de47c431b4c418d4a18da5ddcbbb0056009c6f14bbb9b6e00bc6cf42cf85760b3c5fc4a3f8c2218da4c8c2c905b628c2427c765230101ce71883d523de01ca129c08b011a390c9d18ec4844300ac1fa895900dd01ce51f8e3100e6088412c8e8c847b197442791cc80e70f5403992188477095c015888b1106201c8b78071069e4782039d38d26823c4c11d8dbb00e64eb411e8dab04a60a841548da7188236ca129c3d307aa3724350914b18dd08f603993ad271a4d04789823b1b7607c40ef823d1cc6264477286a104a603ec6f380e31775094e153829f04a52eee1e983d51376273417289c293230a8415482539c8e3104751423d847600ac6e3938d26823c4c6dd824507e618441ea888322de3b8c8f0423b80e63c4c9a0938d1d8236dc024843104ae088411d93ad11ce397c402823d1bc6009c9dc423d854e0a7c74f8c411c8508861ea921880e73c4c6e39341271a394c110824504b201cc73f8ec11b6e0124218823b11ce201411e8025007e01c40b18e0a847b390c73f87af0f7a478c76b87370e2e08943038ed30d420a345dd423ba71a3b049a08db70862184412c8e7f048a371c31c86370e2e1a8476b8ed30c164f1a039c22104b209149a0938d07aa36ec1298991005601cc11e8e830476012403780df0192006c12185d7044908f69c693411b76094c1108259132201cc3d783d50f7a478c11e407380564e349a08dbb04420964122803f007608ec03980e31b9e4ebc6f3407380de01cc02481631c1d08ee7418ddb00924ee2110c3d5047600541104991a68236bc9a6860b044a4d047298da703e2077c01f803b1b46367c07d93ad051636ac181899116d20b145bd534da68236bc3d783d50f7a08f639b8a4c84430f54110823c9b7710a421b8dba84a7201c4749341269a00940158031274a368c8bb8daf23c64ef412991e0a69b201c44583f29dc71c4c5264e5387a60f5413f938704f9371e9e48ed10bee3c8c9cf8dc71ca639ce15092869b8f4f2476885f71e4617e4792938d1dc64d046e3842b07a63a549d68e7318823adc154934ca79317b49a0938d07aa17bc2f985f11d823b4c6db843124324f1e9a0938d04b239fc9e393c9250e390c0f881df26de08949d58de301f600fc14589910606382a9e4c2a905423a7c72193ab18830c0462053c7a68236dc9e380e30556378a9a0c25b26814f1e1ea91fd1b6e038c9b78de29173177c34348a1914222e20a1c1bf02854f160a893112787461c0b453c185b60b245f853bf8a9a13927e6c5031f994ef66e587171b5d2f1e5e38c4ca777180c34353b981c601ba620c3d306e6115462053b78bca1bb2055c0e30fca202405553b58d72045c28891f2a76700549d8c01d028d0da61ea8368a75f01240b18070a75b0f4c1ea82f905ee178400e8242a7570f4c1ea8ed726e2397a9d4c09905094e9e04580aea74b) (ReplayFast.packedGroup 6 0x2c56773920d1c6d23160df85a30b4a145c9ed423b886e08ea460c3f308663bea455c50b2755225e0c98144909f3b3478e8f0509ee0fda36bd2cf07e519de2d185a50a26230446242758d4219da040c0811c3103f62d385a90c2618446fe920d1c21039658a85651ad5020613a8f1101023bbc07293e70f5a1eec39a85a51e0a150c6b240e59e2209d40408eef27ce3c542d385a5099a3c7438a8f050a861b5c07e80e51ab6213c2da40e58b4a16a46a38479093a3b7c0728d1c909f169407e833d119e20948ed8a7a81fb080c53d40e5815207cc0f085a527de10f46e18efb01fa03944f446d78b4616946b044cd9e3a1c5c74844bb8b4e16a430986111c5e483476d40ad899a101c3f2406980d202b2008c54307c2371c44b87f5115620ec00884d4810b169c2d486130c2238b49068ec281033b343dd82750f5a1cd47888f150b4616a42f9802f1b020fdc440888b110a45ac4098b2d1e3a1b5c38b8eef1d2202040428dc3049e011c42793bd0442037c07284bb1df5213e6e18f150be610947938458810b00cc131821d26a20a1c4278f1881033bbc046802f1e2a169c2d48e33241a021422a825f0102037c057828722ed02166c28e331dde02146e18e4708f23bec12a8d8b809210a42f985a30b5212ec06f82209b0b169c2d48e33241a3b7a042c03304be014c0424d8189fa3c7236bc6d71e392c7e2d385a527711b5e01785f30f6a1eb42d185a509fa0fdc44388df27fa146c6c08d850ac6159436b8d8b163e1aa435686ab0f2a0ef4a008e6aa7fb13f42f985a70b4a045c27686a90bb61b5c3b2876925223ac41548f189e4f168c2d4822101be12fa770c04124251e2e2d385a90c26184471a920d1dc109d613a8e1911321e2c7884ef181f612fa3c5c78b0f6a3bc479393faa72f168c2d28569272d4fee9cf8f049e4f13c47934ef1a73e02a43da85a303c207a42d28ecb0a863c9c6b0856d0ade359c58781c9077e4f22344c6650d111e2e9cf80a91dd63bc476384f127f63bcc2d181e103d216946a88d530ac615946ac878b16154fee9cf8eeb1de23b1c27887b50f5a168c2d2867327f635446a98bab0ac615946ac93c716151e2e3c581c8a72f15bc6b0427584ea38626d3c5431ba909d62778f150a3214449cb8e4f27fa3c6414986591b4e500c1b88275236621347658ec71d9e1fd46e34da78cb217bc288851909de50147778da71d96150c6e38897115637547304da7805e0fdc440888b110a45e44098b2d1b4d50161498ef11d9e00bc9ffc6a11d054ff67888f1509de146428893971c9e3bbc3da81e90cba4ffc76585431b8e225c4558dd51cc24ff4a0153ff8cba17cc01783f7110245d48bc8dc727fe500c73593c9269a0a1c75683732399500e35d9401822a0bf29ffc7b503d24ff69a6838ca72f146427793971e323b3478883dd23a22214596888b102622048bc802f1e2a17bc7778da7811a195c2328da727f70a1c9e44da7811a369a9fcc76b053646029cbc2a127914a26131924091934dac96788c890e316942d488d288fb080c438847c9a6f168c2d38d35094234da462d1450b4607840f485a511324e5a460c78d0b1921c63eb87cd0ced1ac65a587228a931ab440f85f907ba0c2c0a981090dba1b6c0fc81790d620bb4175856b0a920e8c0a788c1118a21944388839064a012c94448a982a2080c3e692212449225632b88a9115622544438465000623229fbc2a727a94fd602a919e88c3195c2a18460a737139c8fd85db27354fce286939ea7df169c2d493eea7e331b4566856518d54fbe02a844108394fb63c485a30b4a145c2c653eb8c0a489a9f4c44b006d4f9e28793aa80a30a4c02853e58b4e16942d4846f08da007c2f284ec9b130b1c6124c1f99fe36241638c1ea7c70abc9e453e18f5a1eec39e53df8b4a16a49eec0a50cde11d29edc78d0b214f6635d82fc88fb14ac294847f08fa46129ebc5a50b5211bc23680170bb210029eac60b23714f4e2d385a526c14f462b28a7aa79f0cec1b553cd866e29326afc5a70b4a356c2b18d5ea7970ce417c53c9807e478a09bd1b7026d4f1e1df87968fdb02bc40687eca50308243ed87430ac60ea499f92810ee14ef621285a70b523c546e1843708623b3476f841d083600542eb83fca773045c27653ad8c0e46429d5c5a70b4a4e1a9d4c11523b14e96277850309f237ec6f5939f8d7247ea9cbc1c30b1d4e1e08b84e6a6c30fac4f253518c0e490210fc2a9043d372631b8dc900dd4d3615493418c0e4a4298bc5a50b524c56331846ca49b015420e524b8f9a1dd290cc759031e0e3290ac3af07462952741c6570bee3a0a358c6b10e8a0bb28f7c05f249916c62cd856d0d9616c458ccb4b0e3d2bfe58c931715fd46f612a91bca383076492551ad809a08ca6e3c08d1b8d452e30f841e9e4f13142af85551e4b150c6a84f238cca1a2a785c66308e13b9633784729d7b038c75cc08d015d3aae2c681850b2d3a6e2c68597030a157274bc69f0cf5118e046865708c5391e30884310092102240ec3131c8e0654482881d232d090619382409cb3184c9794e4b90821fa2718c32705f5388e32b91ac9c3f1c4498a4e1d84ee062c1c34e0784660b7c6ffc855108537e600f80ca9bb70f4c0df8dda9beb0e8c36e4de998621c7a6f3c2a326b537560878dd49bb71e341e24dd58d66)) (q (ReplayFast.packedGroup 6 0x4f7c70040fd9c32020607e936f010203f40de85a30b4a163c04088ab1e0a020407e82bb08f614aa15dc517037a00ec3da87ad0b46169415d85930f260a9c8e580cb0bae006c8cf452b8a2e1eb40de87b50b46169c2d285a91dbe106c2eb91cb0f26164a23dc7bb0102145c3d687350a2a03f40de855f1e2a100c15d84510ed614ac78e8f190f163bec23d869f0e2a35023c5c5a30b5212e223dcf191b363c542d185a50b523bec34f8b051a5234f469d817908f624523b5c0070b46169c2d285a91a722c046938d331a6a1f4c0bc8d37108d11462148ecc857714540de845108aa03d411ec0c723b103f60038dee810b08542f78c9e8103001c3da87ad010a02043c887970c16472c6f7408181fa02140038f150f6a168c0f485a501021e2c4ae823d12be0a7c1c682bb1182182ca0193890ed63c7c71b8ebb1cae39d4158837317ca158c5f3476b83d21ed41c6876b1ce23ad47288e350d420dcc1588be88ed7168c2d2876b1c56236c720495f807e478c15d88c092bb3c542d185a51be237dc3b2876b1bf6378430593c9053a4e246eb8dd311b70ac43508c230ac6309a460cf291e421dac75f478b8f16182c9f088c11bba3a6474991cb0ed639f2460c1ef0f761bb435d93cc8f170aec6fd8f291e421dac11e8ebe85770aec3b287691bee08f475d42bb9be23c7c3b38eb5047b0a9c0dd83c6843b0bec1c7408181fa02140038f150f6a07a410e823d010237c478f82a7053e1a8475a838d1a26334c1c98c8c847b16946c98d891a11020614385a70b4a0aec3508df701020a9c14f88711d76395c779878b042a0f841f589e527ce2c7c73a8ed50d520dcc2f9823c912f0d4c264c16904eb48bc1ed421d8f5a00fc78a87bb23c6087439b82750d423ca474c8717177e0b4468a427584ea0aee2d185a523a909d678f8f211d261a8438b8d98843b00fc8f19177252208742f685d90bb618341228263163e09d478f8f211c6a3b3c6e28f070d42011c21b84f7177a30b415d822084eb168c2d285a908da09d4264878b9de6150c78442759772364c15e8c2481fb02140038f150f6a1eb42d385a50b52374407e8e211c3617bc3c58e250f221d944698e1307c2195c4ae895f1ace150c70a89e51c061ab446d8b2d04e91e2e70d80851c42001c6e88f150f6a1eb42d185a527aa0a9c3cb84c98d424752042c00726de37ba003c007262e021470c43718a124e7a042cf151e32001c44b80851156132478293df0d560dc478e44c99d9a4f7c72783dd115617bc9ef82150cb23c141b88f1d09ee4744440880d11b10dc605484c8810b4f7c72788971e2a1e2c3548b1f010a3c7476686a9163e3c143598e6f28063c44278837123651e2e44b8f151d9a1e2c406c6130c2236123c5c5ef1e2200bc1ee86590526085446d88d908d22034440936b0ae64742042c659042a17bc04283dd00a21e2c78384f70d5648248e840858cb20a4c10a85ef1d96021476783e30eca1aac234405187ba13f402891c523a1225e44b8f1d27be393c44b93d70a2a18349f380a91e2a25844608f0492c31eec44b87ad0e6a1ed428a87910c1a3c540f985a303c216a44b093e91de125860f985a303c216a408089f31dfa1d943508d9891831aac1f18659052608542f784cd1e224e243b28e330c2611a244bc51927ad132646293e289770ac470340818b4e16a430986111629009600f8140801304540a040078102386425d802f11823c5401780251156258400388971d95001e01288970bde00bc0048003000e169c76380850cae1a8414c91a311d645e446c84650d56132c2648ed90a2e35fa427c60d14a512ee25d884f1e31258676a88978a2a476a427ce19109e0a1c9a0484f810238649f58f15112e17c445580a90f6a07cc0f4884f1d8e3b2c04283e10d5600fc9a686071d424d0415080a7071a391410a865d047a236c1b9884b1cc2215c08a914d05ee0ac411182371c59213e9a08f150be21b243da81e9269a0a841c68df51c8e0fdc4b0888b1d4e204c42780af01ce3aa2723c8ab09ee3c124b0cf150be21b2445583f71116221c40988df015e258407386ab1dd6213c77b4df5811a022c7244961815e02cc4b08df5075e38be65b82c917c137d64b086dd074e32ba4b0c39d1be923069f58ecc912f020470c84bb1e32230444b93ed1de92306143829527924d3475f4897912e4fac9f68ed8912f023478a85f327da213c78088c101ce4b42427cf150be602349f585a30b52213c25f84ef01be4b441fb484f9e2a17cc455884f1116204c72344bb9c32020478a84bb112e13bc28a85171dea3b6435082991d05225e4b08657011a17bc14c91a311e2204444b80b292c322ac05481f30b4e07842d28eeb1dea1a8446292231d4e441c1eb8e8504c603ec6de80e31c5d12ee78a85ef010238644558e6305323c9c77584bb07c61aac01f86a123b63b1c27b8bb707ee2584440888511b22cb432c867d1c921d9c14e8ea6a3b718342004f279e2a17bc32b8f27102623cc8d14f27811a168c2d280b30326163a731cf270532398a793c6571ddd398e0408e190a2a13bc78a85ef11563c9c7758ec707c61a8473191d09e4f020470c851509de3c549ff8ecc9dcf064c3ae85909db710dc4614ec38c26011c12782329c8f168c2d285a90b1e12fc0c980df016938be4fa89f9098e27da6c0c5f31181) (ReplayFast.packedGroup 6 0x47c62c284b8a3c7122c34e51db8916017c20f41ad812e06b406551d1972e0b1c5b851c9864a4ce41ed51c78fa63e028dec20121d941ee89c901f061641ea8d1cb7b058e2da28cfc12d230348842da5177880a14c28aec1d10339452e10490eca2231f043df81bb230502d605a90ef83d603ea3f3d20b0fce21fa876c7db248e21fa5bad1f100dd26565cd8995058a2dd2875c04912b1264e3a391c8931f263c16482c71325263e5b782db131d3ef608f84ec9f0f1eac3dc87349f031ac42da4aa982622aa205ac5d90bae1f046cf8b150d3902c637e8722800702d400180b092b300ac4ac4f7d888e01548a5495980de25644614b31969616d2597cb97165e2cc415f8b74965f0b5c5974f798716046437a48f78fa223da7b9c48b097123de37e88f58d4e1c8c48588f691a3234447a86a69e4f3c9c7b9835506a62a4a7b9cbd31ee30d7c5254f279a2231641ac8a669e4b344c68886cd18b13c86366835521113c7e5e989af0c6201fc62640c9813203226cfc1d903ca03ea5c6cd9f176a0e7c5c64d9f9706367c5bc48c1805610dc0238ec3118201ba783c20b03850b2e1658cf09e03054493b4efd88b22e92775c6131dd53bde10580fa9de304241524eeb805610dc6f88dc9808e2204445888322c6201c8b78dc89db74b2c75442418bb6175c1938241003a0bfa767c203253d3b1e10191c691cb17a447249138bee244a6e2c7091b8913462b084d09d6b17dc9fc49e5806227922d8c7c90b6120762fa881c9d2f17bc74b4ea98bde46f2749c56324513a163e692e69cfb15cc96e4e71895249e2416c39f10592b460fe8ad09cc700bc1fb403d8be600f272cc5f72301395e14893669ba70a4c6e94d2782b6349a728c24f1cb11b0e38486c286f30e8c1bc4e49841a4ada723c1fd251538de3ef89029c6b0f748e8434d87ba0d3242bc21510ad21fe3ed887e810304940404e2d8a224d2a70dc5a522b937de0ec81e5020137d61e183c703060e3a6f8c5f31db5375e30691ca9ba7022c32c8272828700fc0a14dc58bd21a3c01184150a7936ee10592c69b4f1c449714d998c3618743e2444d8bfe11326c9c5ff231535fe2c08d7e86471bf41914d8b8c0209aa6c4c5b325d2120a6bfc4d7030a15622eec5e30bba192a69dc05d083910be69d8435085e43b269dcf7f084e3dda69cc1e303b6071269bc623083d34ce3e087b90b4e057429e8d2980b207d2255c4ab0952129c4f644ab93d612ac6b44d27846e0ce2669ccd301d2039c79b4cd39f0a038c7de4c9f841603540fa4c9b9a4e326c6698431193d326e6938c9b1ee610b47bc4d279a52334c6938c9e9a53326c7b84d2799a610e48754c9f993e43ca669c43519a53426309823299a710dc2159110993f10e421790ee9937326c7c384291ef9326e21984271f013096133923686d3488c8c8860106d12f9e35f82fc962b16a406b81f4961b08040b44ad387ce18ac3ff4ad18aca48924b0c1fb040a08044b249578ade40724a3c94712ae31440968a6092af04cc0978a40928f281c565813115e122be1c9839715a522b61c9839715a11fd633780a50b0611ca357c6990bd5196e3d587b30f21174e3ee87348b33169496c44d191f24ab42d7447f83fa068223ec7d3262111d623c8d4a88c3169c2d28f110a0e4e6a203cef527be396a175c259043d0a9635682ea810f1f4c10192a9263900f6214921c800f36141ef81e103d216942d4862f12c24fcc01e8def1e0a001c01681250cee0714788819701220a9477793df08de4c5c72780871e32085414980b3161e2c240568808854b150c58741618b4e16942b28d5a8123169c586403d92c200f4304840112c2451478888711dde4fcc7828543007a18247198d8509de146470c810b266a11842128efb27d2370c01480910b9217bc26a8f19115e2d6c58a8807048a4ebc748409192c236148a28f1110e23bbc9f98f050a860a941ef880d0b4a0244357865b12ae20ea048c9610a3238643048d85228a3c449f98f05054a38cc406809126de3c62048c8f110e23bbc2a183df0b4a11d44ab883b0d6621c4777810b0a86366c1ef85a30b4e16642d285a908c2356c6b08d471df6058420393e91136370c53d802908fa024400944618b4a16a423042a592c24fcc78285191c32042c27791451e2221c477785430c1238cc6c285a50b5222b43fa89471b4e13442e785d302c23c6499a8425054a3bec230c4791a8d0a9640288711dde00f41ef93e91b86012401482550fe601bc043809301be393c15280c882c339bc4388eef0a86366c2cc85a508c2119423c847f01223bec9f48dc314f605840b192f91d220c9c64d49478216251a4b0c62f12c203f25dfc8d31ddd11d632a865708ea3bba4b0c961177d2f9625c8efa977f3614201862f08aa3b344f984510be600c41fa888322de222c403888122d600c44f985f31b0a370c12a8d8b1b763bea5dec6bb0dd92ee69888b1f9166242258ac60b04b2088a580c4f91e0927ce4f98b011d9a140c78e4b01960213bc9fd4b0193e613e476649f38c1a27ca4b0c9611c65294e01493ae93e713bc52949e589f20fda4b0c25b2689257e1c98a5692bb09648e14819821a206246dc1bd0b1d23068b187fc911f1994152878b81320a023b5c807111d1c562788f248a5714449d5447b8c0a462a23ac5a50b52026c23a42bb9c26)))) (q (q (q (ReplayFast.packedGroup 6 0x188c8ed5481893a10142da92e924cd51fe0fd83a707b551f610384a30b6950ce2b69432a8f70d549f4545383f60ebc46a8c3128a551e60bc87f6a8ef17842f2869ca8eb04b41d3946583f251941ed5473825e08041d7857311aa519643c887b104a20c4a324833834220cc8f3542b829e1bf4a154b7980da4c72550caa1153e0e5c5bc4aa1874e0e4c55054718dfa2d2a8e8d1d1176151ae3e6812d28d551be0f58102a78704b49e14de983d604025a5c35f260a1b346f440b1840650a45a587d3016151b626c853aa5db1f240fe94628bcf179c34e51af82ee0e748d7521fa43e4892191c12d05ca05a49768322a83b080c0a787d125b204b4352941d02d151ae2b89466924f018c493546996961c829fdc15f27f5518e1da9462a8cf07e491288cf119a209440d9465a7c205a2a31c5710d9a50f6a1e9224a443080c09681a103a248829fdcfd327f54bae30d864c86f30de41d1817725d5518630d864aa8bf1f5c365856d28a61c843d086a10ed90c6609886d10631517612c833aa8b72dcc1638b98a8b3197c34546af8d361abaa2bc6d11fd551563d587b90c921cd2a29c7c90d961c7aa28d21f02cd3fa61a984c89fcf3fa43508fe6a89f0ed4551544da0421a8480f544b8d42440aa22d4452811132610084c8a89304c4368942aa33f053c1018341233d132609683a70991511e29d853902ba107a1f5c3eb07ce14e2964c15f06764654434c3eb0d8a17aa058c869261e4b2405841af835e032aa22c6fb11662424391472582621c92a21c42308a91c96368816e8e431c943cf8720a8831bec391543f89b24652a1ec8cf119a242c470871f0f42479aa1dc3910fcd504629e94110a71351604e82809a63351469886d118cd35ce6b986d118e150e6101814f244149f6068815582aa49f2a1bc74302f21dc441981a0a86b1b545e9542392162384a1151bd86be46f2a11c6cd284549f620286ff24f950ce1d487e6a863053c3e692769a371f2498283a90d9a346a886c71722414256852909508524232742c60d0c1644322d8c2030b621b2c3d08e84a85f0d4c1d291bca85b160c927542ba7861c7a1bec37d04fd20fe096883ea8531f4c2da5221a44216ba423c12d06b21f4c4239180a84f057c19d52bd825a0ed47238571119e2334412881b02ce074423f483f876a20fa925d2bd249550960aa852ea59f129c47b4b1da59e2c7456a52cf825a04bc6404b1d82622c72554d2cf15522a7a967c12d025e2dfa901c2030b6a233440d812d23023b3c0e880e303391dae90185b288170124205876b00dd27364e189cd029e4b3aa11c76f0f421c7aa10c1f9284123de31888f6a84304b40b45407894e501aa0fc14f0fa24c3c98986a5283b209c48780b0a837129c46854198a7a340293ed27d0905505e0a793f8a82b0544a04806d02d9402e0b790050852402aa09c571075e1f9a40ac5850a4910ee24f87d10c621a9c40a843a91a3080c468541182b213aaa07c4031b4d50260a89408908f0744423540d829e0c8a3f4c06f021b04343f4523f8c620824468487f8fb648fc43f540b829e477609691dca813101437d853090d3080c43452358fae16d28eec1f9246a05a247ac7d111e9254e8ee895290e718c44394a25944a288c1638a2aa80f18c4468511180724442a02c4b5246123463eb88d10b694ff67c886a11f254fee6d3840d0d394b5e96b8168a7f31f6c93b4275840204b41d3827502d54cc61079330a7e704740fa4d1b9a3621da9f6c7d7094e49da9f4c3a70fcd443e887842b21e14f9e0c7818709d5461e3e9816d230e1c7a4cac15f0671241e2ec85d70d3923f6412816a90e71f44483481590e623f2167c2cf132903ae10385b5102a03aa8d6c619235926564c78994a553076c29e437f823a0dfa597c1fb075e235248fc0fb255203fa15ec2bd165d1dd609681648e3b1b343e5882f1062242c48f91e70eea1e8438e41cf8abe1e5a0b7c725121e209c0b5c16f039e05aa9f0c1d1034120fe2b88e47107e069238ec6a10e3920b63e6882ca597478496583eea7b729b466b835f1a45487690e8334a7af14ec90653bd830e1bd29dcc1c1078d4e3e3ea926c935b4ee49c7834f06b226b29dcc9c517a60d044b9434386862f4c61c834f14950d0e9dc8359068629429dccca906822a4a9d7d0b7214e1a8485253ab951a1014543526d840249b233accf10572304a166c263052d0b2e33a8d24857b0b2c16882bd059a2cda165c2cb16b20ae45a042d380be08fa167c2d3059d4e7e023895885a70af416982d113354e6e3cd8636a3931f5410091c8a6cf08049a5c3db18621c8a99cccfb2296360a97ccc592296321a973ccfb0fce360a971c6d10262408a96ec151029e3292775cf9522724414775904a96331b3458c85b492a73e444a98f7686ff0dfc17e4e7d990e2c8c6c18e7d1b2d4a2e62c8c65190e292c9458c78a5b3080c37e814f0fa64b62167c2cf13b60ae44d352d98b6a233c87ac82510ca242c191816906161c7a813c6a121e940468139010a59f0b9419152c7a2421a8489152b7857a0b445f750278d4a1a8c8135011a0221a8480752ad82621b4418d52a9841e12e294fc7c90d9a1c7a8c2c7c90dfa053c8c25279841249e2945c20124f3127487652478fa648de10185b4a45312cc081521d82ae0bf28b2d165046537fe1198dff05b9) (ReplayFast.packedGroup 6 0x445c21091ef003a362c17e93cea22f030429d841724c2136c8914cfd8f560ae42cc80ff0f6633f41538796a1e33e148788437224133f615c859901fe29dc8e880c101721eac9188cfd01ae1a643dc9117092614f464d83e90fde15fc2ee82b9028a157c58193190f1a4fa435d821b0d5d4fa63d987b9071651749d790830bce338298cc7b30f561e4ca1d94c8a22f1ecc3d587b907ce445c8f78bdb04360a9c35786bb0f25445e1f387b90a76105c10d9116a24713842c751178d5e138c9304cfd85721ecc3dc9477120e343467e853d193628cc5e393db1606445c2af85650ab6347288bcc9b05720a1c3d987ab16060a9c3c986f109de445c9f494bea22f3e1487891212246445c01593fe99fb51dc311869d0cd24c8498c459985721ecc3d585990f2233f4304821907f933f63d587b30b321e44a308cfd09161774a6554618bfa5182a65c7ab0f6616643cb82b919fa035c24584b509360a9c3d587b30f2e0e4407d81f72995166615c8cfd01ae48842cc82b929d30864a73c21b07f9488610580c101f5166667e848b05721664a7285dc99bf14842c74939a9c60a122eec95327b516662af8cfd090e122c25a80d709360ae43e087b91272163c66f94610bba176c910800d04c20dac8f894e7017e02e407b926122be1662a73c7b30f72367c877855d067604848f94cdf828a539c4a98a33178e2c0c0fe85af119a206c66f83a7128e513467054e787d6488629c84e10a7a0574888d26121dd24e667e848b096a035c24d82b90f821ecc3df87ab0f7215fc91080bf017203dc49c94610bfa176c3c9893522223ef429049398abe1a6434d82b90f661eac3dc82a70f2651bc37585090a72254c5198bc7160607f42d788cd1036337c49c85eaa4430ae43dc90ef01f614f40fb922112a6539610d9460a9c7007c17e52218abe28cc5e38b030b5e233440d8cdf074e335a66fcd2124422182581cb0319bd519e3eb946699fb1eac67e94e1a47212e2a6fcd0b0406299aa6ec6230835536e797851ca1df076c87751f181aa056c0304cfd920e33f48f883f8a9b32f4c1a98a6994d22a4a67ec2b928ee52e467e8d3729af254c69acbff19ad252e8a5894a99fb035410d891f0f661eac25c858523961bc43c942378036005411b915f00c1323e6a18ce11a6a29ca5edd3cf04d5293e64782c717b528be52782c7145d307667e82c71839533e8ee8ac528423f9c189906d860e41b2a10cd1315ee0e8c65b51dda1123f84185906682ab2a345288155150d2bce3e087b92576246c1354ac395862be2534ca69058e28ea548ca9114b92ae60fc91dd033a054440d8d0110ee1f54a3f4a41a99e2902519cab915d9218652d82c71465217618b886110ba209c4368ceb15e60544a1054d59482281c1da8a6aa9a707ec1008a0f058e280aa68c35f06aa533e52582c714592bce56f873b15e551be3d987ab0dc61e4a98cc7b91a6e017c00e826b05fa517296dca7f15230b1c51a4a37952228dc53252a981fe1ee406b848b255203ea51bc2c7146d34fe69388e4928329344978d2725b524d61f59318925f250449a8bd306be24ba4a0c94112aa0d644984d358f9e51d2179c5eb05e64982575c393074e0ea45754a7783b651ba53ac8af199e2b941da8c46941329d45048a76941b08040fd82091419318e53281f915e92c0e5388d3f18c62c0c69a87d5299b054426454cb92a6335c8768d1ea8bb51741b554c999b2296c62692e319c55296a52836aa98f0aac07f54c58f661eac2bf8796980f301c67154c39296337aa4dd49b1a15252e4a58d3c95732c141638ab897ff34841638bfea3bf477c3118454a9830e9ca3f92ab034952de08a94b6a97f33c467784a119cd52f68348bd2980f0b1c60354bb8bf65182561cac3058e2c9255fcabf164530ce6268c5911ee30caa5cc7c10f661efc3d58d9928c2176434e4abf858e2afaa5bc5e9264d52d62b58d60a9671bac32d54538bee2562790c3a91e4139f60fd83a728fe4aac0ce4c49874e0ea459445e98bd20bea5eacac515620ebc5ea4b279cfa452c5938c8519022b5464686fb28a52b9e1d383931569179e2f38ad5072e31222f3c3a707262b9a2f1c5e30bcd2b1659382c7074e0ea45624b27874e0ea459354a98f821ecc3df87ab295152c61c783c4a95f36548a58d109a1b199c2384c2981ae12e2601cd951a1a0b1c614494b858e300a4a1cc87058e2f3a49cc94b12720e9c4a154ad8d7646fa04ac097012a07d2a55c059083d06be04b81ae814302840fa54a98c52090aa53c6c90f25528627c834ca937316468992ed15ed4aee30d862504d52fd62b18bf49487069c0654a0994124bb452151d183b24aea15cd1d129420ae4a4d8cf0a94b21a419d54a3886e3cda6fbc20b1bee0712481c20f1205135e26284d7263a3082a50d49b182537a60ed8de8a93f0d7ca395479a8f22082568c12d03f21f24366942a9327166c4c98ad0a453035c03f922890671d0c2b58179106552762b18c6aa87b1b343e9943ca30f053c37e82030d9a4b640749186a9374adc8e85499875604bc2b49464a92f054437d949586b25122a49c22706d609aaa48c56b19d9523e096944ca78707e49e1548d8c6242ba537c4a114dd522e36486bb0e420cf419a5489869e02c2a43c125285543d60a786fd21e952162b794668d6350a437d86b0a907)) (q (ReplayFast.packedGroup 6 0x21f48c0947f02a2336a56aca0f28262a5251fd36f017d280e4a390109287434c35090d0927733cc471c2c7182921568a58cf2900b2f4c534812d15850c564a18c5685c30b842ae42f38fb20bcc1ed90ed10f2250c51b8abf10be04b418a47fba54e538c7c2479b992632ac56e9413194d124e56a8ac5222d0fa61f485e301ae124a2f3c5e718b232dc1ce8af68d330b1c5ea465b8fa61f5468543e58faa4d2a179c2c7040207ec50142e18ab6137c2cb410d81aa018205fc0bf05721ee417083e7021a017ca5482190436096417984b30d5e03fc05c8d3e85e7017ca54862307ce1a743fd920d0cd246548d581211e5e498499380230316029a086c3e505c2188c05f82b90f661ee4135821b021a03fc53b91d1053e0a9c1c6836b17b60bcc79794770a760bf400e8422821b0ae41f2821904d60cf4170862307ce02fc3d59233084a037c12287b9093612cc21e94770d3a1fec334865b021a367c87782af07220dac19d8699295e1e6c00e81210a76477a3cdc39125f20f9c99382fd014e0eec0118415207d1a669fe90450d42011ca299100821b037c21e86690cb6126c19e83e70f5648cc21282b90f821efc3dc80c1017203bc07b82a716060dac18e915f067607d408e926105fa011420a921909da043232dcf93220644dc824865b1181043633482b9050e04343cd8f771f063d247c680310d311e6e334810d0caa0ae4143879b0bde20143ae91ff0cf2163c47584ef22c608847289038900b46fc2c985211dd640dc7928b271b0d1e6e880911b203e44a4015869989f23a0a086d3fd208a513435082130052440488d9061225201bc1ee8093021604321f2c2e107ce02fc15c87b90c8e110c07f8a7707ca098402f94a924c20cdc179812127ad0f9605f82e1088629dc21f842501be09143dc82650672293484790b11eba40b42fb939e85e7188c1f3869908220bca170c0bf084a037c12282b9050e1f043d987bf0f561ee449d8457096651dc10c82e10c52096434e87fb0cd20f946cf90ef055e1e6c19b8855100a3d749fe8f26900b3dcc4028f272162425c857909f1f56184475c927b1d5120164008805289921569d483b9280120160b18a90900342c435090ae8f37037c3e087bf29521e6c00e8c9f02810f9617082590572086405f893b08aa0f9422b842501be09143e087bf0f72030405c80ef01ee2c0c3cd8d2722be323c579479b949a52a485890971eba42bc7f280450c2200a45ba8ea885c30ae405f893b08ae12cc22a83e509361eac919842501be09143dc826b067a0dac18e8da71f6e367c8778bdb11c60b847a88f931f223dfc30985ef009a08d43cd8a3e85c351dc15c82870b3220147cd82af072252bc97c903f26420efca008f7300de200442a82e122961f546a0503f99e2452c3ea8a371b1e365c37d8b4a9f3719a4340869d0c1e4bcc81f904720923e8c754802724f63ae2471d3fd0b3241144028e51046a18648894805908a458c40288e31f35411682386a120913ede07780f722413e6e2cc806f004e3f1c7db8fc50c223aa27b9c02700523e6a49dc0df048a0ae414387b9127603fc53b826504ba0a7c19c8a4d214642c484b8f5d205a413c35180490c3212ea6c5d4d129b1350651b8d8f299a2c8a632c7d526cd24ee05f842501be091415c87b9096611242f1826504ba24ec52683391a4e055c888493ba162423c84b8f5d0bee43aa2ccc049008e40f205fc2b9017e03fc06087ab2462166467e8c4918ca03fc93794e7018247443d990f1054e0a7c49d838d1a7b179ca104c659a862c1469e8d4114e631941ac92ec99fb539415c4c8d894e30441638cee98934b1c35286a3226d282610481fd0406281a32dd0490562418a05fc2b929d20ae4a7280be8bbb417c1589044817f166415c87ab189248e432d80c1017e03bc07b84b909162c0c4a985dd14122f1c519948f1a412c0e3e087bf2305196e62482b90f821efc3dc8d9f21de196c10581c50392327c58a83b928ee5004a2e8af28cb743bc3d58c492472126c2cc87b9191a122c29e85dd12a6196c5814c8d8f563124a70465b8cb62f1c5198cfd0ae2452c6724c498b320ae46c580c1017e3dcc25a8c491919448605c80bf0f821efc3dc836b04b247c48af833b191f4fcc9304c8d8b320ae40608953178e33f464690db21ba1a846904c8d854e0ae2624d477120e1bb42af82b90c46107c8ed801d04d60a9c0a0833d18922f1c5198cfd261a323a624d10f191a2f4c5618c49076a3452646d12115aa18c489b91390ece31c256acad518b20ebc6465121958a445ca268631062644e288bcd13076a2bda887d0db217610dc7b34f739b1612e424587b90572166406085970b264c244a985dd057203042af865a94132824538465b978e196c5194d8b9b1612d410780fb01aa34dc0698599016a51dc37682b91ee63e1415783c5037e161c5ffc95317fe53227c2c66905093dce06a85e321de3e141358af304323dcca544f858bc643bc3dc836b04b22f6c10c8f7385de4c9a6c5cf730f7243bc29e89530abe166415c8bc70972035c9108a330bba196e32d8cfd958a335a32dcb03191e282409694668b330ae43d987ab0f72166407f926f14ee02e49188cfd07ca4cd41fe83fb0cb61e4c2eb85d9120e15fc1dd80d708e6362c2494cfd8572539467e442f885e443c7c24d8b8bb6) (ReplayFast.packedGroup 6 0x18c3d9814d03c607ac6f4849b10024c1c18a89631a1625041c88393055e2f6c666480198064fe468847fb857203b40a4820b016a01fc03d80750f661eac3488801149a362c19e892f254a1e6c0f58de922be055c0af87fb096a121c41a80a7146e2904534886114c609dc2cd87d30c62295447e8a6b077e1e5c0e1858b028d23f637d86cd267a242499947fb8f7251dc12d83350ff60bf41dc82ae906b362c5ff8ad48f371ee438d46f58f661eac2c493c68a7f0b1c9828c2e86ef082c3e08b15062f06040bf81d7927a1bd20a4c1491e4e052453f837701da20e4a3b8907029214fc05a807b00fe01d469b81d71ade018c3dc831719c22bdc67b81f9282a506229fc39115e6124a18bc0b500f601fc076837700ea20e469b814903ae35bc03187b9271e1c6c29e92dc83af35bc41c89070bc6083c15c80630d2205340f181eb1bd22c0c24d8037062e29cc5338a0f147223f454383cb29a614fc2d080d110f6075c4518177252a499c52b845b27561a3c34cc277014d0c5e483947705720c5c579839107764e3c65b8c5917f22bdc67b83cd879a05dc0fc812d0b421a6218bc4930dda4e3c62c8ce115ee344c792812d0f92402a0a4c0ed06ee20e44839477016a0ae43dc814915e60eec593831702920ddc0768839016a01fca5c820f00f61eac1318b7501e22c0c7f38903128d1a660688834862f2a441bb80ed107251dc483814915e60e4456e80b5058e1f4403f94b9041e01ec03187b904c6096c5ba80f116063f9c936814d029e0ce45e0812d1565052656e81491b16313c1ac8a908293052456e80ed06ee20e42f180b5041e0ae403187c10f661efc3d5879b157e0f1414e8b7501e22f541c781f505c6046437a80a7062e199c23689470af248e218bc7d129a614fc163887910be1a645208a3d0d9a0c5a5eac18b27791a660a6926c829303b41bb88390bc651dc15c80b500f601d43dc8391055e098c12d814917aa29320a4c0b500f601d415c80ed07220abc1bb88390cd21a740a482630d3251dc48386ed0bc601fca5c820f0f821ecc3df8b7501e22c0c0fa8bdb1f0a007c17e94cf189d2f6e13b8f78964f0cf4526825b243a1c6a57fc1f90f561ee40b28bfb19f232e41e885a101a205dc41a814d02a214f46814af38f661eac3c987970b0a1bc256ec805157e2b566c58cf2957f02d403f80ed06ee20e4a5c820f00f6098c5ba8fe701e22c0a41cc20f01ae12d4080479b984a098c84386a1210905960fc879b10f221ec4128831247205942af93e08f371f641ed4377816a01fc03187b9164e0ddc793879b107229fc678865b0f661eaca69853f10f220940b58b1d132646f43f3849b0abe0fa4a5987910dc61abc57f82752515264e55f831490731ee405a8b2706ee1e6c79387b30f560e443c98797107223f65208a67074e283a41cc55f0cb6018c41c8c591a16537c57b9225025a23f446748398abe196ca69883913260c5241cc55f0d92018c90588cf104a242c0b5816d08fa2c740a6814f0a121c6c29d8ca48f373c9c249949b0f362b5451b479ba936018c9c7814d029e1e6c38dc26315b90dde59380ed016a01fc03d807505721ee43e88801067a24bc5268d8b182a28dc52088611462281c2cd8a090c62129c1e885b5119e232c46b890b10da323c5ed8391077629540bb837705662bcc41c437786f60ddc3d083050e35323e5048a0714d6535436685710e361e849704c159002362c5938bff86b2313a5edc7b30f561ee4157879304b6522c5eac7fb06692afe13a8abe84bf0cdc12f833a96eb309413193ae900302d4612826310012c9e05a8063180629a45618bd3100a28245938f271a221f6c13a4b2797a602d45348c0300fe018c3dc87d7147e0cf45268d8b19c6129c2da88cf104a059c579c14d15bb096c19c4a3f8fae3b3c13a84a719c5250624d80f3146e452c533493b9ae233c4a098b12915b4e3c67840f38cb6018c3e087bf093603e40fa814d24ee4e3c68540ed816a03d41f480ed01e60ae405c80c100fe01ec3dc8c2504c6096c10d82a7053e1bd401b893b03c6061c19c88ac92771f043d987bf03ea0e348af88ad949a4ebc2f390812056413483e9085056210cc602485d823a1bd229fc7d507b50fa61f383e885e72bd465a83a31a1d02fe2b28cec816b02fc15c94c7016a02fc32f80df048a0ae43d987b9093612cc25b94770bc6241c34e86870c1e188c31292bb067a3edc15482a11b3e43bc1c6945d05c63cbca0082fd0a7e007c686855d1e0e0ae414382f30bce41547b390330562166470342f385720a1c3d987ab0d2224ec4a0855f0f2a1b244568a37062a0bcc56e8af503322172179c2c715ce0bca456c7d1141216d4467890b262233ac87682c7115a2b9c5e149418fa2250451b831513262b740968af4932751d455f49418fa228242da88cf1216250467586fb2622264c56e831320aa3d9c51f903295bb3d247eb8fd1147f16641588dfe932730fc62a8acb079a264a4a0d0ed09170b1c5738bc8816b02fc51f80ff2976197c15c87ab0916083c25a9239016a1a7434387890c460864921858507fa05145ff448b947e03fc25c8a3f1b3e0ae405f82a10436086407f94bb093643bc32f87c10f721a6c06b848b090e2c549549221014e0ff40fb895315ba0cf44a04add978e28cca618d210fae48d443088d7025a))) (q (q (ReplayFast.packedGroup 6 0x25d44cc941d132d1c7e2f484818bc6268a1bcc48106f117a62f482c9058a3402353c7d30406462437d80e91f0114fe16389d0890314fc16d84808bd32fcc16d8c2086f30de44fd45e393aa0b1c4fb453f9a160b14613449f858e26721a1c343093e34441628c2a893f26a48fc4343868627fa245ca9314760b244b9443b887626444b682c712cd121e4ed89bb28fe25fa240c2c917ed10ee5338971058a28e21f4c3a707c90de64d282c713b10d0e4d489dc862b0b6c1648bec82cb045c28d4155882201820a4cc05058a3382079d0a91fc60c4c84040f185ca0de2076c7c91a1d02d605a807f00ea018c15c869101da19cc32f80f10292082c06080f302aa34dca3b85e3120e4a9418a8a4114d228dc3e9816514e628e45438a671e4e082493c948107220ea454681c903862a5470f850b0b0648020b2ca69146e21841a1923f14be10ec6d38a6282ab03c40aa8a911e4d055605a80f10572052453480c1107228dc3e9859b01ae4794243849b01e6082c03d87c10f661a440aa8a391266299c8a583d1254a08241c88b150b6a05340af915f119e232c54680a7116e1bec2978bdb11ba131452b855d0e8e2a3a0aac2b90292035c8f2849b016a03c40608839146e03cc534820b01da19cc03f87c10d222184318923f11ea24c437d92a514c6057c58a40f385720524060820b01e203b432f8673016a01fc03a81651a6e178c4838a4d254a0c54a3b8a690f661a443dc8a3701e6166c3e98a73147229445438a6707a21bf4068849d041249e40aa85b50722233c46581c91216227446e871f09021d8422d8a95285a162ca084165816a03c415c8149018201fc07686730f661a4406b883923ca28dc24d8a4d148203cc53382a90542452c6bc895e829302d407682b907d205941f480ed05720aac41c8149057202d4076807f149a01d4a5480f129761ecc534886106d62904318902f05520a8484285e920a20ac45738a3087d303c405a807f01da19cc3488a3714d2282453f940710c10d0e1a18a6f14e10d0e253849f150903ce51b886114d24b3c51740f181da197c05a82b901e6083c07880c11072178c48392a5062b1a1c2c483bf039103c607980ed016a0ae4078816584c6197c3d987b9266251dc34e862505520a8438d833503c6055c1c682fc81e303cc07682b9055620e40788149816a0d0c076865f0d3a183c03f80751a6e52a406f824505720a1c3d9836b05520a842f485e72056413483f82b1009a381a078c14901e60ae405a80ed00fe52ec03a94a90ce601ec03187b30f560dac52682a9054217a407890852056413431882b114662f1c5f6812d02c903c63d5848b2462083c348849b01e230cc5818315079b04b47f2414981e60ae405a80ed055620e403187b3149a0f3465482a90542053c2f48148879b2f4c07982b9016a03b403f8075055620e469b80630f662934561880505520a842f48aff073a0e9c65c4315946623dc56c40f3816a018c15c853f079a082c0608f2707d21a9c32d879b029a078c0f58de902be1efc6c783151a161bec0798201169651241c88d971b06162c0e446a780c61ee46ca8d110fb6223a1f4c0b50a7e0ae41e68f2701da018c3d982a9054235e41f4865b0d4e0c546858ca7199a053c1c9938e8d4f030410580630f82080c3df86a70bc64a940e181c9024a157c90f816a8d4f082c06b8b1523ca4a9424d894525b225221f4c07f00c623f21e6c6a7016a14fc076806305721ee432d8f270ff620d41e683e90bce200445643e980c61ee41dd83e9111f1efc38d43cd80c61ecc15482a1079a17a61c6838917aa04742f448359326342a3fdc0b50a7e3c9c353865b00c6526c49d8992879b33c45898cc3193a0e5c1e643e98f6602e407a888f07d24c8442e83888d4f14fc05a8b251b2a018c68887db1e4e09d45e9453f816a01fc07694bb0ce60ae43d987fb0d4e20d429f88ff291a530a47fc7d1057203040768673016a01fc03186910f72080ca03941f0f7e1c6c527453f818201fc0318bd31806301c3eb84a70a7e3b3c1df81250262072c2c58c1c8d4f03b433980b500fe037c34886a71b1623fc1ac8f1f178e506c18a48ff816a1a9c526807f00c61ee45618c03100a301c0fc87d7094e16d4467882502ce20060a6871a8ff7098c05a47bf829a37a424d92768a7f1f5c101820b00c64fb425381511d9e16d4092813111ae307443e853f12aa345468192a51afe070c68383911d251a9e07680b500fe018c34887fb0fa219cc3df94c3062a264c57a8631191a04b4353816b105223fa3dfca090f7d1fee5e98c031586201451f47bfa80e34d21e6c14f271d0dde3e087bf02324fca0a4cbd3164a30ac66883cd1af503b63fd8a7f016a1fec07681491e4e082c03d80630f821efc3d583771072178c9528d6f100207d407892309003082c0a68801072222b2400c1eb0f821efc8a881c30b0e4b0a1bbc0b50ff60ae40a48f27041601fc03187c10f7e1ee4400837728ee178c48382630e364a940fa80f111fa24bc8df89031e4a342c6708cf7093a42a2481c65b12062f1c6a194711931240e32d8909120524be3d987ab077e1e5c3c9858b0de124268df892f1212329ca388d9692131274484492f994251c46be4909a66e4c3c6554903862a31e461c849d261d23f66018d112602505c6544801816a1fec15c80ed1e4e) (ReplayFast.packedGroup 6 0x1b34390891110fa4c144e8406b816a10ec15c8343034a037441a835903fe02a434887b901d613244998bf9025a03340638391077632dc0bb940b15720674447815f105e20ac412889d02d601ac0a48da72282100c2418cf6818f0ae405a80b10686069406e8835087602a42648933025a03ac06380e106b20de415682ab03fe02a43d987ab0f2e1e4c2af85850af61b2467d8d0502f24abc41788b10a0a13148ca910689930d643ea8760855b0dac7f240eba73a037615c80b501ba0d0c06380e10876251445684a901521efc26489db12f204b407582ad289903ae15c80b501620d0c0d28379128a031c07080a9115a10ec25487bf0992276c4bc812d130625cc3dc896313a6525c2408fe502be0aac10d80eb28ba1aec5794963915a24a43d987ab0b0a1e5c3ca86c90dc64f144b184810c46369a4c1c0dd05720dac1558fe692eb4f044b0c96119f525ce10081f912f1069605a834312e606921e6c3cd126525ce41a80a908764e744b887c906b21d84678497192120b146164961858a306a078c1f9025a03c2497c92f13a5069605a83430152251418a84a90d9a10ec45687bf0992276c4bc81a503f204b41da8833278a275c24092d315a223fa264c9610991259e851910d224924be4fa82c71341241e32f868691fb1d0c659480597fa2f141cf8be08deb08241d490ec862b0c544ef40eb8f661eac15582a70f2502c60e780b505721ee421d892904061bd4402883506b203ac06180bb100202c44478d2722be008c19b82ef0f82241a413c39f196d1f0616d82c521da0e4c5f440eb86b2080c3e980a90ec224cc3e0812d01d61ecc3d5888f28560aac15394a6900b1bd405a89290876073c15c87b30f72201406180bb0952251441388fd1a7e457c19c823912c6086c49749638cbe24ee34285ea91fb0ae43d980b5039e03742548827077e080c3e987ab11fe1bf40a780b10556086ca2490b70f2624bc37189f4900b02d421d8203039e1f4c05484a9128a201237ac2b90dea02d421d82031206200441a88fd120f4e4c67848fd867a1ecc16d82c521da0e441c988fd17d1240e05a939491fb0a7c6bc4827904e2742423c8e10ed9209e3e983150d9a2d2ca1992810df627a42408d7f13cd1bd619e81cf016a10ec3e980a90dea209c1b588350ec224cc075c903025a03ac0a482030fa6480c42391810722157c0a891ff27f617a23b0c2db058a1d84560488f91fa0b6c4474827816a02a40e7833d0876080c3e984a9100b1efc4e884c9858e121c4bf887b025a13241d3883122b91bd619e843b04061f4c37a88350f820b6c1628ac128c630b23e0c7d31266518c48446f5867a10ec10187d309521efc402897928c6277a358c1310daa14120e7c0b50685037605a8343039e20d406e86a786b210ea26bc7d30d61037615c82ab01b90dde16d82c515820e9c0968fe081bb0ae405a826519fa0d0c0e786a71252191c3dc84d71a4e1bd406180bb041a34fc8af80230d5e0cdc06e83768deb10ec0ff8835068618bc15c823d0dea24cc09688270bd2369c223844312751bd616d82c515820e9c09682a71fc1135e21d81ff106a0d0c15c87ab09ae1bd431d871d12121f249c987c11925135e21d8835068602a43d984d7126604b411e8fe4904f1ecc3d586fb02a205a4413890f0e461c843e886c90da23c943c8858519f5135e0ff82db058a1f545ef8ac10dfa053ca3f812d1cfa512443c817102f2306c45b8c230af2135c2ac47c18dfa053ca248cfa8d4f18bc21d83790d4e17a441a87b90f821c7448192d911f91c7616d82c51825073e05a8945039d178ea3f83e9858e25d20e7c0b519fa0d0c323861b0c5e10ec38e81cf07d2197c34e84b10d0e17042f18861881a369a1f4c1cf0e3a02d467e843b0c8e099431787b910c20d0c45684a913a21bec15c820118ca2d2c1f4949707220c5437a8af328de25f20e7c0b505720de415580b508760d0c38e84a904ca258c456862f0f72073c37d886189021f0612e8994839f080c3d987ab0e4631945a5890f07220c5439f81ce8e3b0ae415580b50876274405a82b9068612a448383790c5e21840a786fd115a12a45a583150dea1c743e04907915a18bc4b182ab120d258e29f89da920f080c3d987ab10c21bf448390f516960e444678315039f073c912495f824213aa4aacf610856424a4a4c393139125164a2894913ba0d644b6494986a60d544b9494597a626bc1af8968928333b42638cea91fb23f4649493b9fc603a479e493395ee24c61648ab69213344c1648bfc920f1bf41a483e4920712b467848ff937e218643089c291fb0b245ec48f791ee0ea41d7897691ef260c1d389bc8a7f14fc4cf48f593de467a38ec79b0e3922b63ea87d113b5223e1628bde90c30b1c4cc44a98952265a41cc41700c120d69b982db05922f1238ec97f07d2276a254c9bb058e26ba0d2c2c712f226bc4e9894713be07e42b983b50e3a0692075c7d300d612a473881d301d5201618a82c7282625fa400c4ad18261fee1628cf0862b26ac1638a0082930c540a443e983f60fa23e0c99b12ea26644cb81fb0dfa0fa23dfc99b134e25d44cb87d90ec304b426481d11cf9178e3b085e30df605443cd89db12fe26ec3ea84c88f370b1c3e88979135e4f0c39147619336269c4ba899713461f64a66449f939e127c4f14747934e)) (q (ReplayFast.packedGroup 6 0x18ac16946c382b21b0a1dec3bd25fd023e2fa808e815b0f7c056490380623a0a1b0c2d7058e2cea1aec90306b70d741ad8cf286bb0d741b08a5c933347141f74997840651421adc35b1501264e2a8819093232ea45d784a1176126065508b96893b26048a3849d1a95186e30d869c930717ec345485f90be260c60282bf19c1260e16182d717d926068a38d6892ff0afc60940378c0a00da4b8cbe317e20e5c55e4963a26213e48144961857e0b5c60d495f841e12d47d9486590ca0afc16b8c2692af19a4157486390c62d5a499ca1f14320b1c50946258c4a1a72494c6010c9d24860979464923b188c8f1457b8af63482488d2111e15230615888c092132cf45aa82c716c9240e50e8b6306be2d4a47fc10b09f213a2460c24f118123d647a8f411e8e13dc7a648f591ea140c27c8f8e91eb3dec27d8f74912b22546ea48ad803237e2447c6ab0db921d630d85fb0c9d21be1618a3090cb342c1618bf690c72d9c1638b3e90bf2ce45a882c716bd20ce68c8d1d1a462bf45d08cd714da1f54a4c47c1a11a3d6c21b90a48bc7106c69b85e30f8215446994827a00610d47a5482390463dac7b184331ec9208e4118439086e42e2411d0bf086a43423e0cd370bc6007427547bf8062140c8b8479b8d8a257a38ec71d15da2e541d08cac8ca72834329476d99e233bc2538cd68ec34ba494a47478aca354238ec71d07560e5c5c5471d954a0e54570442da12a10cc216908a8d230d3ca1546539412318a2f4c11f09cd178e3dc8623288e53722d8d01709ee400223fc1790aca11fa2bdc4a11a2d14fe09789568a0b437c38b90da89bb048429044c9893648c2249d2f70b250b860c482e08917122c1cc83af15d1122e594839719a9121e2c985248903180c5de43e9873a1cec437865287cb1f4c58c43cd8fa62cc423e432386362b141da8932863725c416d8908863315fc3c841a5834a25fa18ac57d24590ab6366930518621c8211acc31253d067e7d480e31eb5031e4ef83b5135d02d6026823480d701ac05a82b9033e0d0c21d8903018e0ab40ff8801106a0d6418a87c119e20d640ff88010f824e4a18ac3bf0fa607fc4009429119e242c1ac831510be1ecc0c1838b05c60c6c4b0835906310c6e1ac81ff2852233c42f831927810c563d987ab0f72162c3ca81cb22a21b2428893110a7617a2063c903016a067c21d834300d6031c41a8315273a1eac916897106ee1b343e483590abe161c2be8ccb0e3a1dc467d891d0262217c18d4315841a0ae43d98183077247ac1c581c30b0e045410240c7816a067c21d890303fe0d0c1bc831512e220d4793832306ee16c4a1e856312c225c43d98cf1058a031c6118d7f0bd10dde1d48826864702d415c819f0876240c41a837906860c544b88f27230e06743d983b903060e2c17886cd1252086c8df86af100212fc89243158fa607fc3d982db059212b44849429119e233448588e1106a0d64366929f28be4c4439087a1278217a4350876d1afe2fd2156d24306f1081610c8146833f067c1028cf0833f081405a843b0686067c41a83590faa0b14560827501c61322102d39d033f02d421d8343033e22b44b98205128a12a4191848713b625fc43c83a710be0ab495689f4855b02d41a1843b115a251425489db299a120415c8315025a276c49483bb055a258c4fc83790aca51ea191c0b50a7d0c560af87b9232a3cbca2e91aa855b1ecca62857f2432063c342892109ba1abc3404205816a10ec4b98343115a067c18a894509521b3429f89db12fe124ca4f812d13ea20cc9e289f925a612020d2c3e912f1067e0cf8391016a0ae41a1843b033a081441a82ad077607fc0a7834f034a24cc09681691042218ca0682e51c5d0ab61028835016a10ec1a1819d033e0e440ff82ad034a2422102c0b5087606741a1819f07220ae42548205077625cc0a7834f034a25e419189c6840b067445684a9062a1bf41a78b4b15a225e20cfc0b5033e0d0c21d819d06d608149ce83e5106a10ec1a7848b028a0ddc1e6448b8f661eac2c287950d9233c40ff834f06ee1f54a4343e5833e02d41a1843b033a0dac1028835273a25c4156c7c90dfa0d3c5a58ad11265081605a819d029e0d0c1a783cf0f6612a44568973040a121c4ed897f134e21e443a83a710ca472473d940d139a0ad43fb82e302e20e2a102c0b5068606742548973069e1bf40a788ad28921ecc3d590f510f2178c4bc89d3025a2b44a1583150d92073e2c28794834b1bf41a783e50c5e053c1a7938f2392018ca49419f949a02d41bc80b50876073c0cf80b5033a20d440092d8833f02d41bc80b5135a067c3e9843b1412067425487470dfa053c96c90f510f2121c352879a833f02d45e9848b13fe27f44e289810fae23d20cec88f11fd03b61ce839f15f503ae3ea80ec81bb0ed441940cd825a5302058d49119e901ae035849b016202d43d580cd24a20de2066c0b501620d0c03583790876069406e883501521eac9ce835901d207fc24d84c9126604b40b58823103616ec2af857b033e05e468240c78d9a1f241028355267e30c4988406b816202d40358379248602d43d5806b0876031c0588379019a20d41a1871d0c761bbc67d922d037a4b8a066d39d018f01ac05a80b106f210ec4a289ed0f560ae41a1831509521b3406386a10c761bbc155913a818f) (q (ReplayFast.packedGroup 6 0x214c59f8b3705b926a61c88de303be079c70581c3060e2ad24c7c0730533091c1248db705133094768422980e60f5414482bf04523242144c3d327423b141378ed30506378c129865707c209a4143828905920b140718db7053a3a7c1748e5f053223c440882ff0cf6382a17fc02d032a02ca14cc26f1da60a0c6f18269050e0f4c9d08ec50cae0a7474f82e91cbe077c0f391a926ee19f476b8ed10eba0bfc13381c313510a261e993a11d8a09bc76982831bc6195c1348287053a3a7c1748e5f05322eec1448eb91dae204c47991a885d30f4c1ea937b2722383c7648ed7103a382a14cc29904d20a7474f83d327423b141378ed30cae0f8414382e90cf70bfc76b83090d5a023a17fc26f1da6488c61282631da239fc35083d706023162174ce9f07a64e84762826f1da60a0c6f182530cae0f84134828700e6084c0ef81e707aa382c0e1802d0212065475c880910261f94479822b0cf60b1c56c429984de3b4c2fa85ef1dae3b449c88e5f184a0a261e993a11d8a09bc76982831bc6094c1f08269050e01cc1098db71776011c75c880922f21f94538810f021215047648e2d1c150a0e14f826984de3b4c1348299051a372c6f14269851209a473f828307aa288c5b5428984d239fc14183d5058e2e1c1a38a2a850701cc1e983d516de2e14598831f04fe09f472f85e51b5509a635b8b3b04d20b1c1e9828904fe17941ea827d003e0bfc72f826f1da64d6c6f1829905063b141f0865500e6084c768861326ee17bc5c38b9105d223aa134cb3b04de3b4c144935b1bc60a6403981f103be0f545c2822916562d3c350898f1da209a407d4b4f84de3b4c144935b1bc60a645cd4b3b84de3b4c144935b1bc60a645b8428984de3b4c1e983d51c862cc41468b6d16d60a245b492e505ca397a144c2891d3e0f545b583d316da382c59d8e5f05ca2da259dc7b707a61ebc1ea937b27223b2476b83c3078213ec3c8858b16e50a261e98b6d16de1edc3d7839107320dcc5bb8e5f27221e4a137c3d3167609bc9438e4316620a245b78b6d07262da2137cb3b0722077c0f382a10556390c5988de304de397c9c88e0f1dae382c0e18313156b0654558426f9bc60e4403983d303be079c1ea837304de2f5c424831f108239fc59f83691c16070c0ca8ab4967f01cc13182651b6e3b0c7684b3b9d3e0aa474f83d303be079c9a683c307824dbc4fe4a23868e288a59cc31f1cfd2cde1eb8e7e966301cc1588e429253187c223826712512ca68bd8033028d2c9e34b927c964b196433f4b23961635642b88d5294eb010c53a4b19842a022c3f24b038682067240cc139103201c257fc0e313892bce96888c291ab1f3c1aa88d510f2508c43b4ae98f9a492a570c00d216642ac27b84fb211e489c7f24add8c0a4de256ad16504e522fe0c2820d0afa071a29cc7050a7122d645f88b495a351e40b44ac38262080c0b446e98dd21b842f54abf841603040e44a9b8c3e106a0c6c18d15352af62f286f28b7b083c2de4ab986b22b420c7c18f0eb20e2a066c35301992ace3829140953b23ac7714a9b8312008a012c01700492a5e94183da952b4aac1ed4a198fbe28623aac18f24c91d463a887550bd5238e4718d6e9527035c24b40a3814611ca548c0d723c91c2630e87090bd52a3e3f085ba951b19843318554950f177c3454a858fc2284a540c50b240129d630683fc84df0a541b982b104dd29c632b84648477184c02388810476458c9794a6f808645a2534d24114c7175c92d487f841221fa52fc6df0dca1aba52bc3d50e0e1f1252ac0a51dc918ae02f862b083d293e386853c94831afc17c4a3f9a621b2c63086cd1a5d1b2e36594348d7b1b0435e87c4947b356463486cd1aad28ee309939a946f18141fe4a33853a1ade132814a87d30b941f446b58d6e1ad43e24a2f8c161bca3f7c74f071d19be3f787570cde0e322d6c7cd0ada1b543a292170b59287e2d385a50b5231d463b84c718e514be7488e8d03e901b6036852e943b1c0c38085ea92771a0c49d4a198b0a16ea509c7050e69283675c918d08c5190e31e864294131d343a487b10ba61b9c372941108261ffa500c6e70ba516d63eb85b48c87190c3ff49ff8fba1e422dac207095a16d24fec78f038927ee36f85d293ef1c1429e427586a609d24c2c5df0bca26124c6c5d70bb6511ca08898589d6007420f4975930a2d044c682c516b124be4ba892e9313189c3e249559b32192a24fd33b13ed05260a4849e906b255484d44a9906a12a24c2c98905b60b1c4c24989966e0b244c449f98fc216fa4fbcce5072632f21cdc39b13ee2dfc1c98b8e93ef0e941ca8c4487372e641cd8c5092c7258c88549e793ce2df45ca83a9174d279e4f38c4d075a319a4f3c3a50766339202cc42100b212521fdc04307f5278e02083fa93bf162c3cc49dd8f4e1ec439a49d9800e3c522e1c7e10b8527366408c5105b626d24e4c5fb0bbe19848cd864c938b012435085ef04aa18442188da293872a5c54e82c7153526f67558f070b2d26ae302868693532a6c5ae83a3169d0bce53a82f2934b1f5c3e68d1290cb36446cb856b1645218e4328862885b42542169091084e426240ec02d10391896334862481d71f4c075497383fe25ca4d1c70928d9196e3e8865a9343181c742499f8d2e499a4cec7e124652656388899485a7) (ReplayFast.packedGroup 6 0x2b405483d303be079c75781c304a5050e05680a9000a3c5c7398e4d00e60f4c0ef81e7269a383c7578e6d06e60ac45e18be106122b9c1d48f1b03921e245f540ad800a3c5c9b78dec809717ec343400587a60f540028f1b00964dc4736404b800a3c6c03981ed03e2077c0f3804b1c9a02b40a188491082182c01d93f71d5e05ec18082230a5e09941318f131b820ac4761417ba7ee30f47574143815a012c72680051e36182c56c865900e60a441b98270815b37b4017804b1c9a001478d85f70ce6050c0c980ad1d5e06549f18e16815b0a4c03983d3078a1d7459280ad11d5050e149807326d62024056d17500a30ac46e9404b800a3c6c2fb807303da0f4c0f881df03ce0f543de93a11dda195c0258eaf028601440c98e551bda070c14d808d01662024409922322f2222c23283f70a8202b4716852f0a763c0c18f8301098e30da0a1c02f1caa37b2028c04b1d5e001478d85f700e607b40f881df03ce014472a8ded244602b4297831f06022b1a056c24500e6098c1328dc11e26011c071808f886e2562028c04b1d5e0f4c9d08eed1c2e04241838e550cae37b414d808d032a02cc404880f102645e48c788f308ca04ec72c8eb50a8213bc3ae85951e1d012e1e993a11dda001478d85f707ba01cc10983d51bce37b4017808d0096385c0848051011e1e34787819709fe2aec56d8e63045648ea028c0051e360f4c9d08eed00e6084c6f3804b1c2e195c2fb805114563c0c35c81df03ce0714284878d145d01461e993a10096385c0848de71bda001478d80730c323b74028878d011e064c0a18231045e02b20a1c3d327423bb4046802f0cae17dc1ee80730426004c3f2888b113620241fb89e507e6119423180b309de3c0c212854108ee0a1c4c2827e815b0f545ee408f87a60f12028ce171bda01cc0ef81e707aa07147878197157608b456d404b9dda001478d87b703ce376c2ad8f0f1c5a3c0c2a184f11129001600284f71e06140c70b811709fa3c3c277804b228637b2025c0050a06385c27e8f0f09ee3c0c08b84ef02863abc3b3937d1cda17dc14d804b1dda4e8c7268b2522ce395a025c0050a06385c27e8f0f09ee3c0c08b84ef02863abc14d867326fa39b402586ad07ba195c047404b86122cc2002c5f707ba0f4c1ea80051c9a4e8477686571caa37b40178e35011a2204445888722f2207c46f846508c611dc0258e1700a20c2c1898e6d1d5e0be414e85e506f90146453865700e6084c6ce83c900a239b49be8f030d56042c269888f0a8e02b446c86db02721bec99787630c2a4e62028c10504261ab408488d90fca08c4152404b80e6084c6ce83c9007e383c73686ad11b2186430986170c2a3b747898f7d1b82011c009810f02f6012c36d86dd0f921d7c3b2927f0f49012e30081ed03e2077c0f38305044609942974005809600141f78f02809719642fb8d9d00e60f2470b80511c6a012c55a8e6c80a3385c32c85f707da367403983c90db239b48cc804b86160424356803107ba084c440888b110e041446c881f0096237c15282ed0c2a054c09c86db0dba05dc1ba81f9230900169be8e6d0d5a19642fb83dd00e6084c1e980511bda2cac7898613010a1754440885b07ee001475782a726e9014608b937d1cda01448d98f0f06e6142c598c1431d5d2cae30085f700e62cac47588f122ea2224158917307ed0fbe55a8e6d0d5a17dc03984c5021e0fbc59883f71c6a37b4158917322ea23ac5954b318cb217dc1ee807304262204442917511b22cb45958ded0116374c117802f0fc92cae32c828d23522b668e58eae956b19642fb83ed07ba01cc1098e0f26fa1b6470b8f03005e022c71a810b0d5622043f2917511b208bc6e943ef9e061aac27b81ed0f7a14ec2eb83ef0c023c4a1f7c5f707ba01cc3098085110237c41f78dc1084a10a49bf8edc85cb0b948334a718b4e4a5a51ec5db0d0d06260c484df0aad28ae1ee89e50d664822511c20b038d26a62f984370441028613e809d0141263e383873c8a9f153c27246cb947a1b2c6b9497f8f36387a4a8c951004524a652e8c910682313a33dc2c719390fae31f86450bd50d861b08b5317de0b0c678436186c225fc5b0436987d614ec0fa8117264d0ba62fb85f30bf244fa16ed08f215613e47f242998bbe176432642898bbe1764325428387aa055c9f9826f8e0e0cda134d2a3038508ce725823284a70c1c0ca8ac8845301cc1e983d504d208a47218b3104a6378c36c8e5f04de0a0c6db8247054e3a7c1b98bd7166a0c7c1328e7e84df094c36c8e5f04522cc41378ed307a60f5476886a117d22f7c1728bd085070a0c12986d91cbe378c1148b311c8609a41e982a704ce3a7c1b98b34850701cc124828884a701cc14c82291c8609bc7698b311ba621244208073235a3b041148e4304de3b4c5988dd322ea23ac1348659050e4ddc76889290452390c1378ed31662374c426881104a602a413482871b6e2eec07180ae845309a4143826f1da60f4c9d08ec507c2195c1418de304520b740718db7053a3a7c1748e5f0cf626a216ec26905ba0a7474f42dd931e08a41418de304de3b4c03983d505d2397c4d482dd16660da459c42dd84d20a0c114826f07223b4c6f182e91cbe26a41e993a11d8a094c32b83e1050e0b74057867b17750b76134898f04520a1c404880b22c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24f45044a1d927a28725bfc93d24d5297e49e8a5e96fb24f49534b77927a2f5211bc93d046d1abe49e86ae96eb24f46dd4b6f927a4c9a5b6c93d24c12dae49e91a6923324f448c41cd927a07323ffc93d0ffd2da649e915e8d1f24f43474023927a008a2f5c93d0bd52cee8bf83c486e7079c1b941fd83fa2cea213c5f7084d08ee125823a86331d3418c4b618faa2d822a7c6c10a9d29a612d8a6893f71c044fd49a58fb626922a4c59d0a9120ce9ed88328bc7188c2f1476b83fa1daa5b3c56b286d2d961ac941c96c707f495e472586b21c925b0c35f2999033610080cc96971f3c5a54b5f86a651d25aec3b528d520fe0fc883e881710c420548e58e162392076c39301d9055606d815496b30d6496c4b578b062afa5aac393067e0b9247cc02f26d51fbe3f783c0916b22d447c485d841e38da16ec4ef001a100416e425f927a035c1ea815f0e22097c58a885d012e04025a9c20d0b0e07125a7c70706cd2d26202889d1166120c3d19176908b10ac2fc802b063e02d4422888907e52cfe49e86e70f62190c2e94b3d87160e1c336878a963f510458f932e89770a3425d4b218a26484a4c5c7030c5904de018810b026e0fd24bac3a318b90b06160897492c315742ab874d0b2d1fee3fd83a9074e2c823fdcc83075e2b3a3d2c7fb0f4a25844c54b2f8bf20fd237fc6ff165d2cee2b791ae967319241354b378f661e5259ac70706712cce3e6922495a316740978ad096631ec43ca49218faa0d7c4904b2f898e509223fc12d08fd2cae1019180960717cc01e861124112bfe0a88b0c8d2f1a5ca40484786be2cba359c84711990bb635982ec90b3035c24c4679880a267a231c17925dd0dce0f487c485db043c1b982ed10b24732213c42708f219e48da8462953b17e42fa9102879f215c8ba8a9c86c70f3c1e58362941b20248bc8dc693fb28344fe4aeb81c602342fb8af295bf14843c6851c918717dc4614adb8bf2088205ac61901692b667e79105204613e48964ac78f621e4a55ec1bf0a4120de0a783cf106e4bba55ac203287929460f181db038d28ae89390ff09ee44d2507c6c109c928361d7819a93fb066c575936c93eb1e0c3bd87c48927124c2cb447788ee2832275c6bd09d5276e1dc921a8d33062c34c49bb83fa15943b545c3841e170a4d3c65f0cc21f124ccc14f069e4c4a45cc5d711710b66209871125910b5616c82d4930f180c4c2c6b90de50b5662c82d513750b664c289af05b22d124c2c2d705b6261a4b0c2d713a5250e58e8a0f0266292a479c7770ef61492476c77f0f06149244dc70726552256383885b8fba1cf2429c5d9276d0b161628ac090230a6c09091948dbb1b74408834706823162426c4db1093056416f48418d7213aa372c6df0dca17aa351c6a30d4a409a351d0f30d464422408ca4b067e299a16ac2d516911fee4fa8b6505aa33ea3d2c2d905b62d523b4c3b519751d8e8a489428ebf136c29046dd987229441a98c92859b0a7416646d98c4e1c142114273851a09ca33cc02f07e509ce15886591a12002c139461784c64d1230acc130ff627b203fc07f06c11756581843a8a9b266433e454792c22fc41618cfa8a83153429044e3a616165a170c2e10b250b0647684e305820afc4ed44e3934e0b545fc448980620fca232c0d701a611c21f3c3e70826056429d84e30bd50fe614f878a85ff0a5417f43ef805e022c0578809102645d444582730b8e0fca1e4c78927750df63f087050e790dd63ee87930f62174a16fc7050a750a963f0940485371c44a134291881a12cc54942718eae0e3a129c84910a60b7a118c02715fd08be242862a813f027c244846e845b0ac459e41ed8bc2176c32541998a2a278a0cbc2b1046505ee224922a8287176455e4005800a08a40a18eaf1bae37b40cb8f1714de0a7472680730562374c8ba88eb109a204414381ed02f64dac9bb80271e2630946e0419782863abc0028229055229ba0bdc1431d5e0f4c0c983c102f60aa478b417b8f6e05ec1e981431d5e064c1e287af0ce61e4478780050452375c6f681971c2e14640a2417b82863abc1e9819307820a1c1e2875d00e61e3c3c68f171e3617d40bd8ded033207b433c88eb22ea0a740288e4c83db0f4c32c86571c9a4e84776419983260f4c0a18eaf078a1e3c78b81990d463be20ccc19302f60f4c0a18eaf078a001411481431d5e1e3c78b81f103be1a8478985ff089a112407d83f90b0a130a0bdc3d302863abc15383c08287001411481df03ce0e440a18e1702f608ac0f68195033237b48a28f0e8457071c8a281c283db07b41e98ab115960b1c2f341ed82f6050c70b8307272239b20cdd35d15d603b456f417b8286385c78d83130722001411480730f6e1ebc0ef81e714de05ec3c98e73055639346f682b1032a070c558417b8286385c189807302f64dbc72a8f171be639320bdc1431c2e0e441e981df03ce4d7c6f64143800a08a4306922707a60f549728e6d02863c6c18483910f6e1ebc0ef81e71e1e1e543b48c4b18ba0dcc1cb8e4d15ae39540e44143800a226411440ad811a066c05940058286385c05680a9000a3c5c1f681df03ce07b475781c302f60654736939126fa3c6c2908fcf06262b3a0bdc0051e2e02b4054814303da3abc7398e4d06e605ea0f6c3d303be079c15483c113fa0f0a0bdc1431c2e) (ReplayFast.packedGroup 6 0x3ac470c8217020e024478888ab010214ac74483e3021e30943008beb269a286c6d891cb053a3a647148ddd1c7a011c013808b24c60142180c01525bd08fe5068e9c820f07845058c2503e61bfc18088db01f6041c70c81ef067a1eec19b8a53141630941818b091b5a038c0b1896b067e25b2083ca53141618043e187b50f5a041c5c8825d047d041e52986bb03c2282c61281f30dfe0c0446d80fb03de0cf430085a30f7616a419c915705f600641118649020e256c77d48db94a6282c300833d0f6a07bc0f487bb00764fdc9ea829f044638241c6825d06060ce49b88e5c86031bfc5298a0b0c02309419e87b503de07a43dd8391061a0c041eb8e030d76236c01d93d5053e088c1c6825d2795236e6d281e1067a07cc6e880fb01c605844b646ff83c20cf45298a0b184a024478887b503e607bc2d381e90f76169401f92990a2e231419c92b507162ed418083d71b5a236c07d8dd901c6274c4df89c713ae1bfc4ea48db81223c4428b85a30b4a236a5dac03f253202447888517256a0cf43dd81ef0672231461285a30b4a38ac72e831f11b607840f980fb03392ebe6e68ed908563ba2529c1ef067a1eec529822706721eb439c915694a7282c0488f11175e0c44182830f14a6286c7138e2b022a06fc8ec4a538c02294c6fe4baf9416180471c8a5384ba188411fc223002a08fa505cf15010203f4188830d175e276471989f31b0a3afc50582a7055237ec794823114d23732505c1ef0f7629bc76c8429007a222c4038a0b23fa1c6c14b4a0b867a282c5298dcc975f0cf43dd81ef044e0ce43d6873d22ad2d4614988c8961339749fb8dd894f70c2c7e64a5384ae00a40388a53175d282e74e8a0b1c49286e300825d2321282e0b18dcc93d327a4018802b1b4927a670680291b71240e2d385a906ad225e0f787bb24464a64324927486af187c2114351912e0d5c1a88a5a912f286c1a98b5082c307cc0f781e103d205822b1cdc308563b32295ca0d0101139e2d385a91535133e6da842b1d4913063508ed4827700c409d91b707e10f3e2d385a51cea4d84784428d9dea396c350828d05620f3a1e5ced91e52240c77a41618a5e370c0b18e18820f168c2d48649098103962d385a5020e042c2738f0c812316945f880911416024444b83cb0abe07a455f843a81231ed41e587ad0abe158c3cb81e103d202440b0936f039102462af8bf10796158c3da87ad0f2a1b243cb85a50b524c542d181e103d2133c4f4852b038e2c240488bdf17b60f3407249e98b4e16942d48d5b1a8e31ac6b184a117c5158e1e58bf1112e157c0f081e90b4a16a45878d5f17762afc0e3812514f6080c0a8856302d2209443c88cf175a4c149428d4f094627c21e5cbf1112e07cc0f085a50b520e445fe83bf175a357c10487db0796351c5da83db10f61cfc53d815124da452ca3e8063093627a25dac89717fa0efc2b1cbbb0b4a2fc45d6835314f50f2e44b8bfd077e16942d191d5112e2ff41dc83bf17e2158c663817d0b52353c2d28bad1abe2ed425087db079603447638a7a97fb2fc42d280bf17ee15945fccb13058e2aea5fbcd63058e303a5fad3151d4d2fc62d18bf119dd2fce1008a7c97e3168c5f6cd69058e30425f5d2910c0202025f1c6c90dce0f346b249e9820627a205fc0bf15dd282e9e88a0a8a87362c6798bff14b914ae2958eef0a863c125dfc1f303de07840f4852e976b305c2b18c0e975f011c6c24bad99da158c67a4897975a04942d185a517c647545d78bb5134a29ec5dd8d5f02a216942d488971a9e33d4250942e912f080c2b183b3112e33b25d7c5a3177e2eba5f1cbad2792157c5d687b50f5a1e449a6879497c305445954bad8abe07840f48bad038a2f84168caa716260b4457743cd84060d641e64be18abe07a40f08bad038a16945f185651c322f845ef4be39c32157c0f481e1175a07142d18b1117be04b453e4b0f97d22c5c2b18b0e975b38642af936f175a2f8c5dd93d50b4616948ea93d32372180478a86a1150739d41858f2894f72a0c2b18a7a97d315942b88d669777168c2d28bbb18e12f8e3da87ad0f224fdc3cb4bbf85a233ba5d6cbad0b4a16a45df4bad9e0a16942a18d63175a0b446764be1825a29ea5efc5a30b4a4fc25dacbad0ac62ed25edc4a1162615946b141618b4a05843a3cbdb0ade1d1a5edcb0f0ac22c2a5ecc5e50bb61a2a584c5a30b4a16a46a38d490aca2c22573c2c715cd2f5e02380491b09281e00a8ea28ee33b2c9e98e6082c3168c58885a3272e354a048c161012115ce36a85730ee10ab61ac82ac940b48545028399140d2e1e101812d0ae24bc49774a0d8c022e1a056c65d141a02b25eac60d2521143e2878ee0977b17f43988bbc9783123c3aa4bbba93a31b25d8c7050e712ea62fe86f2973701746944b99a70a11cc33587969723089c314862113b12e3e06d80229717030c05d868e970f09948c84a438a224d92129c28b04a6374a26ac10b09a90186310861f00c2008a482c14f165524063a68792812f025c52146db8bf21b6c480890484830964120822293130efc0e5493d8082045c2878146916b188c4c446ff916a1bfa11ac355046a4cfa372c93d0dc924ee49e893a87d724f41f546e9927a1ba23a8c93d0ea11c2649e8708831b24f40c64269927a09a25c2c93d2545190e49e86429413)) (q (ReplayFast.packedGroup 6 0x87c541428d81223c442d185a50b1a0efc5b94253821e14ac03480510b4e16941298e7726c22e72129c10f0a56386402884fb0a061dc2120c24904a504de2d385a51b5a4d846df4081821e14ac70c806900a236b454182311bb101a6087801301223c443c68241177a3c5440689d90d761adc09b8081118a0dc430b94ad145e27a438984ef04da36e42f9824900d109b678a824f0dfd09060288e6e826f02447888425026e085628983fa826f004c0488f110f1a043c0288e6f1d9a2ef430b8f15020f10dc6e140818026024478888c51c3101a696683f4806b024478885131d99004e02880911e22004c01a837127a639da01ac013021e01440488f11006a39dc7358e5d0c2e182c6d680691e2a276404086771cc10206127880d021e14ac0288e03005209b2034c10f0a560144701802902160f8c13291c30296088c7308287002a00ec4818dd91cca0654215804900d238ec9ef82a11cce2bac73a40358026043c29587b503d23ac4040838d006a309413286012386052c11189e9050e005400c803b12064f647748e251e1a37ec72d8dcd1db20f7c024810b032a01a658c880911f100d63da81e901020e347588013021e14ac0488f1103c216942d48f1501fa00d4054802d032a070c09b8107008629bc157931516423bd40348dcc820f03f40168195026e3c54087852b020e3c3472d8dcd1db22e741f1810b042a022c5eb923b069904de087852b04c6185c8e1829726a2396c76c8b9d050e232479440359e2a1ed40f48081071a004c08785a9026e098c30b803524824d446fd82410bda17647948e330ff20a3209bc7b503d202041c68eb1002602447888137008629bc78e914516420aba09bcf15101a043c29581071e1a37ec72d8dcd1db22e741f1803b26de0d341208f29110238e48b18085049e4bcc354831d05f1041e78a810f01223c4435d860b27b20be400c822306ca4bec8df858b0f12179c055c6a11e3102067588013021e14ac0f081e9047e070c0408f1501fa2034055861713b2041c12281371b4237ac01486b71bca09b62f984f904a710dc6e4834c826f07cc08781e10c2e08fc07d80fd1e2a4f7c0488f11026e36fc6de808d05fe204c44582170be6279210bc6771b7104de07e819501c60692083c1f303c203ec16040ab847e4f7c136810f0a56101c6fd80691b9a098c8e1829726a22e741438f290d420f2a034c195005a0234786810b07c6043c2958bd700d2096471c8213052a02aa034cbd7005a0234786810b07c6470c76c8b9d0be60d3421b8881111604dc3f2881300d224da040c23f04da004c087852b184a099430091c30296088c4f48287054200544818081080e37ec6e68ed91e522ebc5754081821e1cc41b74013821e14ac2d385a5020e4d8404080fd0626085c6f0823f1c820854009423f80760a7c11285d907f1004e2d285a7021e14ac0839361010203f418982171bc23ab408586ab07c63c542f8880d047e20f41298db500522f5c009809310e23a9a129c5a50b4e043c295810726c2020407e83131d5a13ec35583e31e2a098c8e192411d42175c58193f51d49085e2d285a7021e14ac0839361010203f41898ead09f6042c35583e31e2a17c4406802d042e390410a808b047e236441d88810fe62f5c6da826323864d447508e351d7508fe2d285a90cb219745fa8eba842f16942d3810f0a56041c9b0808101fa00b41898ead02161aac1f18f150be220349ef8ea7011a085c7508a6f2386257415082631c663aec6da8213008e388a10bc5a50b4e043c295810726c2020407e831327be3a9c046802d1d5a3c542f889e5110a2cb410b8db504c60a5c9a88287234a3aea10bc5a50b4e043c295810726c2020478a843717ae220c8b788810b4a169c087852b020e4d8404080fd06263ab408583e31e2a17c440687e5042638cc193825526b1041e0288e5d0626380a040c601021e09941118015120600ec0a58287184a14ac8e189e901020c4c7568db51d42378475284cf07c6042c27d85f900920fd4440888b10262c6472093df1d7a3a9a040c601021e09941118015120600ec0a58287184a14ac8e189e90b4a16a47048da51c1a37447088e150bf213dc21583f5110a2cb40408e21262a0a847098e0101260cfa040c5f90ece396459282ba80a3041c0f981ef03c207a40288309060e020410b852e8103389411f8080842f03f4398826506dd0146758810703e607bc0f081e900a214ba087c107177d0146028810f1e2a20341858109042e094c1318617059a470c92091bb1cb63b642eb8dfb14d2022c1ee803127ea38e477482b104920134119425380a2043c17181ef0f76094c4ec822706760d9c028812513b2024478883711e2a091435b89e91b861bfe37f85f31d991bfe76686ed901a10dc6e48b0106991ade04886771e2118de21d8131125d094e0878f1506160b8c6e686b7048a096471c8637239637ec071808f1db229bc14e82a91cb62a0c15886a104a5023e07180470be6023a31bc80d0bda181c3068a831db21a8421b863711ce222446146b7821e3c54406830b05c6470c10f8ed9150610dc76d8df0821f0c2c1718c250c02099435b8a332396470c111821f050e0054481810f1bf604944f48a831cb63b646e68baf0bee022c19fc0e315e5043e0488f1103de1eec3c687310dda0db42f0925880a3) (ReplayFast.packedGroup 6 0xd424d808100623c546c08883114a024401e80070d4a09246c28e3308f212bc06f8b4c812302d401e808100620fc48cc84f901223c4478e83711e0902d60038c25110645bc01e803501023c5440685f3188102166128006806b00d401ec08107da16a42d38007084a493476f8451184a3c5201ac081000e004c0f981ef03c207a40428efb088a113c76f8f15101a17cc01a8f0501fa23fc27c803d1102220c8b1916f019e276430b852f049a47841a780b4819f3c74055c08109ee17cc01e888b110e207c46f808e806b02140038efb089e3c542228edf1b360204031801301223c442d185a70b4a13141b888ab27a63c7470c8e6f0062140c01e80350d5a220444588870f7e041440f88df0e2e15247788153261e053c0fc8d8d16f205b2047c0810a0600c409283ed0026024478885a30b4a13148cb888f0a423b9a01ac08101223c441b893d31e3a00d473740858b4616a45f240819d9a023c77d87ad01021eec7668007010a113439a8f150b52169498a93ef1dbe3bbc23c80ab16b6098c35284cd1af502ae7668007010a4fbc76f85a90b4a4c5477784791d9a168c2d48d49011e07cc0f08101111a352a042cecd000e113478a880d011e4fbc04080910b4a16a42308f1d1dbe3c1478c8efb07be1aac34f84751dde4f7c438846d1c9e37bc32a82930109023e00385a30b52112c25c4085810a23ac74b40818d6e3b32038c179137501a6229861f0c9901462ed864c806b17e453d400780a22efc6e18035000e0144034860100e246440b040719b8600d40098251142901a63dd87ad0e723c5407e8257099a058c5104035800e014400981ef0f5a1eec39c8bd3149a133419c825d1e29001e0038051177d001e01a80071e2a182c0488f1106e201440f981e11e0a01c40b0803f112e05141ff81bd01f601a40a440718026169c2d28a451492131c52340359b8601440f981ef03c207a429780911e220dc478280071e2a0244788851300d2145c4f4805109de004c01a8047049638640b0810b103100d602880911e22145c28989e9000e3c54034803509de0f8c00985a50b5238640b08d85021613a402481390b9617242e285f7102e3c648b588a70fca4c5420484d508be3bba003c0510c5e03f4040803500a218bc07e808101223c4400386771d01001e028862f01fa0204067808f01223c441b88007109e3b2a003c007049e18bc07e816317ae00a40388803231e004c0488f110b46169408581350156064c2f785910f123c62067c42507f63b32055c10b07c6058c003824f17ae00a4109880d002602442d180710ffa200c40391630fca463c43588e91ca23b0c067813506c618e4190834902ea1c6448a8a64811f014431780fd0102024410b8f108103001c0488f1106e2370c0f981ef03c207a42978f0504765282028c05104ca096478a80fd1c66203404080310be602ac0488f11011e0dc4028824504ca03f412c8e3301023c542f9803107ba084c40680130b4e16940728dbf09f2287c63e8c7b179a132c1588da927be36f422e920907ed03960488f1106e217cc01886ec811f0144122826501fa096471980811e2a17cc01883ed101a14ac0838dc317ae090428180e5173a023c8fd93a527ca17941fc8ef50126396a083c05104ca03f412c8e3301023c542f98031101a02ae27782411b85020604080ab1c9e07cc00981e114de0a7c07d84a88157370c028826504b238cc0218f15101a03f412280911e2216942d4802917ae02ac98a92130a0e3bbc782810b012502ae028826504b238cc1588f151d86210c425805104ca096471982b103e63c5400985a303c216a45378bcb179e2f4414386a10942215c77f8ef3097e21c407d409387c2084c04981968103014412c82651c663c54009808126de13045e882b1047e3912040cdb903e6004c0f080fb1bca038c4d94051a3863b340288f150be602045ad852b043e470c6f785a90b4a4c544f480fd1d62370c7778437011a0fcc445881305fd02068e18ecd00a23c540838051010202ac78a80911e2207bc3d687bb06e24f4c39a836d0676089c6e18def1e3208c46c240aba386014407e852b0026169c2d480ab13b238cc4f98521241a115463040ab8a56470c4f4805101fa09b46e1408180a21eb43dd803b268646ec39a803b26861ed43d6879301223c442d185a50b1a164c8e1852b01223c442d385a50b1602049b094ad0a4102060c984ef2386014407e8f15002639bc6e18ecd021210dc09d4069884a139c2b18ede80a307840f98601044600ec07d82d50027004c028810f04c64a245318e3280270144087801304ca1804111801524ae38ca009c10f00a201a400987ad0f763c5439a8e331b0a096417591bb06da0c9c0404051821e004c0558047048e014453791c31bae0aa414e82651e2a20346f78f191c9e038c09bc6a1097501461298247021e004c2958e19005201a402885a70b4a3c747378ecd0bf24d8437685211e2a28cc132822d1c9d02ae14582530516004c0878137051a098c61282cd043e3c547278249056202ac5a0428d821e14ac034805101223c442d185a70b4a36b49b08cde85170a2c0874137821e04dc145c60d2512370a09bc01301223c440e08def021e004c09b8e4f059a370a09bc10f002614ac70c802d032601a4028828b05620a3429084c527a61dc409b88c904c6))) (q (q (ReplayFast.packedGroup 6 0x423c84b8fab2162428c213909e818b3ae494d80c4843b00140b0418b803e062c10e480d8fce452c2af849b1bed12ee0238613097520266b58cc510a9200e401880918ae0e7465a4809915e0e9c623480395ea22bc57241fb83f6200a403cd6d162251cc6a948038f9e2a5a042c7d501090bd613c82f507151da64ba8c3e81db03b43b447f98d1e14ea2b6c56d19e91fce1018a5c8a5740ec29590f904a11f962d587e48fe332445f78ceb19ae2c9c67347ef825a10a20f9c10503e51f96591856d0ade2c5a3e2c70510b51b6e36d899489f313e404847bb97061eec5bd478d8f1a513c5cf47c3875223523e0ca1d14010f0e50e86750eee02420c1c1850305041e1e3810707851efe201899e8f770ebc54f47b588064cba31cc7b30f2d060e0f38373030618e23d6cba7075e2a923c6c3a9074e2aba3bac7ef078d03f603980fc8b97087c2e540338392072c0198b848ee3078c0538b68875b0ec456583ad15ad0e861d08aca817b02dc05e875a8ecf0d2c56c4395872a0eac5644761871a061c17283888eb70f545b48023011e047419d4757831a028a3a9cb4f0e691d1e17d8df48e1b1d1c6b08d530ad22c42209c70d08251cde2c98abd0b1918a63148cf48e5b0f4c04747238dca1e4a38cc7c10e3210e421a90908e333d642198f5e8e2f02ac082852086db009c127836c86ff0dfc19d46ffa1823db421b90e68ddb24042cb46db8c56369a1d9ca0514210ec61d283b107662bea361c13d0d7f2dbc77b46bd94ba33cc9978cea8d6f133c19b4325829e219c19243e79b8a0f9c36146b5826a1fc2356c0771915185e62f86171a3d1aae3e8872289d30e3c3a984e88d53234c338468982c2058c29040978072025a33bc7b90f561ce2335c61f149d0e0e3d8866a81430e0c0504675943a1cd2335c671099d19765b4836a8c7307d43ad45a3800a168a04ac0950195037609680dc8c6b483c121463382c647ca314cc4f14ba2ad46794617992e29b45ac8d2286630cc4172460b83be07c407d427f84fa09fc00b85d9044917b658e8943151517a658788648b97001c21041918b5202540c841b7802a006c0db82248b93082c0e2433186620cac13545c58f620e0419d45b1807e52da215c77d085516a607b80ef011d169e14d931f2885169604389b88b47133c0484563800e10722a4c2e1004504ee3ee813a8a6f22b4070452f89fe0942295c2510a0640ea282c123004513ee33087530bd513e6538870d0bd5104e209862c89d7316c1c784e98eae17aa064c03b0191135608291f288571e1c048441f843e107a214c42920063d2c21590088853135421b84291e85139ea338af089ab3d042188ff8899f1c3c38585ea899b19ac04844cb932e48da260c7290e5e0242257c6650bd5129e098816a88f3224c2924475949632140438c8687070e0c04742bb80ba0aea236cdb31c7e230475b44618d1e34ea22fca1d0e6d11767e294a31f6911462829082889b18b43ff444584c6099422c44099b3e3c1a1ffc3ff1f59101e04c8b3d04f90ffe07380e31ec90fee303868887ef483422a43f592c2163a0a5c25d02950fce3ee879287e34dbc07f43ed8fb603321f1c1e503ba071a1b8c3e306e22bb21f1c3ad07562c1a17ac2f50bd50f8650e80e487bb1dfc0b043cf893212fa1e5d2b70ce90dc61db8ce486db011c3098da286d303f41214363822a008a1a7c6090a1a2612099c34f06c625a4099896486c704bc0988976869f25bc4da812d12f90d268d18b80867f00742764321814e008a17fc7510aa90bae2ef8284807b1ba401e42e5823e0bea16ac7510ab50b4e797924926c10b360c582cb830e008a15dc53725710a5e09c91d2852b1d847234293894e4a12083c20b020d0a361a082e4851704c41a987db074e521202dc7df24e1015e02d8057011d0a0e09086c51c6109b614f93d484af142c9c342558be24582129c2550c263722128c25104a6406c27e8ffc84a713c4279900484a316c4812424d85a64e2c1b291aa848307ec1a98774847f2e841658d20847711c4237866b0ab108c60478b85016908b62888986800f001c5cd421f800e22d210bc007148107d600389a683e7001c27541ef800e27d2050c007014107a6003836883c3001c59441b3800e0a0a0cbc0070bd105d60038be682db001c4aa4095800e02520b1c0070d79058600386b482a7001c4e4413b800e295a09cc007193d04d60038d98823f001c35f410f800e06ca083c00725f90416003811e8203001c94940fd800e18a2072c00716d5033e003872c816b001c8c140ab800e45ea048c0070f89023e00381f4810b07ec1cb8a95240d020600386bd1f7900f650e8738806b001c0d391828027001c5cd841e800f021407e808501220204018803509363c542f98d811116221c442881f11be2cb405a845b27be4c5c438803d049a001c3648503011e004a003c0810be600d400380cf01ca02ac79486171d3103960038ddd0c2e37ea067c007080e185c71e403d816a21c498b845b006a126c04080311e2a36044428b2d0be6276401e8f291bf6101c055c69f233900f678a89f313b2361405a8871262e4f7c01a849b010200c46c08885165a17cc04880ab0027004c3198f191c9e46746f74013816a4c5c01a849b010200c478a8d81110645bc2f9880d007a004c31a86db0d3e1ab41e740b59dde) (ReplayFast.packedGroup 6 0x22108c4cf07aa084447688f313eb01ac0484211842208c622c814884230f5426184bf08aa121424684110ee208c4190821093e7137419d49ed8d061a141ea836f0c46115442f49eb80d6168a4f4c9d708a915ce2b992f493cb0f4c07649b5a2a226d43b4c7a9279d09568b78254833712c41fb40ed8ed2066c4fe80ec8ed327f43b4819a864304fc09e8b850641278606c849893b71d9c19d49d989c60c824ddc9bb0121036606c8b8e93af07d448e8090864f0c9c36349d5989e2bbc1ce8cae895712ac4f08d2093a70bc489749c99372130a488c7ab166d172e3d5862c8aa31ea4598454fa9c212f21ffc91126290aee07e893a832f123415d819715b227240a241978a9e0ffc2e58551032d27260da81ab011d23d647a89631ca232524e1c29b06b646524dfc01726d126ee07e869c932f22e49bc88f686431044246848506411e6e09a91928d83490c26145558d0a1ffc3ca444d8d0a11321c2c08f070a215227ecb69067511363ca87b3089913ce3a6921122fe15545b4818d02aa3c2a278ca2b09e213f427944f189e244122b0cc6b0ac231b21ccc399132e0ea41c98cce87330e6462b4389a4321e6c1c483870d824f9a4dcc45908aa103c25f435b86b61e6a4dac1cb23d65002430c861097d0d6e90c8f2e842f1394a3b862a82a7054c17c9477042d054e1c6876103ca51dc1ad404b82a6012a051c66301451cb639682fa89e713cc87b4993843e17aa1accbc517f60d64518497996862a641cb8b4492c7258c87d901909ee400a245c421090a007424548f78ea215721ffc1e503e2172a182cdb301c6377a181c30306220c147ed43039fee0c0c83a40e98ffe1e4a073c3ff01ce03a479847cd803a10821aaccf306aa313a080c101132502866a280a08f5b46c47d5437186e21eb2359c7cd0d662cca41dc18f0b19036e0ae80da90733cac1588f2c81b7036c41c40c791ee031c4bc476783d61dc2384c30906263f620d3c7b10c59001e09e81a7000e008a375c6e30dd617aa335c0c301762dfa319c66b0bd61c2441d408598d22c2c53c8d5719d232fc09680848c57058c27244d989b2148202cc0591535122e2c7863312c10ece50283b314d60e5c52c43a389160e8a040c76728ee020220dc62b08350d6e1ad82fa833f30ec0cf4627826a17aa1a2c8430689106e4ca841b1a76189c19c4435a1e210d47c884331eed10d621c84352201264e94685ea8037006c00e8993000d269e26783348cdb00ac0188f3c8cd319a433680ce930704741c6485586b60bf21cccc47073232221d1c98319720e8c68a47fb8ff6215462844e794c2251c2734997996a0e7c687449fa676127c6334807900e29f24c7c98f189e2b341d78c708c4724dc31183c283f731446228c8318fe2b3c4fe87450ae207ea46dc68311b5263e5628cf5076a2bba0c1c1830385260e2458af892671dfc3bb85a28763078c1d848198a4a260c290452b85c21472275c18709d514064ee82e087071ee41c142d785fa51dc0ba42bf92660b5c51c82bf14cd0d6e08c881884a314ac128850106b524663bb80fd1231261e3f0898e90df0dbc1b387e10e0e1cd216bc2d710dd26160c285810b911bce0fa86f28e5b047408c872d05f122ae45592469307154427644a5894a11ca4becb1d151519de33b92ea8a83150429246f38dce4eea333c6f3099b51dc0b044a58cce1332238c5d908e1128e25184a492ef138416f488d94fe35a46b88b5d162515ee42993ba894722344f684a31a95127624e857a92eb082c4ed45038a0631a20a1c14327750ede373804e87570edc1d58c5c89bb045426e496f8b16146a4b6c3d50e0e07d2256cc6f136612b463645738e5e15ca22fc68508bd2426484804a92d71f7422f47ad8f5a2e524b2cd2d18020b1c66c495b83ea1a1a4aac7dd0f29250e00f91f2926f27ec49d4549831a156c053854891b71a141e142c391b60b0c16b89c28b07160c0e549098bbe176432745478a8e2422252c9eb1a9212946b4491594aa063c9d048db91b62bda2bdc57b1a3d01462f0805089e313c489643c38fba0f0a481c1df038524066058d55058e33a247fc153130523a6357849691cf1ec43d9862c91b7270c15f8ac091b34b4c67542c393860b0c55b48d5962633c46b494131ae123262eb8a86918b133c5bf478d8bca28f23b3c5250a4215e427646e989de1d9a2b9c72903ea1ba21d8c1db03850a3e1da8572815b0a3c0564395872a2a821d2c3b10f190e561d28394894f0d6425348c38c86282245ac02f16a1032614f80c887f70a841fd4037889600da07ec22701f922be0fc8ad0906f07e441b4233842608ca456c02b15e522ae3e8931a8cbf13bc4a142d985b2369a2d6c39f0b59054e32f8152914b1b5467a489780460bd60c382f4911f435485c85031fdd21c662f8d251a462bf45368d1d01bb07e406e486b99ea15c4577486796d20cda432c55d0ab6141c2cb48579aa629e45858b5d1ab11fbe52d812d15d914be52e8c4f19ae1fbc57744f5807e45321adc4f50a5e43f21a8c35b06a22d1a42accff076a2bc2425c5970b26154429046cb8d961f9e8328f9522724414460904a81d703ac5af46298fce18a2421c4cf06710b562ae850705a920f61dd8f2f15bd0d561aa915a9077058c29d481f853a52c217ac2f50719206608e808e902f33cc3668cf4884f)) (q (ReplayFast.packedGroup 6 0x1034382819684530d34002834304b20a8415584a909ce08a4360c6cd03350d36018834d12a5094e341868507aa133c4998252869b00c421286c10062109425e84850d06247435a821905420aac342834d06d6001446d434d84b21f7c1ea84cf0ece24cc2d18085067607bc3a781751e5e05941a6477181da443a379cffb201e10dc7a246d3818e443a35ac031084a130c21a469d90220daa27cc265121113060ef85be836308dc3ad40078362001a025cbc105f100c601884c109f20d9c1ea804a8b4b4e84052889689f30aac27c41918e2e064227cc4c110be13e407f860b09821a0c01885fb09661694395863d0d3a03922d2c0ff0966367c877860b0bf6464c97580510c3a3f4c0f78a0d0c561694785894307fd169691e85a48c57149447688f30d69169627285470de209420b2c1650a4913e616084c184ca00c21a6c251125d0c2e4db85a512d10a0e1418fef21aa0c2c837431b86360c4c185907086373f7c1848ff084a707bc22642299f923e5407187e680630aa4018419b863627c2018c2ab04a6066c018878d2776139c3328a2f237e4c9411442538556130427c82190c0e066c1fd803111721e344838253069a05243638e4908aa1164258862a8d8f0834992863b0b0e26d2315c92f0d8e1f849a387350e0a1b64315801d028e2b62363c92f087612a41b5834313864b8c9d8842284a700c4129834d81fe12dc69a4253833613e406386bf21be40cc7b390bb21b63ebc2f8802704a60d32191c5250a36045c8ec40c789520c8c06344f989f200c412c886e8d7f13bc0a292be8b671f8433a44f9844e01cc0cd84e6898321bc018440d8b6e256a0cdc40d033600c43ef836f06ce21bc49b83d50f121ddc260869b0a9e16ea206c19b08aa1a0c342840c83370aa4155803124861a0c34282a104b2066c3e08e370b0a0dac0ec81db03f6133c8f694db0675066e018819b09f200c40cd87df0d061a142d9893713f6287433a8dcf0eee153c2df869b03be02422d9c36b099e16ca2fcc06b126516ce1ea87df029248e403581ee89f303fc0a4419ba4861f7c34186852466116422a891d03360a8427c87c106d607ec499881489f31f7c27c836b078627ec33a81df1b9e16fa27cc3d51386133c2d1893303de1d3450784f1125d066e22a84590fbe066c9c68ad309f115ce3e0836e891b367c2468f068a930c1c2f3403185420aac0184501807203840048113070d139e3c688b90ae6050a24fc0e1047a044408985a8890327ac1b5430792e20b1c183446d8efe1334378440d86de0d9c1ea862287bb2b9c1638bcd145a2f0c80a8ab087333f547f68ff51e7e23047e54321a296139a183cc5119620e74578430598a2452c63f428385063f74189907685070c1c184901284ab1fec076838904a1088e49d87ff0d8d07ee26780848307162c4c44085a7524764088833a806300c4042814303060aa40428d9f0062088c20480df0c0e0a1c339833d04aa27741c680ed257e07ec2cb9379164643947b48fb1219a42f460f86d3011a22b212ac0df06de096436542238552181c01f8145028e2afc08b89970b1900c60c1860b010a1034141852103060aa42048525010a164c6cf86070d0e4a3433084e326f2157c27790ef0c16037c19e8f2f01da0c143898223048a086412c8b6f0a9201141908255006242ea12acf6f21d226a48614031806217e4597822111063d3c12a8f6a86433fdc7f68ff51e7e17c4110422386ce1c1c111833a860b437c7f89071061618a463642838306367c3058607010a00fc361840d0282045c28d89970b25060e04281830286060c154808505060c1419081cb0abe0f72190c92f257e2b641c480ec860b060c04282a9067a0dbc1b58259138612a431b846c8507060c3038085067a049401f9389028e045c141884908d90a0e0a38115024a0cf41b5829b08d9060e1548607010a0a0c1cc8321060a1b84394872f120e10340ef818288db1c7c0a48379087611644d2849b17c1103645c878d0ae50e6614182a90c0e021419085250abe1a1c3308d7907320f760a48379058210ec22c8455134a0d94101849b097e100c2d9819d081a233c38f88b724b90e66292855f0a42131419e8f2f06de0dac12c829b07ba127c1cc8459093610ec1a180870e3d0f76314837886430c84141432d86f210ec5f0871e8643052422c8455097e104419042838552021414183050e521cbc379822993ca08a2182c6070902214c1b7836b26f2133c10c825913b508a60398229060a11b2141c501010a0b0410c85210a4a212c1ee81488447181c11180150a420a0c19688b9123514063038085007e4e249d481410222045c28d93790d7e14041b546bf86761ec417041e583ca07740e144f3a2963362246c13d027e1afa1eec45908aa276425f438f93d21162118d0351ed242f482b88c121c108464ee838e810b1a14341808506d61f7449b86750422182c07f86230786115452f84b8842326e40a4408585521a0c342833d099e27b412c8365043208444e1896f046210246cf90ef01fe47b419d92fb06b61ba468c83d508aa24740f784f30e1a0212118c2310d061a1426783d5098612fc4e484551276121448e848d07ba1dc419d86e9125d25be4df814716d2045419d42118d061a1426782111b3e43bc8f6833b1e5e25bc29087890a3925be797940312de) (ReplayFast.packedGroup 6 0x19846bc937905561e34111940109520c2492782d906f2066c1a1834d1e422eb485a4309824a157c16c83790876066c1a1834d134a080c45486910e3e46ac0ce42238ce6072c254855f05b2088c1bc843b03360d0c1a68581040650f468d839f11fa1aca08ac007018e0a8495082ab065a126c2e089ef0cb612b4251854307124eb401f806b0876420c85983090da241ac497811525ca5004a1f82f70e3e100c58f86a50c290cb606382ab065a08342c48e37039226240bf803f028d0cb625482ab018e0e2409293ad06f20d0c16c843b0cb60cb4a44819d10c2428a1c4c18306670b641114207840e26ba125c4430931031e06382c0839f092c42240a3a432028c990406980d21162063c4a9000e031c16c831a818f08641508007018e0c0400491d90666007c089825d047223941c3893b039d031e063800709520de41a1819d08765224400861516ca25ea1acd08321660c24835430389ee24ba099c30323b9031e0038133057e0d340639088864b0bec17a82f8839f03b4228834282671a1415f81cf026616142a94133800e0a848e181330f49073e25482bf000e1a143ef835914320ecc0e785850c821ec4191843d089a089c11c843b064a04b40d24359828a0c6e859908306263f92099c14515b20e240a290831fca179c4a382db02650afe4a282bf05b31a9c1a142c582a23fa215fcbd3057e0b241ac835f14590afe7b88c5884470d0c497863728ad0606a5a8d6c82a70afc5e440f185a6147a058c0b115dd039e26081f481b318142e68182816b103c34d849081270604053408787aa0cac0fa4007855200c430280d90d0e199405a8087000e0aac0e591c3109e0d9428f848f22fa03b404984a881b302d404380310fba155429a8a74816b0aac05a808701b200c430281530d0e1f844b683670cca19843c689070abe2574131884f04ca1b1c9a3843b0952066c0ce80c70ec2039c0d280f113950366018860502a61a1c33286610f1a241c56e80b5010e001c155804323860d9425480d903ca35e424a82f909460a0a06cc2e101b20bec1414153806229d40188605010e1a0c50e85d30c920b0205ac2ab006229d40188087000e18142248f8713ba4d1c46d8add0d0e1e3433291c312ba213c1b284a9016a1f842dc86c70962031c0a98092834b069411182c515ed088e16d8930816b02d40f2822281b30b8406c84a2844729d402182e1044502d605a84c284a7007c09184df08e5036606c86af0929021e1b78265010d024e18d90de810f0dbc018800705da091412c836b05560a841548263067a010c53a80870c0a1a1c3c68add07aa12a40cd834308760d343e4809308ae100c093871f10220a6c388841505fa07d40f7c92b0045049e37d8151177214c2049c43d1f2a41948259023223a44e47b985990c26049c04940878d06181416c84cf03060f54254806b068610ec38f81ef12e6054428f84c5263a22f44148169025a021c669897a810f126c21e808704a61f7c1bc43cf9e5e147a1d9c7df0ffe073a176c84f00610b9e21e8da6800f001c1604223887a278425f4007941a001a008c009002107fe18482ec816b10f41e740078552001a008c141078a044c13840078062181405a86870cca19843c68041000e00246bc9400800f00c430280b50d0e0104200866504b212a428793eb151a19544838add09de0ff4092833d22fa07fc1b29347033a001c29c82ab04c6115c24d83b3264a031c86d903320e2436486b90df21963ebc30985f105ce0042003c041024a10f40038a8f04460b7c426915123b1088e1bc819b08761c7c1d988a909462c3c8a7849483ff066c254843b067a0dac1a1834d232a1f2438f86fb278a2d2c86f81ff073e271a05ac0310082181420086830f824fac488850f024a0cf41b59195044602d4004811524860de421d83430e3e1f4c101815117c205a424d84a31042036445987b5092d02d61ea85510676138c0f181db03d6001c0e480b484470dac49f82390aa2088a271c9110aa218b41114325887606741a18973064912f63f189f4881b10ec1a1871f12e62de492943b386f22694196406d833a0de438f843b0686053c37e806d13310e062f992ca860f0cac1c0809085ef036424b42f386f20d0c21d930f033908f61e982f6831b063447b4007847a02ec00342c389c61482018c03104c60d820cbcb150ac500c60cb8031298d0afe1638c6e80630aa41798031084a13e415582f3060e1cac3998197006210943058d9f04ca21d40f78abf24720b0c4318a0d057e18ac29f8546860f00c421282f304ca1942179c2a90556065c018842505e60c1c17982a10c0e065c0188d9f084a1a1c25c928d01ae3bdc3b842f38c0e065c30582f30062254c341862287472fb46774307841e12d407d88b92956254a179c2a905560dbc183806b0062254c018910f032e367c3058425067a0a8430388b905e6083c25a801285e71f8c6cf849b084a19cc45c84b90202035c77b83a31a7a0ecc179863111550c1e183895300610c1e154836f05421a0c48e8031221e001415586830d0a065c1b584cf126607bc26790ef1b3e47b455f825903f60c8c2f3833b13861ba4183434d86861b0425441978552065c16042298a360594276419784ca00c421a82c10062254c1a680310d6a08a430387e1084a001436993230c7624bc10684e7097a)))) (q (q (q (ReplayFast.packedGroup 6 0x3cbc116870d07410cae3d8832b1726207a27bc391067a165c1dd80ff0abe126c1d044f38982069a214cba3155210a225dc3cb09760e8c5cb8bb328f62a9a22fc6ed0b1d0c868a58aef19e2519c52e4305860a4ce41908c191aea33245448b1b1946034422f405180a24d8a273ca3f047e44ca26dc3bd107513063d587b30f2512ee1e58348839f437c8628f6720e2420c85d81cf206512c610f842085ff11b417f92be895f0a6c98f842288db0f2c5d1445383da4d8a175c18f05d623da225d1f505d603a2220c95318bd105e4a987e71a461b4468c43a181be1f9c40480c70da20e821b6cfb51eee40e4199836c881b1e1c3f143ff81be1a8c2f3832c848f1e2412343f789e634aa1d6c6310e410eae4bf91aa874b516c5db43a19616354c6ab947b19d10e7e02f8022872b15743d98452871f0ba42f785f522150dc63ff8954869f105c6d34137865a04dc11089a90bee439a09bcf4f1ed63d4c7b68613026d0cb619690c0869b415486e8f672066076486d4333a8964402196d0bf1ec640c40ec9052834b0e940d242ff8e3a47d41b841a5834a1eea179c39517120e7455142e58a66275a16ec59304510b6659f83f285932804146c7a90f624a7428b879284a7182c6cf819681030204290423d9b3e1dd2106c20d01fd02862ed85d901421d1a116d32d167507be45c8add03dd083661480fa840727741d041f78ba20cac0c740eb931e0fdc6368b111ad633bc0758a7c834f1e4c0d380e883df0bfc0c0401f803e136c3fc40879e461a2c04384e883b713740ab41a587560eb20c6c18d19d1066e64a8963147623d20c6c56d19dd055e11e82e4828708ec2ab411d83ea264a051c0a3272902d600e832c815b0aa400340a3a73a1852049c59b0b3e16846bb40799f16038c7e0406d8072051a003c00701261dfc34187890c060a841608219028601b444c884f0dce1bac15d86e30a1a190413580a300c601e4220844b023a094c2dd80b505e501b604981430582001c341860300da192450e885a80db024c0a182c104320aac15080070efe1a0c3c486030d9201b41bb826704ba1b8c35c86bb239e269c526818d015a055c2df418d833e26cc4e089d116aa272a036c09302860b0410c82ab0542001c3bf86830f12180c364818d14d2028c03686f10d7202b42df85bb02af077c258846c815b29340cd82dd125d028e10c82ab05421a0c30184cf0e360cd41a6815701464f62036c6eb00c61e24526806d143238dc92184b103b63f4c0d2851107fe02b20d2c51d098a1032036c6c900da066e092843b068606741bc82030cb61a42036c51d098a01ac209806c816b02d4251418d8efe1ddc341860304d6089c15d8073039a0e3a0a1c2c1000e024c34186030062213c073c6e70bf20daa049c007012612ec0038143000e063437080930a2e00fc15582a1045a0b04073860311724de4343819b0e0e349c10681f72751066e17f864923ae0c940f7917d00f207dc07690d90952066c21d81a5033a15ac1468cc083ef453c16c41ef8c6a09aa056cfab211e00bc05640938556001c04982c104322c840e582a101ce0d3c56e86030f1a22e4343857b05fe198432481f70e0e25b46938987041a06040f784ac83ef0c942734093800e050c003857b01ce0b0432493570c061e3445c84af26f21b2433982ab04320b2499281e503960ccc2af809310aa07dc1cf819b15d20de21cfc4a903360e7c1d48cae8127192426080930c6a01e459c42c98582086415580070af6192430186870cc21e3445c84af26f2039c27b82c90e0e25b469381ef130e4f64797852a89ef15ec45c860326f21e3425784c10d0e139e8be80ed095210ec0d2819d025a0d047f044c18e0e083225dc5191dc106362bd8006812714240c685930762024c260422b8f52172a073c0070062050c1a78add0c06144c28c88b90d0e15ec27382ff0e521cbc0f381df07a6039c11584ba89c71d143a18cc089832e1428244bb81da060475944ad81da436222fc177106d081e1038c56830306045878b1085970e1c70e82ca88af1f944038cee88a70244316875087c3293418d40c7989e21fc636404f83f60daa003c0c7000e013a08acc35022a31fca1c8a4486af0d5c229404f809e0b0217bc68307c100f650e873d0c7a00f2129c3ff0eae1abc17b88e903d6094a056d083215a3eac827909f015a42aa0f7c2ef03dd024e0f28092809f192402742bb8dc61ddc3bf82ba889b051412a42978116023482d42478d061e0c22f41d9848e0762139c297140d00d60f3803484930924139418197d20602208c18516ad103e060897482b305644bb43f78a8618a2198c7a9066102f610580bc87cf176c1f343b5876a2e1a16ac75105a9076635084ba806b076401a43b381362e621d0c7dd0e450e261fb826a86ef17ec32085ea869b1d9c421433389f635e2196c41105ed0c26090802285b3024c167c13f027a008a164c2fb13060be2111cb97154e26045d98a2712422eaa106c767066d047617d82f9023a47b20bfc395187e0e845bd41158ac231a2063c2cf000e12a408a80c70542181c34386611af20aac1118309007e1e34a00820d059245440e4817f028e18ec3d48337149a0d3485942c98ce6157c16c843b03360d0c1a68d1b21120ddc1cf88050592271a184c1cb0b0e0ccc2544223818e0a8408a86070d0e) (ReplayFast.packedGroup 6 0xac15c404b87962892015c0150002123407f8259048a00ac40a84b7131e011e8878d3480570abc015854114a900ae2af848d09de03fc24d833d01be00ac4c780c7221e011c446402b8abe123427780ff09360cf42bf804b0746194c1e5849b01be16bc46b887d009a0ccc9fe80470056109422e8437097244dc23b911a809b31bc6788b1307b251fa023c3cb066651349fe82e9091200ac110888b0016011c40980af1f45000600a8001055229bc23c4001802a367c0008b530416083407f90ef162a04e412c80df009a021c537843d053a076479b8f73036d013600a8d9f00022d4c10585c9041a03fc8778b150272096412280df010e29bc283843d053a0f2c085822d0099021e1e58d9f16a60e4419e80871b3e2d4c10585c9041a11544c2858b0e6e109407f8ef721de0964122833d081e086414e8f2f16de12bc3af836b02b21c4c3078092803b00b44e24001848a096407f8d9f002a00740ab836514de000428f89dd091e00a64ff881e800329bc14e850714ea109421e871301be022c0ec81f700523ce479d8f2b107217bc00041d99e663e947dc8fa103b23eea0fbc0df036f3cdc7e289c51f8d022e14380df045a022c085cf7f222a40f488981d920b1022e06f804d809a022c1089062809b088c08581f704221964026410ba256418c8109049021606da116c029005a3d22024c3df00921fa2026c2b1009a2b52111c6110c32411a108cf55138a41820fbd047138a3d420dbc3df056201341194157803a055c53a4029804e00a47ce8f971f3e07647cc417f978e530c4a587ef14b633745768ce10aca519a0abc36b04b2007453780ff21de367c25b8157078a1f8c2e2881f00d60c1a0abc0ff003a12dc1b58a6f002a43bc12c83bb02ae1ea420683cf0675055e00a831901fe12dc1c8849b067a012a037c59900de1ff48b18e51207a2714824401d802a43bc6cf80ff04b200741078815096e03ec1e383c501a6035410d8219053a008c26e875f09d6207c12988e6803b00542908d9f02ae0d944ee848f003a207c1e3401d8a4a148407f8a010afe27ec382870309da00740bf81598966510a0abc0150a4a09641b5840d02ae157c07541578a4a148418c80ff21de0564344842b0e221c3c276801d02ae05fe21094d682af12cc0ab845482b31ee415c883d0675055e3be821f0d1210ac38880bf867e108a025c3a3229602fc1908aef14ba04b462740159b3e213c00a8f070b92012c0188892824308441b5404b80960ae2043c3a3101a2e5a025cd9f002a3c1c877820b162a04e42e48ef701fe213c12c8245067a086c10c829d077e2dbc043836513ba3e1c02585b30afa027c338404b841608343898d9f0b923bdc21284550b1a056421185df0bc2183c232804b0127367c2e4855f1e0e0e4407f849b01be1f9c54e80c720f60e8c1b68381101a2292043c84f04b20e8200ac84f012600c4303822500320054043868d01fe174c4fd87050e0647cc090842115b2254c2364087909e024c0188607044a006400b8015010e096419e836b0d1a43bc6cf80ff260647b44e181570242083c25a87df04a60b5c4a982fe82af03fc24d8d9f01be47b44e187e70242055c556817f0da20e6a090c4b308aa23242114093810e213c19e809313ba0fcc0db89dd07e603fc4278d9f04360abc090820f096e12d42d985df04f2004c07689530d7e2592090c9dd07e604840fb87fb042f443c4b241f7931e1afa090c0ff0936367c25989bd0d02156c4c7870d07461afc43f8ce88127021c4278093024206de0d286bf032f0f2c1d241218f32157c09087df0f261d3c1e5822282431e642af84ba81270dac04380ff109e43bc6cf82590432024c10784b701f62dbc408819729ad024e19e8259109e0dac10d82190242024c4c7845721b1024e3f182af04320dac07f884f093643bc6cf8259067a1644049815701da01ac0fb4157a21e1afc1fb4121855e43bc07f879902ae16dc8778799055e03fc6cf80930241055e3c980e90e961d243a78939263d04862608799055e43bc6cf80ff08be163c10684b90f521e9c0ee833b024212144b0834b1e5e0d3c5be4121821a126431685a4812712cc22a845f0b1e1a043d4896106761b141a5812105fa10545be4087909e367c19e808706ca3e1c04980310c0e0f1c1e0822507861f7400c866502ae09c2049cf8713ba0e4407f884f21de367c04983c70fba174c4fd89ff0e0a1c0c0db822d041e12d402d8253042e2b641e58429145108b607f849b1b3e083425c81dd091612649df8ad912a60fda0dbc3c70ba61f742598455045a1b640db877481273e1c4ee80ff109e086c14e8093041e12dc25a87e10b6603ec2a787350bbe1794338870529564efc56c895312c9024e14e89dd01fe213c6cf8093103e123c56c885718d108b67c3873502ae007436c40939f0e27741c8849b0fba174c4fd83bb13fe19d4382855f0ce24efc2c78ad908ce024c1824087909e08b43038d9f00620dac1e383c10f0a2324043422d81fe213c8778259045a083c25b84b501f60354220836b078e0f043ef805b0b8a107c4a98832888308b410780fb109e096410c829d16de1a7420bc20f01fe12dc87780df04a6105c220422d845a0ae21d0c0df0d9508b612c884f053a13dc8778d9f067a0dac195833b045a0eec2e284bc845b0e4407f849b1b3e)) (q (ReplayFast.packedGroup 6 0x4ea414e84b7013215e404f802d06d5026653a8322812f254c438401380262834000402d87060cea009d36f015e0264000802d00262f5422240138a6e06f43cc80b70416025c01c8a77020609cc58a8b6f059e045c939823b028608942eb8013193608fc51f84e7134244f438a911e805b000406080af0132096414f8501005902be000803901de03dc24f8035011e02dc32e409b91c633ca04cc00103760256153853681271f7c074408ba3ea063c2c9400184ca0002043c4e10b29020610780d7096a040a037c5ff07f9012e09083c4807719ec5ee402b841647040e1401b8c0a00c200ac2c7182d0006000936f00360054000802b009600ec11285d914de29dc8e883cb07f20d240378081041602dc5118139162a008c2c3899109ba0a0a040c3cb0692069416891ed073a0e9c5c4406f8796208c3b18efc809700ac8e8801b002a000401d8259048a030410d80b9053e01bc04083fd009648643378387071a1e9c3d992330202164c20980f08103474404380ed0101021e90c838d0f4e14949188592810329dc8e884ef01be208c09b804500461d8c040820f0b862c541b585250af2234c1c189f28103037c16185230462137c2f4406f84b20a7c06091d1264200b606f8c490bce0d32015c2b90056000407b80ef0036005401d82590182086c14f802d07fa12dc21e806f009703b4025406f818248642c9851f020a2db48f8810d06d6123c0f18f87131613a2025c001053e005412c804381be0d32016c001053e02e4060802b0036005401d8259005a03b490c80430a4a12d407b80ef0b6e1c5c04084d914261a3c1b5806b0b520a6c388838506e5010e90c80c1090d00b6000829f0036005412c824501ee03bc27780df0e2e443c5b68045026d00ae24d801b002a000401d8259067a1e642c2855f0b1600ac53781af019602648f680df0796012c1a482f307960e640968aa310fe2aaa015c01b002a1e642bf800101ee03bc01d8259043602e414f802b07fa12cc21e82d911a60dac1c181b08057000405c801b002a00ec016802b06ea0daa016c001053e02e400d80150f32161426080f701de00ec12c91ed0e9e44bc0c383f306622db41b581b113a6206420a80db097100ae3cc858b0afe03dc0778b690321006e00a80010076096400d91d100561e64511804314de08942ec802c808747445118799053e213c22680428057006c00a800104b200ac03782b8805b06943c5802c80df030414f8595109e4864076804381be1d8c2f68398805700ac15c402d81be065c44791490cbe0e62015c259002a006c8e88001048a030414f9321109e4acc2af8a77067a117c3d487dd06d60c7419d835b0056200c2f383dd140500ae41183ff0ec60ba40cd92e680370054000801b05721e644278259067a037c060829f04aa08c422b84b701be0e6419684ff12ca307c4be86ff0eca1a84874401b909e000400a803b04b2006c0158225035e176c2d4804300de02dc45f868f09ca00b2037c1a5257e065a021c03b035e16a411285db109e03dc07785970b1a02dc5b4872d031e09fc06f83cb032e012c1a48b8d02620e62015c84f01820a7c2ca8597243212dc07692bf042d006e000884f01ee03bc00a84c1003600ac3ef805b03e600b656c81968057000412c80150076006c11285d907f206bc2d485db0bae03dc077820306d60cbc4e18b6902b602f426a809b07e9006e00a84c1000203dc077803b04b2086c05c801b096e12d43ef8793034e1ec44ee87490e9e11841b588550675006e000829f0172030412c8015109e03dc077803b0b1e117c90c87a90fba0dac3ad81b100362b6406f85490699005600a80011bae0a9c0154015805a00046eb8525000200b400a91cb0bb6375c153803b01ee03bc1e38107016e1a3c26a8251032d00b600a8001054e4ee200ac0011bae0a9c01580012396176412c801507f22e4c2ed82a70076174c1b5802d03c60dfa016c5a906522da405b8774802b00046eb82a7002a00ae222801d886a0f2c6248ba4802b1df4000803b054e07048e585db01ee025406581ad01320f043ba83290315000612c824501be03fc6cf80150002123400e86070056010c51b8425096e10f403783fb26f226ac45c928d01160b5428f81811e5e00b47e1901d226a065418985dd156100b67f98f69206a3ec483990c7005a084c14b8109009101be07f802b003a010c51b843d002a0004877825900de1544488851f140218b4537860704b21a0ca52406f94de1e0c3bd86070d061f04240402b803a00c434680150a4a00740188607002a03fc3bd87830b0a15fc5ec88c90d165164331806f096600aa037c03111922f6407f820d0972077424c852105ca1f34276402b8a42115417280be803b00ac3068043002a000412c824514de29d4157848d21de367c07f84b7096610f4340810d003a01bc04580ed0a3e09dc184804c80df43bc07f843d021a1094157848d01be1e6416c84f30a0e0dac3d4831d06762df42f3944d27fa3dcc03791371f8a44a440e9138803b03fc21e84b7091a43bc6cf80df010e022c28f809313ba156c0c08ff321c2431c7b490e3003a3ec2049c4b706d60b9c169931f05aa060486c408b8b26141c16a886504561ec41ca408781fe10f421280df05b20dac18e8faf1fe23d9c86d802d00dd01361c587b113ba4f3a015c0150a4a) (ReplayFast.packedGroup 6 0x1463d48ac6802f005c06082c0802f180400b9205030500ae62b8c3f040e31542688c52802f309490283bf23ee005c00c805100d2187c327864d0ffe110c3ee802a80a30efc02881e7120501460288727077e072c3bc87810f12024409a89570dc901a61df80690fba02543d887b90f7a1c0c17b8792812b0efc0f285832386490c3ee873900624d2426083f3094a1d3c321849902ea127425c8283012710bc62f4069877e07942c191c324860a6432892eb08e612640348409097d023e3c0877902c2189a015c02b000e1e4a045c47b01b10216061840080db26fc142405d99d232fc1c98c6880af182c0004025811a0092027c8f925362c92026c04d00021d4c1b7404d87aa4d1c1b5404b842a05ec5424047829e0d045614045914219e2021c0630101010693483608073126c595403586ae1162016cc13182212846044029866a1aec2f54025805e1b5c947401d97ba0d1c51a401b80362fcc677401b84121fca00ac0151ae1004e8aa90ac80231eac31c40098baa12a2000c00101fe4dbc00440018012000400d936f00224d0424682ec8023000400880090026006c9b780250602096401f93410542181c8ec93a91b3e00c416585cd244e045c25b84b3087a51540a1898b05ee00b200dc001269a0022009c6450e561ccc9c181f500621a2a004c001141a004c07f801b0012004c06084590039006e00980ff000200240608bd48013004c0088001003603fc0a280950592025401c80e10226002405484590b8600a42af808b086a03b468f8c5f0ec626945398ce1019a2c12014c14502ca038200dc01301fe00440098001028a170c28a89dd13fe24f40208141022615640c08009004a0d94065801b071612b200dc2a30095004e0008011002600a401a8047003601140d5820b21de083458a813908aa00fc11286d903d2010a022c013006a082c022804c80372a144ce895f264a4ecc00d4047808a00d40098011000224f44ee83f3008e013c28a8199244e3a6c4df84b308e1013e105804d9b3e0722023c99d264a278a022c013002200040df804513ba27fa022c045002600040d481bf041600d4014801106ca2774991803f044a43bc10685d7014204e408b884902b101160098001037e00d40148011008227744ff804508024ad40a385d91bea3514087404580821b0a01ac0290026082c00883650002091406f803901de00d405b81bb037a02ac2d4879900da008c02e84ef008a015c5ea822508aa176c8ac8407008e254c4f3404792a604da014c01300220d9400080c12442367c87780d301ae02bc014821b008e0abc55f8681007e16c49aa84db05d60a142c6874b07e5011e00980c11b3e000487780af109e06fc01f935509e22402014c001002603046cf90ef015e488406b80d50022267454289e300371074a6b4013802200040a283010026006c01484b317aa115436c803f23b2089400f80438bae0562014c145059206945ea910f047e437200dc00100220d94009801b028a127c18083c707821f743a78a130f220c6428a8f870ba6076c3818159097212c442c8a550479006e24f8301028a257c4ce87e1150a10742a7851529ad004e0008011028a127c0128d9f21de004c00d8259055e086c8ec93a9022e245417580290a2a0b24026402d830212b2014d1d9028a277416482e10645006e0088001093e367c1808145003612cc4ee802908aa1b6450093a9103d00a60a289dd1b3e010428a80090051006e1c880130022000424f8d9f028a0c0424d8365067a29d48ec93a9053a21344ee8323009615fc3c384b10179004e0088001093e367c0a28365041e26743f08e370e6a48e44ee87030e0214548ac821b23b2207c17a80ed008d00460008a0d002603fc0008011268200440098001003605144df93b3041600b412c803f17aa08941b1820d0bae025c1b5402d8026000400d93b3137e257c25b89e304b200fc1b1808e8037006c008801300020dac12c8d9f091a00949d480850f620a341c581a504fa010a00dc0130002367c877801b0022000401f82250bb20094140800127520044009823c803704e404f8ef68023004c00082871b3e004400d803127d6143c02083fd096e12cc1548abf004a00247858259054200b4341804e805b07bc86c9119224e44d483c81ff20bd004600990ef1b3e00040088259055e00fc10d802d028a26fc9d9884f26aa4ad410581c9122a2c54175808f0b1a1da4225408fa1de12dc1b584af29ad00b624691d9275200b4047828d0131023e1578117091a0c04877808f01260dac98f809785360562049c2af091a24548778d9f244e0624026c18121b20134076408f922a00948778d9f0b9a0dac19d829b05d61c2c16e402d855e4ea448a91d9022e0c0401290ef1b3e257c25b836b0b9a0bac98f84af0126025a008c01321de367c0008011028a26fc9d9820b07722c541b5802d041a096442784f50b4d00b60008011028a0dac1dc93b3137e004c25b89e304b20a7427a829b082d00461c8801321de367c24d8001067a023c05780250602096410d829d275200441b58085263e0a6c01687a906560c6428a846f02b2121405ec95302fd004600080131b3e43bc057829d0436096401f836b002207ea057c1392442027e06982ce811f004c00082590436023a04cc08506d5023e6cf90ef041e023c06980d5059e))) (q (q (ReplayFast.packedGroup 6 0xcc783858b000a0782004c037002e0d840128011000e1a0c3428219234200c4041805500a623140a48009085900de921801706c200a40128011000e00c434183bf01820c5c937807523ca2afc78380d30792091c1b18967297900a624d849d152212aa012c2ab002e490c01284c3095600440038685077e0a849508037005246444c4403780621a0c342826b005600dc15f8718806f4f6c840819f139e25244d8402b8fba24644b54029802e490c01284c3095600440038031048e428c21a8350804b005c921820b0182083200bc3bf015a030400b8409041601f403b8268802f02b403f80ad077e030400b878300f1005e00b93b3015a03041058011000e00c43418685077e03ec877860b229e1dec01f9191256a09ac35b8368802f02b406083bf091900461df801100de02b4060801727d62dd455f80371b3d005e008806f015a03041df81e503064d3c9104011877e00a400b8609231600ac012914507c602142868e1b14a24a7429d86e701821b2421e84030022490c04f849507661f1c04b89ef0a8610ec093871e80570efc0128017005245141f18609010a143470d8a51253a14ec373801101821b24028849711a6490c0154051802e182401480850a1a0efc012914514a24a7429d86e701821b2492180b68057124404f4029804a060c42740259132005e1df89df109d001e0158017077e001c0148799004a06f4060805900a2277c12e82650cd6293425480f30c6e3534a2b892e8057005c1df800700521e6401281bd0176030c060805900a21fac4ef849b02f647a4221893500560974132866b07c100ae9218bd3139a1ba456c83bd098a00ac23a82db061500961df8017000e00a401280598fba18fc32280e8804b0efc00380290f320abc3fa84c1248600940f2805d00b212fc03091e880bb30949104059800e0efc0148025002e0ec4028825d04ca099c19c8a4d033e4e52012c3bf000e00a43cc8017055e1fd402887eb0982277c921819300d207ac01280d700da12442a1861f00ba07b402c8a810a750176223805c80db0efc00b8007055e01a40c992430052277c3f587990fea009406b91e9089e150c02ec2650f5a4e52012c2af013a07c40f58799270201443ae8025097e12e4221844f0002035432086470a7a097410c802306c61ffc12b81cf06720bd45268ae100b900969c082870c0209741328267067203fc251806d084a0092036d38103da192c8ac861f20d2024a034c017077e001c01487992702490c036806923d21804133864b0c3e0262036c017077e001c0148799036a277c320864701d21ebc055820480c3092c24a402980520efc04791511312001c94e8017055e0184324825d04ca0ce48a983bd01164ac4036408b877e001c047929d002e00a48a8825d0432099c03086411312022c15786490d92490c375813d04f602840118155013d023e00b80610b161e0432485fd0de201ac10e4025897e128c04a80a5004a42e4047908c804b009448988ef005e3cd2052cfbf214e3e2407189ac804b171c32b80251f7d025684e90c9011f0f5c1aa4029877e005c0308649000e030c05d8029253a023c04a80a509fa0daa057d469248d029604785fd077e005c030800700524a7406086490cd6293405280850de21ae4009892e814b490c364801700c2192406083bf000e00a400880a5013e030c05780b7016902be01480bb077e0b3c52883bf002e018432086eb0caa001c014808f0c924a743358a4d04ce025405d80c3084a0a1c3ae8b8500460b3c091850d015d02de24d8096815f423c858866d1225029600b826d000e0efc0148011253a02ec06185fd00c219043ff864917160294375924522821aa2052c5fd0de24ac41f340a194861fe204ac08f000e0efc014929d0bfa005c03086410ffe1aec1328094813f128c04bc34306f212a421d83cd0e3d02563358324811f097400b4029802e06f42c580c100c2190432485fd04ba099495881cd00520254035808e812b29347028637095101862fe8007002e0efc92180610fba18fc39887270ffe1e5c04a80c1037247a4255825d04ce19ac04b86e724561b7c0678a5f0bc602662178148812b01843ee8007077e17f400b863f0ffe1e5c04a924300d247a42558731055e19a41ea809780123a1a034c20b184a0832030c3bf00c2025c04540618bfa192c30f86210512001c00b83bf248601a404b8989229e4544229813d027e14641328267108601841578a4d014a130c21340978b16114a034c01704ca490c25584c31b2617f4325861f0c421874335806904ce005a034c42f0c2d001e00b83bf24861a1434180690f121dfc3bb808b000e130c255806f0062025472994bb02da1874499837303be0f4c0398e87038e500c734831f0339025636f83ea811703046128079a29e4882034c6830d0a005c1df924300d2082c0608411184a123491080ff0c1608342048001229e035c24d864906ee04943bd87830c36168c0b1811f149a0d64570811480d3005c10c806880df022c92a4069a4860efc00384ab09861a0c342801700de00c415580690c7e0dc42c584a920d221a412e8267054201e484690a90606428203cc07921aa42e418190ce80f30c3c82e904100f20ac41eb899a80d30efc003806f0062490c25584c30d061a1472981ed0c420a8495084a920d20bf408c884305f1) (ReplayFast.packedGroup 6 0x267469a820f14ba0ae400e83d106c2339c068806900da3244494814f002600f442e805b15de33a44578cec80271f8405192390b861c1400e8ce701a216844ce8a5d19e2313c15c8361006633d401f8ce9009604c436a806f002600c42be814520461cc4a26401380de1f8491c8705133a16544c680c100e6004c39a4073800a199a037c0050fc20df45d884cd175101b61b286da807f33d43f092390abe29746279325007e263c5778ced025a07e40bc8b67106e1b246488365265101a667380d1133a29746278ceb02a219e420287f11692227c1b2841b1056245c45b91770a5a1e7c3d0806919ea01b4992803f131e2bbc67680b108c501b6262820f189e33a414784c715de33b4060857d030a050c4df81c480d3267401e885d028a251c803402d93ee33aa00ecbc917de0d840518a350402304c3ec801d1a6a0f2c5b88353005a0f6c43d873f05260e8c107806d182e00f40348aba80db1f841a987d904020f6c43b88e100d22aec9928c0b0daa159c18a8c0e80d32d7c2af89f8805b0ea41d38c17007a2aea00ec0a3146a0f2c5b88bc9133a00b41a9801c805b267403f8c130fb228d424d802d14ee2a445598abb058a303200eca3518221f6c1b0864917920074605813128662f8460b8c0d0e0a01a200ec00517921924051807f00da305c37383b7009e0072036c6f5182101a642d8a0106ca302c5ee8131120901860928b5280171c1c6938b35066e0bbc005405f9246031202cc0c10056172201bc6f3104e1bcc21c803680ab12849234045808a5022029d1d927520444137401f8032007a028c3bf0821013e1b2889a809b083c02d402784ee0bbc0eb82f104f2086c10c829f099e2df45b48b6f004e247a01fc20f0af227e201ed243041603040018263041900ae18b8d9e804f086c38d85eb083208da00ec00106cd004e6128056801724b42f5823905f500263418d35015a01fc00480310016112400992c501fd004e00e87310dc60ddc1b7400b801234d400580130d0a1a0c2b94013855602b403f86850d06039c02b400b85da002615482a11a6a02b41b0800b0c92150c00482ab00fe037c14380ff1b3e1124990825d001e40ac82682b10025002e69a80ad00fe0d84122800901be1a1434182870eba09ac15082ab055200ac6cf85432642003c7ab90851f4e4134013800b274e41f4407880b109e237c8b784ef057611444869088806f3d2c2198f40806700cc3ec87cf1ae100ce67887cb19e9002e21b85f312b2002c456402580020dba00ec2b905560ae403f801d0062112407f401d8572005c012807f006600dc01e87a701fe367c224851b007e1b141c5801c807f1a0c1bb8360807b009401b891105721a0c2fd85550f2a17843db874d00fe03fc87784490c6608a201bc2a9057100ce15c86830bf6009403f80330f0a0eec07f90ef0892146c79786b7007a2932019c2b90d0617ec012807f006e155401e864121de00ca01bc0250aa20ae434185fb00fe1f7407f90ef0892146c019864110d24f32019c5fb22da0d12012c033004a00dc11380730ef61e0c07e82610f3623fc395893b00620d9c2838326806f00cc012814b0f0600cc2fd80250d0600f412e9042806701fc01f94c70f1e1dec3c1802501fa00fc49d86850d0600dc1db858b00fe0aac1508d9f23da01fc87784b300664fac9d689a3071100ce0198bd3001e1142019c4b3044e01cca3b811f0b462934019403f80fe29bc22a8a6f17b21e0c012877b00be089c03980fd00fe11640ac8607023a1c44121402585720d8403f802500020aac3054025848a1a1434180250f0613bc03f80df084a00f413582ab07e243bc2248843149a3d7484790b30b322b6a012c03f004a01fc135844307e100969d6878f007e013c1db835d0b1601fc026843d057a148402883d300e63a546d78e7926fa093c012897880a31a0c3c1877b043e24ec48e8688809f17ec30f867723260af49a982f6809b01fc5ad80fe807f1e0c03f803f00020f541b58649009900fe3c1803f00fe00c421f804c807f4d2447f80378f0601fc026401d801e420a009cfa7209a0fbc83e4011942e07f2007c9d5001e2b8c1c98acc801f0e5c1d38c42801b089c4ca4003809e00740048011000e0efc143875d03263a3c8588e8b211e42bc2fb800d00a63eac0178037007e427c85681cb276a386c85580131c6a22d402888811116221c442904f2146229c40988c7165a4f7405980030aea15dc33f867d090a003c2da85450fae173c34990971196134c29488dc80a70304008801d211e00248588007215e0a1c3ae86a10cfa23ac478917522c622246f88f5d01922d348278249205901462fb8058801b004484790b10bee001c857800d050e1d743e28055018602ec0288053214613bc02cc4330d3e153202ac0070f8a004484790b10bee00341df82871f5600fc94e9151039614ec35c85110de1014600387c5077e490c06080c30176014c2c5929d126a007c0284053a5621bc40e686b90ff1014601184150985013e00383bf00121e644ef801d002242c41c790b30022423c1df8287007e3eac0de831b0a063f9201fc75d032600dc84f87f5009e413a01bc08d1cb24a6c947403382660096384906d1fd5007601286dd12520b1c00e4025800e22542a14009877e490c00b802506c2002425c84c301ae082c060831700ea)) (q (ReplayFast.packedGroup 6 0x12dc69a801125b608041af84b50936037c15c8361048a054c1d486cd0f860ab498282350d4221dc3d087a31826352c47091e701a2157c003812500b10046051800b096e34d425a849b0002026c3e4875d05720d845f78cf114ba339c34a863101a20114675801115de03040158c4f0a86205c390890f1146120c201801712021bbc39281312046018c4f180571069005e5a9863b024a1ea429e816f00c643ba008c0010022026a005c0010136002c00b8aef002300643ae80010dde004200eca5d288a46240218ce6803329740fc87c90eba313c2a18817025a037455c93c519da236464840178002026c00b8d350146002c52e8cf10c621f243ae82b906c2030401580ff189e150c03188170e4a05bc03089008017028c000809b05720d8496d801917f203048f2802b01fe054c06a80d300c6002c48082cf16a50066000809b25b608041af87c90146037c1e583af293e211c480887b10ee20c444888e1003216f42af857928ca358c09581790e861dcc2a5805f0345006696d80010136005c69a8631055a054a00bc0a30002026c15c807f01fe02a4060801725b608045fc8847075e527c43d8901106216f42af8579034605e45fb40178572028c03f80ff01822bbc1b0926f041e040c06986ad12a229dc914875d246216f43d48017006a45140084017803e021c29d401399e22fbc34a80a30002026c1b083a30036501c69a807f00ae42ca008c75d0002313c40b854314ba026c3e4819303f204b406e8ab920464f146768c9111b20512005d305245e129a003c87910f6209448588a302d61c8424180670815000600e83610572028c00582c718de29fc1a98011000235740a8800724860304105803d00560efc1d1807f03861f6c07f81250071001e051801d00160b1c53f80011aba05442cf8011040231bc1a982b907a22c4c09683a7000e0e8c42e81451fe23fa458683bb0f3a2084661886d02ee1fdc159837a800f05443ed8fe88003004400580a3003a0b1c53f820118de0ae41b080011aaa04c40038b13028a0e9c1458ff107460eec107899d054a01b4661805b193a0fa46b140078fba0304003820b007a005c0158051077e01fc4618797038643bc4fd8a8105bd00063ee86e700010046051801d00160b1c53f8c6f06a60ae41b080331ae24c1443c887b104a1cfc41888a30022357438280130746006458985711c8e0ed449383ec80330e8c0518a7f05720d84060820b003201fc91480ff21de352c24d87bf0a7900660149236802729fc10787e1133a170c152806d2472126c6a58c9d133e053c201853913ee046c0f5815d16da03ec0318c2504822a145898509062a2102008c00b003a0b1c63780a314fe35c49828879104a0ea4019820106a60ae40a88011074605a47f4813116264c946aa401194fe16ac57f88d5024a0304406400b803a313c6788a5d00260e8c3eb800b297e339c00c8ce9246e233c4658825116222740239295133e324422d8403002233d40c685ad0d6232bc2628e1f0eaa2502008cc4f00260e8c00c8ce90146297467887d7001652fc91b88cf104a011c648870706c20d94673801d119622744cf840300360ae43ee800315de004465783bb0e9e04ec0118ceb132a0eac31292188047001406883d10d2e3b1c69a817100fe2ce496089ba8033002c6738013297e33c41d187d70146007434a8a5d189e0d84122802315de00648cf804f19210006002870514261ce46128000804700740058ce701a2004ca5f8cf107461f5c051801b0d2a0ae41e88361004601fc03d8d3509721a5c8f28ceb109a2dba011c0c114ba4884877848d01aa034c1dc82cf195e01644c2855f19da36240be84031d8e00b200cccf501a2006c52e8c4f129a037c577898f10d604b4416883f052a01c46c4876b195e022422d8ced02e205cc924875924be1d544328ceb0a163ffc5b18697005e0122005ccf100260e8c3eb80a30036007434a8a5d189e253c4a680df05720d841e580d70016006469a876d246e233440d80230c5e18fc322805d28362bbc339812d004e33d44c7886b16c620fc0d0812900ca019c04487ec804f1f7437380e906320e4423f8cec80471f5c06b802300c6297400d8c4f04364a2412d802719d6054478084cb12520c44092812d061a1c1c38d8aef10b6103c67a80c11a7226142af84e325c1009e52e89950f8a3244494943119e9008e0028a5d189e4884577812d233e32441b287071a4e09ac10d8a7500a608e401b852f29061084072815f10d6124c80e401986c2192403f84b301fe4dbc624400b8146035c52e8cf1189e0ae41b08ce90262002c324807f0966488407f814505564042005cce90146035c678801307461f5c52e8c4f05720d843b69237119e2334412881b008e32441b287070062009c322805d184a2bbc0fe8caf003202e4877869908d6002a00ccd2700320864011401980320bbc433403186ca05144df820b244206cc0eb4027800a0d846278013074633a40518a5d0eda33c43eb9237119e20940238c9106ca1c1c69388cd1036232c436813101ae006c15c900d006248841358aef043207f46578a75059a14bc11791ef049a057c01382ef0b52029c1cf4031800a1c1c1b280d714ba018c07a80f902ce06cc0a681d7162a0cdc47d8b7700560b8c676800f0e7632ba009c0a30fc2132405182a50146) (q (ReplayFast.packedGroup 5 0x28c000809b05720d840068bf916c2054a001c0070012000404d92db06be1f5405182b906c2000c480885d0746054c0028bf9001b030410583bf0b1600ac0e44005825a0e9c7f4827522960744031849b124a39f2001c00925b60804000809b0faa000c00686fd029e52540a9400389de001c00480a305720d84388800517f2030400183bf00563c1c12c821912dd003601d8008800b0014003800906c200040358711001a15bc2b483a30fbe02443a68bf6800f00240038014801b000404d800925b61f545af81528013001400380a30002026c1b0806b17de33c452e8cf50012083c92187df15de07e40068d35002233ac71b8901025e005c00981d103aa053c648871101221d043a6874f19da32bc0078569034220bc415890b25aa0cf41d686d1189d004e1b080010136028c5f78cf10012003469a800719ea0044675801724862bbc52e820f1c6e240409781f907a2004c676859d02f2150c96b4017841e297415a80d110e6339c64884b504be0202009c0a3000e33d40268008802318c452e924315de07e43e8854300390036051800719ea0084004c0a314ba33c45f780070002026c1b0806b07960e8c6278543001a004c48780110d4a00245ac8c9080132fbc67880a300020e8c00d83cb06c201ac04d8007189e150c0068013121e0044352923511962274004847d19d60a44673940f133d00260028cf107960d84000806b0136028c0038bef0746313c2a1800d0026243c00886a119ea0ae4212800900fe1b2401290b0802333c400886aa8027297439f88bb00aa491c673849b05222a4c20186bc8023006c678869514ba253c4a686f90dee1bec6758291297e339c91a88d1015e232c367889d08d2195c94a400d800a00040518543189e006c1d1809b19e21f445f78695000e33d452e894f129a0ae41b083cb1a6a1db401e94070c6248d45ac91c709ae02bc57788cb19221be437b8ceb0d921b3c096885108d23b3c595865900c6074c012800d056d001e000875d000e0e8c008801310d603aa009c01114ba33c400383a30eba000404d8c4f0a86205c0098d350eda18c405740138eba000400882b906c2028c62788170a86082c060800714ba33c400d83a301361f2403f9229297e48d405783e5119a1a843d088e100261dbc37783910919004600383a30146000404d82b925b60d7ca098bf90182054c1d4914b0936010401440078002026c00892db0402001c00586fb046a054a005cd5d058e3032003c0010136028c00584b71a6a004496d84b50936149c0038bf902a6211c43d88a310f2242c1af87c90d9a0ab413a83ad0862304c4cf8d4a800f000404d80a30016) (ReplayFast.packedGroup 1 0x1013600243ea92db0402000c00580051202525c0a940058012000c005800725b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31605 : (runProg 6 (evenMask 217) (s31605,get4 s31605 0) p31605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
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
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h44 h76 h82 h87 h88 h90 h96 h102 h108 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s31605 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3353,Z7133,(R u1 Z3 1)⟩,⟨(R u15 Z764 15),(R Z4902 u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1763 u102 102),(R Z5466 u87 87),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6112,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3632,Z7636,(R Z188 u76 76)⟩,⟨(R (R Z1072 u81 81) u87 87),(R (R (R Z5027 u38 38) u76 76) u102 102),(R (R Z1072 u81 81) u87 87),(R (R Z1072 u81 81) u87 87)⟩,⟨Z2001,(R (R Z5569 u90 90) u120 120),Z2001,Z2001⟩,⟨(R Z2779 u38 38),Z6456,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z403 u88 88),Z3842,(R (R Z7760 u44 44) u108 108),(R Z403 u88 88)⟩,⟨Z1289,Z5151,Z1289,Z1289⟩,⟨Z2155,(R (R Z5740 u96 96) u120 120),Z2155,Z2155⟩,⟨(R u127 Z3045 127),Z6652,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4766,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1480,(R (R Z5337 u90 90) u120 120),Z1480,Z1480⟩,⟨Z2381,Z5845,Z2381,Z2381⟩,⟨Z3215,Z6853,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3432,(R (R Z7165 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u82 (R Z913 u81 81) 82),(R Z4935 u76 76),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨Z1815,(R (R Z5496 u87 87) u120 120),Z1815,Z1815⟩,⟨(R u113 Z2624 113),Z6164,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3684,Z7667,(R u65 Z237 65)⟩,⟨(R u82 Z1109 82),Z5076,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2038,(R Z5629 u120 120),Z2038,Z2038⟩,⟨(R u24 Z2872 24),Z6496,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z452 65),Z3879,(R (R Z7824 u44 44) u108 108),(R u65 Z452 65)⟩,⟨Z1349,Z5177,Z1349,Z1349⟩,⟨(R Z2186 u108 108),(R (R (R Z5758 u38 38) u102 102) u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3095 u44 44),Z6700,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z694,(R Z4806 u87 87),Z694,Z694⟩,⟨Z1508,(R (R Z5373 u38 38) u102 102),Z1508,Z1508⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5956,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3237 63),Z6923,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3500,Z7382,(R u65 Z70 65)⟩,⟨(R Z967 u81 81),(R (R (R Z4968 u76 76) u90 90) u96 96),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1848,(R Z5522 u90 90),Z1848,Z1848⟩,⟨Z2683,Z6308,Z2683,Z2683⟩⟩,⟨⟨Z287,Z3737,Z7695,Z287⟩,⟨(R u24 Z1188 24),(R (R Z5099 u87 87) u120 120),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R Z2081 u120 120),(R (R Z5675 u38 38) u102 102),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u113 Z2955 113),Z6534,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4380 u90 90) u96 96),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1397,(R (R Z5219 u87 87) u120 120),Z1397,Z1397⟩,⟨Z2295,(R Z5786 u120 120),Z2295,Z2295⟩,⟨Z3124,Z6738,Z3124,Z3124⟩⟩,⟨⟨Z717,(R (R Z4829 u38 38) u102 102),Z717,Z717⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5418 u87 87) u90 90),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2504,(R (R Z6010 u44 44) u108 108),Z2504,Z2504⟩,⟨(R u127 Z3261 127),Z7021,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z139,Z3569,(R (R Z7480 u44 44) u108 108),Z139⟩,⟨Z1005,(R (R Z5005 u76 76) u96 96),Z1005,Z1005⟩,⟨(R Z1892 u38 38),(R Z5544 u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2731 113),Z6412,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z360,Z3774,Z7727,Z360⟩,⟨(R u24 Z1208 24),Z5128,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2122,(R (R Z5714 u96 96) u120 120),Z2122,Z2122⟩,⟨Z2994,Z6588,Z2994,Z2994⟩⟩,⟨⟨Z576,(R Z4661 u120 120),Z576,Z576⟩,⟨Z1414,(R (R (R Z5282 u38 38) u102 102) u120 120),Z1414,Z1414⟩,⟨Z2349,(R (R Z5807 u38 38) u102 102),Z2349,Z2349⟩,⟨Z3184,Z6828,Z3184,Z3184⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4859 u38 38) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5443 u87 87) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2531 113),Z6060,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3296 127),Z7107,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3372,Z7142,(R u1 Z7 1)⟩,⟨(R u15 Z768 15),(R Z4911 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1788,(R (R (R Z5473 u38 38) u87 87) u102 102),Z1788,Z1788⟩,⟨(R u113 Z2575 113),Z6128,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3639,Z7642,(R u1 Z199 1)⟩,⟨(R u24 Z1078 24),(R Z5038 u76 76),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2007,(R Z5583 u90 90),Z2007,Z2007⟩,⟨(R Z2801 u120 120),Z6472,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u1 Z414 1),Z3858,Z7766,(R u1 Z414 1)⟩,⟨Z1295,(R (R Z5157 u38 38) u102 102),Z1295,Z1295⟩,⟨Z2168,(R Z5746 u96 96),Z2168,Z2168⟩,⟨(R u127 Z3056 127),Z6668,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4773 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1495,(R Z5352 u96 96),Z1495,Z1495⟩,⟨Z2390,(R Z5851 u120 120),Z2390,Z2390⟩,⟨Z3220,Z6867,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3439,Z7171,(R u1 Z37 1)⟩,⟨Z922,(R Z4945 u76 76),Z922,Z922⟩,⟨Z1821,(R Z5504 u87 87),Z1821,Z1821⟩,⟨(R u113 Z2635 113),Z6248,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z247,Z3701,Z7672,Z247⟩,⟨(R u82 Z1120 82),Z5081,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2048,(R Z5650 u120 120),Z2048,Z2048⟩,⟨Z2912,Z6508,Z2912,Z2912⟩⟩,⟨⟨Z465,(R Z3992 u87 87),(R (R Z7834 u44 44) u108 108),Z465⟩,⟨Z1370,Z5192,Z1370,Z1370⟩,⟨Z2203,(R Z5765 u120 120),Z2203,Z2203⟩,⟨Z3101,Z6712,Z3101,Z3101⟩⟩,⟨⟨Z703,(R Z4811 u87 87),Z703,Z703⟩,⟨Z1513,(R (R Z5382 u38 38) u102 102),Z1513,Z1513⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5972,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3249 127),Z6975,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3519,(R (R Z7390 u44 44) u108 108),(R u1 Z92 1)⟩,⟨(R u24 Z977 24),(R (R Z4974 u76 76) u90 90),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1856,(R (R Z5529 u90 90) u120 120),Z1856,Z1856⟩,⟨Z2693,Z6320,Z2693,Z2693⟩⟩,⟨⟨(R Z296 u102 102),Z3756,Z7705,(R Z296 u102 102)⟩,⟨(R u24 Z1192 24),(R Z5103 u90 90),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2089,Z5689,Z2089,Z2089⟩,⟨Z2965,Z6546,Z2965,Z2965⟩⟩,⟨⟨(R Z510 u90 90),(R Z4460 u120 120),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1401,(R (R Z5232 u90 90) u120 120),Z1401,Z1401⟩,⟨Z2318,(R (R Z5792 u38 38) u102 102),Z2318,Z2318⟩,⟨(R u127 Z3151 127),(R (R Z6743 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z721,Z4839,Z721,Z721⟩,⟨Z1553,(R (R (R (R Z5422 u38 38) u87 87) u90 90) u102 102),Z1553,Z1553⟩,⟨(R u49 Z2511 49),Z6022,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3265 63),(R (R Z7030 u44 44) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z158,Z3579,Z7571,Z158⟩,⟨Z1016,(R (R Z5010 u76 76) u96 96),Z1016,Z1016⟩,⟨Z1912,(R (R (R Z5552 u38 38) u90 90) u102 102),Z1912,Z1912⟩,⟨(R u113 Z2739 113),Z6422,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u24 Z372 24),Z3800,Z7731,(R u24 Z372 24)⟩,⟨Z1248,Z5136,Z1248,Z1248⟩,⟨Z2133,(R (R (R Z5718 u38 38) u96 96) u102 102),Z2133,Z2133⟩,⟨Z3005,Z6600,Z3005,Z3005⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4737 u76 76) u90 90),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5313 u87 87) u90 90),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2355,(R (R (R Z5811 u38 38) u102 102) u120 120),Z2355,Z2355⟩,⟨Z3196,Z6835,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4871 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5451 u87 87) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2537 113),Z6078,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3319,Z7116,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3378,Z7156,(R u1 Z15 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4920 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1798,(R (R (R Z5477 u38 38) u87 87) u102 102),Z1798,Z1798⟩,⟨(R u49 Z2597 49),Z6136,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3658,Z7649,(R u1 Z212 1)⟩,⟨Z1085,(R (R Z5051 u76 76) u120 120),Z1085,Z1085⟩,⟨Z2024,(R (R (R Z5599 u38 38) u96 96) u102 102),Z2024,Z2024⟩,⟨Z2806,(R (R Z6476 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z434 65),Z3864,Z7779,(R u65 Z434 65)⟩,⟨Z1304,(R (R Z5161 u38 38) u102 102),Z1304,Z1304⟩,⟨Z2172,(R (R Z5750 u96 96) u120 120),Z2172,Z2172⟩,⟨(R u127 Z3063 127),(R (R Z6676 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z669,(R Z4785 u90 90),Z669,Z669⟩,⟨Z1500,(R Z5360 u120 120),Z1500,Z1500⟩,⟨Z2397,(R Z5863 u120 120),Z2397,Z2397⟩,⟨Z3224,(R (R Z6875 u44 44) u108 108),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3456,Z7343,(R u1 Z44 1)⟩,⟨Z937,(R (R (R Z4955 u76 76) u87 87) u96 96),Z937,Z937⟩,⟨Z1828,(R Z5509 u90 90),Z1828,Z1828⟩,⟨Z2664,(R (R Z6274 u44 44) u108 108),Z2664,Z2664⟩⟩,⟨⟨(R Z271 u38 38),Z3710,(R (R Z7680 u44 44) u108 108),(R Z271 u38 38)⟩,⟨(R u24 Z1130 24),(R (R Z5088 u87 87) u90 90),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2061,(R Z5656 u96 96),Z2061,Z2061⟩,⟨(R u49 Z2930 49),(R (R Z6516 u44 44) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z475,(R (R Z4080 u76 76) u96 96),Z7841,Z475⟩,⟨Z1382,(R Z5205 u120 120),Z1382,Z1382⟩,⟨(R Z2214 u44 44),Z5773,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3112,Z6720,Z3112,Z3112⟩⟩,⟨⟨Z708,(R Z4816 u90 90),Z708,Z708⟩,⟨Z1517,(R (R (R Z5387 u38 38) u102 102) u120 120),Z1517,Z1517⟩,⟨(R Z2477 u44 44),Z5984,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3253 127),Z6988,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3536,Z7431,(R u65 Z116 65)⟩,⟨(R u24 Z987 24),(R (R Z4988 u76 76) u120 120),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R Z1865 u108 108),(R (R Z5535 u90 90) u96 96),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2698 u120 120),Z6336,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u15 Z320 15),Z3761,Z7715,(R u15 Z320 15)⟩,⟨(R u24 Z1197 24),(R Z5109 u90 90),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2105,(R Z5705 u120 120),Z2105,Z2105⟩,⟨Z2981,Z6558,Z2981,Z2981⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4520 u38 38) u96 96) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1405,(R Z5258 u96 96),Z1405,Z1405⟩,⟨Z2328,(R (R Z5797 u38 38) u102 102),Z2328,Z2328⟩,⟨(R u127 Z3162 127),(R (R Z6774 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4850 u38 38) u96 96) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5428 u87 87) u90 90) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2521 49),Z6032,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3269 63),(R (R Z7063 u44 44) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z165,Z3596,(R (R Z7583 u44 44) u108 108),Z165⟩,⟨Z1045,(R Z5017 u76 76),Z1045,Z1045⟩,⟨(R Z1920 u102 102),(R (R (R Z5558 u38 38) u90 90) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2750,Z6436,Z2750,Z2750⟩⟩,⟨⟨Z386,Z3816,(R (R Z7749 u44 44) u108 108),Z386⟩,⟨Z1274,(R Z5141 u96 96),Z1274,Z1274⟩,⟨Z2141,(R (R (R (R Z5722 u38 38) u96 96) u102 102) u120 120),Z2141,Z2141⟩,⟨(R Z3015 u90 90),Z6616,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z618,(R (R Z4748 u76 76) u120 120),Z618,Z618⟩,⟨Z1447,(R (R (R Z5318 u38 38) u87 87) u102 102),Z1447,Z1447⟩,⟨Z2364,(R (R (R Z5815 u38 38) u102 102) u120 120),Z2364,Z2364⟩,⟨Z3200,Z6839,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4875 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1734 u38 38),(R (R Z5457 u87 87) u96 96),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2543 49),Z6088,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,(R (R Z7123 u44 44) u108 108),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3413,Z7160,(R u65 Z21 65)⟩,⟨(R u82 Z902 82),(R (R Z4926 u76 76) u96 96),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1810,(R Z5490 u87 87),Z1810,Z1810⟩,⟨(R u49 Z2610 49),(R (R Z6152 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3668,Z7657,(R u65 Z226 65)⟩,⟨(R u24 Z1092 24),(R Z5059 u90 90),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2029,(R Z5614 u120 120),Z2029,Z2029⟩,⟨(R u127 Z2846 127),Z6488,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3874,(R (R Z7808 u44 44) u108 108),(R u65 Z446 65)⟩,⟨(R Z1312 u18 18),(R Z5169 u120 120),(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨Z2182,(R (R Z5754 u38 38) u102 102),Z2182,Z2182⟩,⟨Z3089,(R (R Z6684 u44 44) u108 108),Z3089,Z3089⟩⟩,⟨⟨Z690,(R Z4800 u87 87),Z690,Z690⟩,⟨Z1504,(R Z5366 u96 96),Z1504,Z1504⟩,⟨Z2401,(R Z5872 u120 120),Z2401,Z2401⟩,⟨Z3228,Z6886,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3463,(R (R Z7357 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z952,(R (R (R Z4963 u76 76) u87 87) u120 120),Z952,Z952⟩,⟨Z1837,(R (R Z5518 u90 90) u120 120),Z1837,Z1837⟩,⟨Z2671,Z6292,Z2671,Z2671⟩⟩,⟨⟨Z276,Z3721,Z7690,Z276⟩,⟨(R u24 Z1184 24),(R Z5092 u87 87),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z5661 u96 96),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u113 Z2946 113),Z6526,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z483,Z4152,(R (R Z7847 u44 44) u108 108),Z483⟩,⟨Z1392,(R Z5212 u87 87),Z1392,Z1392⟩,⟨(R Z2236 u108 108),Z5777,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3120 u108 108),Z6728,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z712,(R Z4822 u90 90),Z712,Z712⟩,⟨Z1534,Z5411,Z1534,Z1534⟩,⟨Z2495,Z5992,Z2495,Z2495⟩,⟨(R u127 Z3257 127),Z7006,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3557,(R (R Z7456 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R u82 Z998 82),(R Z5001 u76 76),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z1870 u108 108),(R (R (R Z5539 u90 90) u96 96) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2707 49),Z6346,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3765,(R (R Z7723 u44 44) u108 108),(R u79 Z341 79)⟩,⟨(R u24 Z1201 24),(R Z5116 u96 96),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2112,(R Z5710 u96 96),Z2112,Z2112⟩,⟨Z2987,Z6568,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4611 u38 38) u102 102) u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1410,(R (R Z5265 u96 96) u120 120),Z1410,Z1410⟩,⟨Z2344,(R (R Z5801 u38 38) u102 102),Z2344,Z2344⟩,⟨(R u127 Z3166 127),Z6819,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4855 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u24 Z1621 24),(R (R Z5432 u87 87) u96 96),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u113 Z2526 113),Z6052,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3273 63),Z7095,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z177,Z3616,(R (R Z7623 u44 44) u108 108),Z177⟩,⟨Z1058,(R (R (R Z5022 u38 38) u76 76) u102 102),Z1058,Z1058⟩,⟨Z1978,(R (R Z5563 u90 90) u120 120),Z1978,Z1978⟩,⟨Z2775,Z6450,Z2775,Z2775⟩⟩,⟨⟨Z397,Z3829,Z7755,Z397⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5146 u96 96),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2145,(R Z5730 u96 96),Z2145,Z2145⟩,⟨(R u63 Z3023 63),(R (R Z6634 u44 44) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4757 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1470,(R Z5328 u90 90),Z1470,Z1470⟩,⟨Z2375,Z5833,Z2375,Z2375⟩,⟨Z3209,Z6845,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z759 15),(R Z4895 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1759 u102 102),(R (R (R Z5461 u87 87) u96 96) u120 120),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2549 49),Z6098,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3333,Z7128,Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3355,Z7134,(R u1 Z4 1)⟩,⟨(R u15 Z765 15),(R (R Z4906 u76 76) u87 87),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1765,(R Z5469 u87 87),Z1765,Z1765⟩,⟨(R u113 Z2572 113),Z6120,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3633,(R (R Z7638 u44 44) u108 108),(R Z189 u76 76)⟩,⟨(R Z1074 u81 81),(R (R (R Z5028 u38 38) u76 76) u102 102),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2002,(R Z5571 u90 90),Z2002,Z2002⟩,⟨Z2788,Z6458,Z2788,Z2788⟩⟩,⟨⟨(R Z404 u88 88),Z3847,(R (R Z7761 u44 44) u108 108),(R Z404 u88 88)⟩,⟨Z1291,Z5153,Z1291,Z1291⟩,⟨Z2156,(R Z5741 u96 96),Z2156,Z2156⟩,⟨(R u127 Z3049 127),(R (R Z6654 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4767,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1481,(R Z5339 u90 90),Z1481,Z1481⟩,⟨Z2384,(R Z5847 u120 120),Z2384,Z2384⟩,⟨Z3217,(R (R Z6858 u44 44) u108 108),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3433,(R (R Z7166 u44 44) u108 108),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z4937 u76 76) u87 87),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z1817,(R (R Z5500 u87 87) u120 120),Z1817,Z1817⟩,⟨(R u113 Z2632 113),Z6166,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3686,(R (R Z7668 u44 44) u108 108),(R u65 Z238 65)⟩,⟨Z1110,(R Z5077 u96 96),Z1110,Z1110⟩,⟨Z2039,Z5634,Z2039,Z2039⟩,⟨(R u24 Z2875 24),Z6498,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z455,Z3880,(R (R Z7825 u44 44) u108 108),Z455⟩,⟨Z1364,(R Z5187 u120 120),Z1364,Z1364⟩,⟨Z2187,(R (R Z5759 u38 38) u102 102),Z2187,Z2187⟩,⟨(R Z3096 u44 44),Z6702,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z695,(R Z4807 u87 87),Z695,Z695⟩,⟨Z1510,Z5375,Z1510,Z1510⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5958,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3241 63),(R (R Z6927 u44 44) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3501,Z7387,(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R Z969 u81 81) u87 87),(R (R Z4969 u76 76) u90 90),(R (R Z969 u81 81) u87 87),(R (R Z969 u81 81) u87 87)⟩,⟨Z1850,(R (R (R Z5523 u38 38) u90 90) u102 102),Z1850,Z1850⟩,⟨Z2687,Z6310,Z2687,Z2687⟩⟩,⟨⟨Z290,Z3739,Z7696,Z290⟩,⟨(R u24 Z1189 24),(R Z5100 u87 87),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R (R Z5677 u38 38) u102 102) u120 120),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u113 Z2956 113),Z6536,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4384 u90 90),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1398,(R Z5223 u90 90),Z1398,Z1398⟩,⟨Z2300,(R Z5787 u120 120),Z2300,Z2300⟩,⟨(R u63 Z3127 63),Z6739,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z718,(R Z4835 u120 120),Z718,Z718⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5419 u87 87) u90 90),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R Z2505 u108 108),(R (R Z6012 u44 44) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3262 127),(R (R Z7027 u44 44) u108 108),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨Z141,Z3572,(R (R Z7481 u44 44) u108 108),Z141⟩,⟨(R u82 Z1010 82),(R (R Z5006 u76 76) u96 96),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R Z1894 u38 38),(R Z5547 u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2732 113),Z6414,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3793,Z7728,(R u24 Z365 24)⟩,⟨Z1235,(R (R Z5129 u38 38) u102 102),Z1235,Z1235⟩,⟨Z2125,(R Z5715 u96 96),Z2125,Z2125⟩,⟨Z2997,Z6590,Z2997,Z2997⟩⟩,⟨⟨Z579,(R Z4712 u120 120),Z579,Z579⟩,⟨Z1415,(R (R Z5283 u38 38) u102 102),Z1415,Z1415⟩,⟨Z2351,(R (R (R Z5808 u38 38) u102 102) u120 120),Z2351,Z2351⟩,⟨Z3188,Z6829,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z747 79),(R Z4865 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5447 u87 87),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2532 113),Z6062,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7111,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3373,Z7144,(R u1 Z8 1)⟩,⟨(R u79 Z786 79),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1789,(R (R (R Z5474 u38 38) u87 87) u102 102),Z1789,Z1789⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6130,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3641,Z7643,(R u1 Z200 1)⟩,⟨(R u24 Z1079 24),(R (R Z5039 u76 76) u120 120),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2009,(R (R Z5584 u90 90) u120 120),Z2009,Z2009⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z6473 u44 44) u108 108),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z415 1),Z3860,Z7767,(R u1 Z415 1)⟩,⟨Z1298,(R (R Z5158 u38 38) u102 102),Z1298,Z1298⟩,⟨Z2169,(R (R Z5747 u96 96) u120 120),Z2169,Z2169⟩,⟨(R u127 Z3057 127),Z6670,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4777,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1496,Z5353,Z1496,Z1496⟩,⟨Z2393,Z5852,Z2393,Z2393⟩,⟨Z3221,Z6868,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3451,Z7332,(R u1 Z39 1)⟩,⟨Z934,(R (R Z4949 u76 76) u120 120),Z934,Z934⟩,⟨Z1822,(R (R Z5506 u87 87) u120 120),Z1822,Z1822⟩,⟨(R u113 Z2636 113),Z6252,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z268,Z3703,(R (R Z7673 u44 44) u108 108),Z268⟩,⟨(R u82 Z1121 82),Z5084,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2049,(R Z5651 u120 120),Z2049,Z2049⟩,⟨(R u49 Z2920 49),Z6510,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z470,(R Z4008 u96 96),(R (R Z7835 u44 44) u108 108),Z470⟩,⟨Z1371,(R Z5197 u96 96),Z1371,Z1371⟩,⟨Z2204,Z5770,Z2204,Z2204⟩,⟨Z3106,Z6715,Z3106,Z3106⟩⟩,⟨⟨Z704,(R Z4812 u87 87),Z704,Z704⟩,⟨Z1514,(R (R Z5383 u38 38) u102 102),Z1514,Z1514⟩,⟨Z2454,Z5978,Z2454,Z2454⟩,⟨(R u127 Z3250 127),(R (R Z6977 u44 44) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3521,(R (R Z7391 u44 44) u108 108),(R u1 Z100 1)⟩,⟨Z978,(R (R (R Z4976 u76 76) u90 90) u120 120),Z978,Z978⟩,⟨Z1857,(R Z5531 u90 90),Z1857,Z1857⟩,⟨(R Z2694 u120 120),Z6326,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R Z298 u102 102),Z3758,(R (R Z7707 u44 44) u108 108),(R Z298 u102 102)⟩,⟨(R u24 Z1193 24),(R (R Z5104 u90 90) u96 96),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2095,(R Z5699 u120 120),Z2095,Z2095⟩,⟨Z2977,Z6548,Z2977,Z2977⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4516 u96 96),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1402,(R Z5236 u96 96),Z1402,Z1402⟩,⟨Z2319,(R (R (R Z5793 u38 38) u102 102) u120 120),Z2319,Z2319⟩,⟨(R u127 Z3152 127),Z6745,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z722,(R (R Z4840 u38 38) u102 102),Z722,Z722⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5423 u87 87) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2513 49),Z6026,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u63 Z3266 63),Z7057,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z159,Z3585,(R (R Z7573 u44 44) u108 108),Z159⟩,⟨(R Z1021 u88 88),(R (R Z5011 u76 76) u96 96),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z1913,(R (R (R Z5554 u38 38) u90 90) u102 102),Z1913,Z1913⟩,⟨(R u113 Z2743 113),Z6428,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z375,Z3810,Z7734,Z375⟩,⟨Z1259,Z5137,Z1259,Z1259⟩,⟨Z2134,(R (R (R Z5719 u38 38) u96 96) u102 102),Z2134,Z2134⟩,⟨Z3008,Z6608,Z3008,Z3008⟩⟩,⟨⟨(R Z589 u44 44),(R Z4738 u76 76),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5314 u87 87),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2358,(R (R Z5812 u38 38) u102 102),Z2358,Z2358⟩,⟨Z3197,Z6836,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4872 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5453 u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6080,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3320,Z7117,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3380,Z7157,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4922 u76 76) u87 87),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1799,(R (R (R (R Z5478 u38 38) u87 87) u102 102) u120 120),Z1799,Z1799⟩,⟨(R u49 Z2598 49),Z6140,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3661,Z7651,(R u1 Z213 1)⟩,⟨Z1086,(R (R Z5054 u76 76) u120 120),Z1086,Z1086⟩,⟨Z2025,(R (R Z5605 u96 96) u120 120),Z2025,Z2025⟩,⟨(R u63 Z2808 63),Z6480,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3866,(R (R Z7788 u44 44) u108 108),(R u65 Z437 65)⟩,⟨Z1307,(R (R (R Z5162 u38 38) u102 102) u120 120),Z1307,Z1307⟩,⟨Z2179,(R (R Z5751 u96 96) u120 120),Z2179,Z2179⟩,⟨Z3071,(R (R Z6678 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z671,(R Z4788 u96 96),Z671,Z671⟩,⟨Z1501,Z5361,Z1501,Z1501⟩,⟨(R Z2398 u102 102),(R Z5867 u120 120),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3225,(R (R Z6876 u44 44) u108 108),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3458,(R (R Z7348 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z940,(R (R Z4956 u76 76) u87 87),Z940,Z940⟩,⟨Z1830,(R (R Z5510 u90 90) u96 96),Z1830,Z1830⟩,⟨Z2665,(R (R Z6276 u44 44) u108 108),Z2665,Z2665⟩⟩,⟨⟨(R Z272 u38 38),Z3716,(R (R Z7681 u44 44) u108 108),(R Z272 u38 38)⟩,⟨(R u24 Z1132 24),(R Z5089 u87 87),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2063,(R Z5658 u96 96),Z2063,Z2063⟩,⟨(R u49 Z2932 49),Z6518,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z478,(R (R Z4112 u76 76) u120 120),Z7842,Z478⟩,⟨Z1388,(R Z5209 u87 87),Z1388,Z1388⟩,⟨Z2229,Z5774,Z2229,Z2229⟩,⟨Z3115,Z6722,Z3115,Z3115⟩⟩,⟨⟨Z709,(R (R (R Z4817 u38 38) u90 90) u102 102),Z709,Z709⟩,⟨Z1518,(R (R Z5388 u38 38) u102 102),Z1518,Z1518⟩,⟨Z2478,Z5986,Z2478,Z2478⟩,⟨(R u127 Z3254 127),Z6994,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3546,Z7434,(R u65 Z117 65)⟩,⟨(R u24 Z988 24),(R Z4989 u76 76),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R Z1866 u108 108),(R (R Z5536 u90 90) u96 96),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2699 u120 120),Z6338,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u79 Z328 79),Z3762,Z7716,(R u79 Z328 79)⟩,⟨(R u24 Z1198 24),(R Z5111 u90 90),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2107,(R Z5706 u120 120),Z2107,Z2107⟩,⟨Z2983,Z6562,Z2983,Z2983⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4544 u96 96) u120 120),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1406,(R (R (R Z5259 u38 38) u96 96) u102 102),Z1406,Z1406⟩,⟨Z2339,(R (R Z5798 u38 38) u102 102),Z2339,Z2339⟩,⟨(R u127 Z3163 127),Z6782,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4852 u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5429 u87 87) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2522 49),Z6040,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3270 63),Z7067,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z167,Z3613,Z7584,Z167⟩,⟨Z1046,(R (R Z5018 u76 76) u120 120),Z1046,Z1046⟩,⟨(R Z1922 u102 102),(R Z5559 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2753,Z6438,Z2753,Z2753⟩⟩,⟨⟨Z390,Z3817,Z7751,Z390⟩,⟨Z1277,(R Z5143 u96 96),Z1277,Z1277⟩,⟨Z2142,(R (R (R Z5723 u38 38) u96 96) u102 102),Z2142,Z2142⟩,⟨(R Z3016 u90 90),Z6624,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4749 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1452,(R Z5320 u87 87),Z1452,Z1452⟩,⟨Z2367,(R (R Z5816 u38 38) u102 102),Z2367,Z2367⟩,⟨Z3201,Z6841,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z755 79),Z4881,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1735 u38 38),(R (R Z5458 u87 87) u96 96),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2544 49),Z6090,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,Z7124,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3417,Z7162,(R u65 Z24 65)⟩,⟨(R u82 Z903 82),(R Z4927 u76 76),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1812,(R (R Z5491 u87 87) u120 120),Z1812,Z1812⟩,⟨(R u113 Z2621 113),Z6156,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3670,Z7659,(R u65 Z227 65)⟩,⟨Z1096,(R Z5062 u96 96),Z1096,Z1096⟩,⟨Z2030,(R (R Z5620 u38 38) u102 102),Z2030,Z2030⟩,⟨(R u127 Z2849 127),Z6490,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3875,(R (R Z7809 u44 44) u108 108),(R u65 Z447 65)⟩,⟨(R Z1314 u18 18),Z5174,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R Z2183 u108 108),(R (R Z5755 u38 38) u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3092 u44 44),(R (R Z6686 u44 44) u108 108),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z691,(R (R Z4802 u87 87) u96 96),Z691,Z691⟩,⟨Z1505,(R (R Z5370 u96 96) u120 120),Z1505,Z1505⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5934 u44 44) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3229,(R (R Z6896 u44 44) u108 108),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3465,Z7361,(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z964 u81 81) u87 87),(R (R Z4964 u76 76) u87 87),(R (R Z964 u81 81) u87 87),(R (R Z964 u81 81) u87 87)⟩,⟨(R Z1843 u44 44),(R Z5519 u90 90),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2673,Z6300,Z2673,Z2673⟩⟩,⟨⟨Z281,Z3722,(R (R Z7692 u44 44) u108 108),Z281⟩,⟨(R u24 Z1185 24),(R (R (R Z5093 u38 38) u87 87) u102 102),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R Z2078 u102 102),(R Z5662 u96 96),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u113 Z2947 113),Z6528,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z484,(R (R Z4328 u87 87) u96 96),(R (R Z7848 u44 44) u108 108),Z484⟩,⟨Z1393,(R (R (R Z5213 u38 38) u87 87) u102 102),Z1393,Z1393⟩,⟨(R Z2238 u108 108),(R Z5780 u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3121 u108 108),Z6729,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z714,(R (R Z4823 u90 90) u120 120),Z714,Z714⟩,⟨Z1535,(R Z5415 u120 120),Z1535,Z1535⟩,⟨(R Z2501 u108 108),Z5994,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3258 127),Z7007,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3559,Z7464,(R u65 Z128 65)⟩,⟨(R u82 Z999 82),(R (R Z5002 u76 76) u96 96),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1871,(R (R Z5540 u90 90) u96 96),Z1871,Z1871⟩,⟨(R u49 Z2717 49),Z6348,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3769,(R (R Z7724 u44 44) u108 108),(R u79 Z344 79)⟩,⟨(R u24 Z1202 24),(R (R Z5118 u38 38) u102 102),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2113,(R Z5711 u96 96),Z2113,Z2113⟩,⟨Z2989,Z6572,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4612 u38 38) u102 102) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1411,(R Z5266 u96 96),Z1411,Z1411⟩,⟨Z2345,(R (R Z5802 u38 38) u102 102),Z2345,Z2345⟩,⟨Z3175,Z6822,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4856 u96 96) u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1629,(R Z5433 u87 87),Z1629,Z1629⟩,⟨(R u113 Z2527 113),Z6054,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3274 63),Z7096,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z179,Z3618,(R (R Z7624 u44 44) u108 108),Z179⟩,⟨Z1059,(R (R (R Z5024 u38 38) u76 76) u102 102),Z1059,Z1059⟩,⟨Z1984,(R Z5566 u90 90),Z1984,Z1984⟩,⟨(R Z2776 u38 38),Z6451,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z400 u88 88),Z3830,Z7756,(R Z400 u88 88)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5147 u96 96),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2146,(R (R Z5735 u96 96) u120 120),Z2146,Z2146⟩,⟨(R u63 Z3024 63),(R (R Z6636 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4759 u38 38) u102 102),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1471,(R (R Z5329 u90 90) u96 96),Z1471,Z1471⟩,⟨Z2377,(R Z5835 u120 120),Z2377,Z2377⟩,⟨Z3211,Z6847,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z761 15),(R Z4898 u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1760 u102 102),(R (R Z5462 u87 87) u96 96),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2568 113),Z6100,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3341,Z7130,Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3357,Z7136,(R u1 Z5 1)⟩,⟨(R u15 Z766 15),(R Z4909 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1770,(R (R Z5470 u87 87) u120 120),Z1770,Z1770⟩,⟨(R u113 Z2573 113),Z6122,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3635,Z7640,(R Z191 u76 76)⟩,⟨(R (R Z1075 u81 81) u87 87),(R Z5032 u76 76),(R (R Z1075 u81 81) u87 87),(R (R Z1075 u81 81) u87 87)⟩,⟨Z2004,(R (R Z5574 u90 90) u120 120),Z2004,Z2004⟩,⟨Z2797,Z6464,Z2797,Z2797⟩⟩,⟨⟨(R Z405 u88 88),Z3848,(R (R Z7762 u44 44) u108 108),(R Z405 u88 88)⟩,⟨Z1292,(R Z5154 u120 120),Z1292,Z1292⟩,⟨(R Z2159 u44 44),(R (R Z5744 u96 96) u120 120),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3050 127),(R (R Z6656 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4769 u87 87),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1492,(R Z5341 u96 96),Z1492,Z1492⟩,⟨Z2386,Z5848,Z2386,Z2386⟩,⟨Z3218,(R (R Z6864 u44 44) u108 108),Z3218,Z3218⟩⟩⟩,⟨⟨⟨Z35,Z3434,Z7169,Z35⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R Z4941 u76 76) u96 96),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨Z1818,(R Z5502 u87 87),Z1818,Z1818⟩,⟨(R u113 Z2633 113),Z6168,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3690,Z7670,(R u65 Z239 65)⟩,⟨Z1112,Z5078,Z1112,Z1112⟩,⟨Z2040,(R Z5640 u120 120),Z2040,Z2040⟩,⟨(R u24 Z2878 24),Z6500,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z459,Z3881,(R (R Z7826 u44 44) u108 108),Z459⟩,⟨Z1366,(R Z5190 u120 120),Z1366,Z1366⟩,⟨(R Z2188 u108 108),(R (R Z5760 u38 38) u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3097 u44 44),Z6706,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z697,(R Z4809 u87 87),Z697,Z697⟩,⟨Z1511,(R Z5379 u120 120),Z1511,Z1511⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5960,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3247 63),Z6937,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z88,Z3505,(R (R Z7388 u44 44) u108 108),Z88⟩,⟨Z970,(R (R Z4972 u76 76) u90 90),Z970,Z970⟩,⟨Z1851,(R Z5525 u90 90),Z1851,Z1851⟩,⟨Z2688,Z6312,Z2688,Z2688⟩⟩,⟨⟨Z294,Z3741,(R (R Z7700 u44 44) u108 108),Z294⟩,⟨(R u24 Z1190 24),(R Z5101 u87 87),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2083,(R (R Z5678 u38 38) u102 102),Z2083,Z2083⟩,⟨(R u113 Z2958 113),Z6538,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4412 u90 90) u120 120),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1399,(R (R Z5224 u90 90) u96 96),Z1399,Z1399⟩,⟨Z2301,Z5788,Z2301,Z2301⟩,⟨(R u63 Z3128 63),Z6741,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z719,Z4836,Z719,Z719⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R (R Z5420 u87 87) u90 90) u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2509 49),Z6016,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3263 127),(R (R Z7028 u44 44) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z150,Z3575,(R (R Z7482 u44 44) u108 108),Z150⟩,⟨(R u82 Z1011 82),(R (R Z5008 u76 76) u96 96),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R Z1896 u38 38),(R (R Z5548 u90 90) u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2733 113),Z6416,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z366,Z3794,Z7729,Z366⟩,⟨Z1236,Z5134,Z1236,Z1236⟩,⟨Z2130,(R Z5716 u96 96),Z2130,Z2130⟩,⟨Z3002,Z6594,Z3002,Z3002⟩⟩,⟨⟨Z586,(R Z4733 u76 76),Z586,Z586⟩,⟨Z1429,(R Z5295 u120 120),Z1429,Z1429⟩,⟨Z2352,(R (R Z5809 u38 38) u102 102),Z2352,Z2352⟩,⟨Z3194,Z6832,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4868 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5449 u87 87),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2534 113),Z6064,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,(R (R Z7113 u44 44) u108 108),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3375,(R (R Z7153 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u79 Z788 79),(R Z4917 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1796,(R (R (R Z5475 u38 38) u87 87) u102 102),Z1796,Z1796⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6132,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3642,Z7645,(R u1 Z201 1)⟩,⟨(R u24 Z1080 24),(R (R Z5044 u76 76) u120 120),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2010,(R (R Z5585 u90 90) u120 120),Z2010,Z2010⟩,⟨(R (R Z2803 u102 102) u120 120),(R (R Z6474 u44 44) u108 108),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z424 1),Z3861,Z7768,(R u1 Z424 1)⟩,⟨Z1300,(R (R Z5159 u38 38) u102 102),Z1300,Z1300⟩,⟨Z2170,(R Z5748 u96 96),Z2170,Z2170⟩,⟨(R u127 Z3061 127),Z6672,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4781 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1497,(R (R Z5354 u38 38) u102 102),Z1497,Z1497⟩,⟨(R Z2395 u102 102),Z5853,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3222,(R (R Z6869 u44 44) u108 108),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3452,(R (R Z7338 u44 44) u108 108),(R u1 Z40 1)⟩,⟨Z935,(R (R (R Z4952 u76 76) u87 87) u90 90),Z935,Z935⟩,⟨Z1824,(R (R Z5507 u87 87) u120 120),Z1824,Z1824⟩,⟨Z2645,Z6256,Z2645,Z2645⟩⟩,⟨⟨(R Z269 u38 38),Z3704,(R (R Z7678 u44 44) u108 108),(R Z269 u38 38)⟩,⟨Z1122,Z5086,Z1122,Z1122⟩,⟨Z2050,(R Z5653 u96 96),Z2050,Z2050⟩,⟨(R u49 Z2921 49),Z6512,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z471,(R Z4040 u120 120),(R (R Z7836 u44 44) u108 108),Z471⟩,⟨Z1375,Z5198,Z1375,Z1375⟩,⟨(R Z2211 u44 44),(R Z5771 u120 120),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3108,Z6716,Z3108,Z3108⟩⟩,⟨⟨Z705,(R Z4813 u90 90),Z705,Z705⟩,⟨Z1515,(R (R Z5385 u38 38) u102 102),Z1515,Z1515⟩,⟨(R Z2475 u44 44),Z5980,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3251 127),Z6985,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3524,Z7423,(R u1 Z104 1)⟩,⟨Z979,(R (R Z4977 u76 76) u90 90),Z979,Z979⟩,⟨Z1860,(R (R Z5532 u90 90) u96 96),Z1860,Z1860⟩,⟨(R Z2695 u120 120),(R (R Z6330 u44 44) u108 108),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u15 Z308 15),Z3759,Z7708,(R u15 Z308 15)⟩,⟨(R u24 Z1195 24),(R (R (R Z5106 u38 38) u90 90) u102 102),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2096,(R Z5702 u120 120),Z2096,Z2096⟩,⟨Z2978,(R (R Z6552 u44 44) u108 108),Z2978,Z2978⟩⟩,⟨⟨Z512,(R (R (R Z4517 u38 38) u96 96) u102 102),Z512,Z512⟩,⟨Z1403,Z5245,Z1403,Z1403⟩,⟨Z2326,(R (R Z5794 u38 38) u102 102),Z2326,Z2326⟩,⟨(R u127 Z3153 127),Z6747,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z723,(R Z4846 u120 120),Z723,Z723⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5424 u87 87) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2515 49),Z6028,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3267 63),Z7058,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z163,Z3589,Z7577,Z163⟩,⟨Z1023,(R (R (R Z5012 u38 38) u76 76) u102 102),Z1023,Z1023⟩,⟨(R Z1918 u102 102),(R (R (R Z5555 u38 38) u90 90) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2744 113),(R (R Z6430 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z380,Z3811,(R (R Z7736 u44 44) u108 108),Z380⟩,⟨Z1260,(R Z5138 u96 96),Z1260,Z1260⟩,⟨Z2135,(R (R (R Z5720 u38 38) u96 96) u102 102),Z2135,Z2135⟩,⟨(R Z3013 u90 90),(R (R Z6610 u44 44) u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4740 u76 76) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5315 u87 87),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2360,(R (R Z5813 u38 38) u102 102),Z2360,Z2360⟩,⟨Z3198,Z6837,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4873 u38 38) u102 102) u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1712,(R (R Z5454 u87 87) u96 96),Z1712,Z1712⟩,⟨Z2541,(R (R Z6082 u44 44) u108 108),Z2541,Z2541⟩,⟨Z3321,Z7118,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3395,(R (R Z7158 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4923 u76 76) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1800,(R (R (R Z5479 u38 38) u87 87) u102 102),Z1800,Z1800⟩,⟨(R u49 Z2607 49),Z6148,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3665,Z7653,(R u65 Z221 65)⟩,⟨(R u24 Z1090 24),(R (R Z5055 u76 76) u120 120),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2027,(R Z5606 u96 96),Z2027,Z2027⟩,⟨(R u63 Z2815 63),Z6482,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3868,(R (R Z7789 u44 44) u108 108),(R u65 Z440 65)⟩,⟨(R Z1309 u18 18),(R (R Z5163 u38 38) u102 102),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2180,(R Z5752 u96 96),Z2180,Z2180⟩,⟨Z3082,(R (R Z6680 u44 44) u108 108),Z3082,Z3082⟩⟩,⟨⟨Z688,(R Z4796 u120 120),Z688,Z688⟩,⟨Z1502,(R Z5363 u96 96),Z1502,Z1502⟩,⟨(R Z2399 u102 102),(R Z5869 u120 120),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3226,(R (R Z6877 u44 44) u108 108),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3460,Z7349,(R u82 (R u65 Z64 65) 82)⟩,⟨Z941,(R (R (R (R Z4957 u38 38) u76 76) u87 87) u102 102),Z941,Z941⟩,⟨Z1831,(R Z5514 u90 90),Z1831,Z1831⟩,⟨Z2668,Z6280,Z2668,Z2668⟩⟩,⟨⟨(R Z273 u38 38),Z3718,Z7684,(R Z273 u38 38)⟩,⟨(R u24 Z1135 24),(R Z5090 u87 87),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2065,(R Z5659 u96 96),Z2065,Z2065⟩,⟨(R u113 Z2940 113),Z6520,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z480,(R Z4116 u76 76),(R (R Z7845 u44 44) u108 108),Z480⟩,⟨Z1389,(R Z5210 u87 87),Z1389,Z1389⟩,⟨Z2230,Z5775,Z2230,Z2230⟩,⟨(R Z3118 u108 108),Z6724,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z710,(R Z4819 u90 90),Z710,Z710⟩,⟨Z1519,(R (R Z5389 u38 38) u102 102),Z1519,Z1519⟩,⟨(R Z2479 u44 44),Z5988,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3255 127),(R (R Z6996 u44 44) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3547,(R (R Z7439 u44 44) u108 108),(R u65 Z118 65)⟩,⟨(R u24 Z989 24),(R (R Z4991 u76 76) u96 96),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R Z1868 u108 108),(R (R Z5537 u90 90) u96 96),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2700,Z6342,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z331 79),Z3763,Z7717,(R u79 Z331 79)⟩,⟨(R u24 Z1199 24),(R (R Z5112 u90 90) u120 120),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2108,Z5707,Z2108,Z2108⟩,⟨Z2984,Z6564,Z2984,Z2984⟩⟩,⟨⟨(R u15 Z531 15),(R Z4548 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1407,(R Z5261 u96 96),Z1407,Z1407⟩,⟨Z2342,(R (R (R Z5799 u38 38) u102 102) u120 120),Z2342,Z2342⟩,⟨(R u127 Z3164 127),(R (R Z6788 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4853 u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5430 u87 87) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2524 49),Z6042,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3271 63),Z7071,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z173,Z3614,Z7587,Z173⟩,⟨Z1048,(R Z5019 u76 76),Z1048,Z1048⟩,⟨Z1923,(R Z5560 u90 90),Z1923,Z1923⟩,⟨Z2768,Z6444,Z2768,Z2768⟩⟩,⟨⟨Z392,Z3823,Z7752,Z392⟩,⟨Z1280,(R Z5144 u96 96),Z1280,Z1280⟩,⟨Z2143,(R (R (R Z5724 u38 38) u96 96) u102 102),Z2143,Z2143⟩,⟨(R Z3017 u90 90),Z6628,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4753 u87 87),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1465,(R (R Z5324 u87 87) u120 120),Z1465,Z1465⟩,⟨(R Z2373 u38 38),Z5819,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3203,Z6842,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z757 79),(R Z4886 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1736,(R (R Z5459 u87 87) u96 96),Z1736,Z1736⟩,⟨(R u49 Z2546 49),Z6094,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3326,Z7125,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3418,(R (R Z7163 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R (R Z4928 u38 38) u76 76) u102 102),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨Z1813,(R Z5492 u87 87),Z1813,Z1813⟩,⟨(R u113 Z2622 113),Z6158,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3680,Z7660,(R u65 Z232 65)⟩,⟨(R u82 Z1107 82),(R Z5070 u120 120),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2035,(R (R (R Z5622 u38 38) u102 102) u120 120),Z2035,Z2035⟩,⟨(R (R Z2855 u87 87) u120 120),Z6492,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z449 65),Z3876,(R (R Z7811 u44 44) u108 108),(R u65 Z449 65)⟩,⟨Z1341,(R Z5175 u120 120),Z1341,Z1341⟩,⟨(R Z2184 u108 108),(R (R Z5756 u38 38) u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3093,(R (R Z6688 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨Z692,(R Z4803 u87 87),Z692,Z692⟩,⟨Z1506,(R Z5371 u96 96),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5935 u44 44) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3232 63),Z6898,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3467,(R (R Z7365 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R (R Z965 u81 81) u87 87),(R (R Z4965 u76 76) u87 87),(R (R Z965 u81 81) u87 87),(R (R Z965 u81 81) u87 87)⟩,⟨Z1845,(R Z5520 u90 90),Z1845,Z1845⟩,⟨Z2681,Z6304,Z2681,Z2681⟩⟩,⟨⟨Z284,Z3724,Z7693,Z284⟩,⟨(R u24 Z1186 24),(R Z5095 u87 87),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R (R Z2079 u102 102) u120 120),Z5671,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u113 Z2952 113),Z6530,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z492,(R (R (R Z4336 u38 38) u87 87) u102 102),Z7851,Z492⟩,⟨Z1394,(R Z5215 u87 87),Z1394,Z1394⟩,⟨(R Z2240 u108 108),(R Z5783 u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3122 u108 108),Z6736,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z715,(R Z4825 u90 90),Z715,Z715⟩,⟨Z1536,(R Z5416 u120 120),Z1536,Z1536⟩,⟨(R Z2502 u108 108),Z6000,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3259 127),(R (R Z7017 u44 44) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3563,Z7473,(R u65 Z129 65)⟩,⟨(R u82 Z1000 82),(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1885,(R (R Z5541 u90 90) u96 96),Z1885,Z1885⟩,⟨(R u49 Z2719 49),Z6408,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3771,(R (R Z7725 u44 44) u108 108),(R Z349 u87 87)⟩,⟨(R u24 Z1203 24),(R Z5124 u120 120),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2115,(R Z5712 u96 96),Z2115,Z2115⟩,⟨Z2990,(R (R Z6582 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4617 u38 38) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1412,(R Z5267 u96 96),Z1412,Z1412⟩,⟨Z2347,(R (R (R Z5804 u38 38) u102 102) u120 120),Z2347,Z2347⟩,⟨Z3177,(R (R Z6824 u44 44) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z744 79),(R Z4857 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5434 u38 38) u87 87) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2528 113),Z6056,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3291 127),Z7100,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z180,Z3619,Z7633,Z180⟩,⟨(R (R Z1070 u81 81) u87 87),(R (R (R Z5025 u38 38) u76 76) u102 102),(R (R Z1070 u81 81) u87 87),(R (R Z1070 u81 81) u87 87)⟩,⟨Z1989,(R Z5567 u90 90),Z1989,Z1989⟩,⟨(R Z2777 u38 38),Z6452,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z401,Z3831,Z7758,Z401⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5148 u38 38) u102 102),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2153,(R Z5736 u96 96),Z2153,Z2153⟩,⟨(R u63 Z3025 63),Z6640,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4761,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1478,(R Z5330 u90 90),Z1478,Z1478⟩,⟨Z2378,(R Z5836 u120 120),Z2378,Z2378⟩,⟨Z3213,Z6849,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z762 15),Z4899,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1761 u102 102),(R (R Z5463 u87 87) u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2569 113),Z6108,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3351,Z7131,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3359,(R (R Z7140 u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R u15 Z767 15),(R (R Z4910 u76 76) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1783,(R Z5471 u87 87),Z1783,Z1783⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6126,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩⟩,⟨⟨Z194,Z3637,Z7641,Z194⟩,⟨Z1076,(R (R Z5033 u76 76) u120 120),Z1076,Z1076⟩,⟨Z2006,(R (R Z5581 u90 90) u120 120),Z2006,Z2006⟩,⟨(R (R Z2800 u102 102) u120 120),Z6466,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z406,Z3854,Z7765,Z406⟩,⟨Z1294,Z5156,Z1294,Z1294⟩,⟨Z2167,(R Z5745 u96 96),Z2167,Z2167⟩,⟨(R u127 Z3051 127),Z6660,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4770 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1494,(R Z5349 u120 120),Z1494,Z1494⟩,⟨Z2387,(R Z5850 u120 120),Z2387,Z2387⟩,⟨Z3219,Z6866,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3437,Z7170,(R u1 Z36 1)⟩,⟨Z917,(R (R (R Z4943 u38 38) u76 76) u102 102),Z917,Z917⟩,⟨Z1819,(R (R Z5503 u87 87) u120 120),Z1819,Z1819⟩,⟨(R u113 Z2634 113),Z6244,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z244,Z3697,Z7671,Z244⟩,⟨(R u82 Z1119 82),(R (R Z5079 u38 38) u102 102),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2047,(R Z5647 u120 120),Z2047,Z2047⟩,⟨Z2880,Z6504,Z2880,Z2880⟩⟩,⟨⟨Z462,Z3885,(R (R Z7833 u44 44) u108 108),Z462⟩,⟨Z1369,(R Z5191 u120 120),Z1369,Z1369⟩,⟨Z2189,Z5762,Z2189,Z2189⟩,⟨Z3099,Z6710,Z3099,Z3099⟩⟩,⟨⟨Z702,(R (R Z4810 u87 87) u120 120),Z702,Z702⟩,⟨Z1512,Z5381,Z1512,Z1512⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5970,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),Z6971,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3517,(R (R Z7389 u44 44) u108 108),(R u1 Z91 1)⟩,⟨(R u24 Z976 24),(R (R Z4973 u76 76) u90 90),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1854,(R Z5528 u90 90),Z1854,Z1854⟩,⟨Z2689,Z6314,Z2689,Z2689⟩⟩,⟨⟨(R Z295 u102 102),Z3746,Z7701,(R Z295 u102 102)⟩,⟨(R u24 Z1191 24),(R Z5102 u90 90),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2084,(R (R Z5679 u38 38) u102 102),Z2084,Z2084⟩,⟨Z2961,Z6540,Z2961,Z2961⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4419 u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1400,(R Z5225 u90 90),Z1400,Z1400⟩,⟨Z2312,(R (R Z5791 u38 38) u102 102),Z2312,Z2312⟩,⟨(R u63 Z3140 63),Z6742,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z720,(R Z4838 u96 96),Z720,Z720⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z5421 u87 87) u90 90),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2510 49),Z6018,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3264,(R (R Z7029 u44 44) u108 108),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z156,Z3578,Z7567,Z156⟩,⟨(R u82 Z1012 82),(R (R (R Z5009 u76 76) u96 96) u120 120),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1911,(R Z5550 u90 90),Z1911,Z1911⟩,⟨(R u113 Z2738 113),Z6420,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3799,Z7730,(R u24 Z369 24)⟩,⟨Z1239,(R Z5135 u120 120),Z1239,Z1239⟩,⟨Z2131,(R (R (R Z5717 u38 38) u96 96) u102 102),Z2131,Z2131⟩,⟨Z3003,Z6596,Z3003,Z3003⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4736 u76 76) u87 87),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5307 u120 120),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2354,(R (R Z5810 u38 38) u102 102),Z2354,Z2354⟩,⟨Z3195,(R (R Z6834 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4869 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5450 u87 87),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2535 113),Z6066,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3318,Z7115,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3376,Z7155,(R u1 Z12 1)⟩,⟨(R u79 Z793 79),(R (R Z4918 u76 76) u120 120),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1797,(R (R (R Z5476 u38 38) u87 87) u102 102),Z1797,Z1797⟩,⟨Z2594,Z6134,Z2594,Z2594⟩⟩,⟨⟨(R u1 Z206 1),Z3651,(R (R Z7647 u44 44) u108 108),(R u1 Z206 1)⟩,⟨Z1084,(R (R Z5048 u76 76) u120 120),Z1084,Z1084⟩,⟨Z2016,(R Z5598 u96 96),Z2016,Z2016⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R Z6475 u44 44) u108 108),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z426 1),Z3863,(R (R Z7777 u44 44) u108 108),(R u1 Z426 1)⟩,⟨Z1301,(R (R Z5160 u38 38) u102 102),Z1301,Z1301⟩,⟨Z2171,(R Z5749 u96 96),Z2171,Z2171⟩,⟨(R u127 Z3062 127),(R (R Z6674 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4784 u87 87),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1499,Z5356,Z1499,Z1499⟩,⟨(R Z2396 u102 102),(R Z5857 u120 120),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3223,Z6873,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3454,Z7340,(R u1 Z42 1)⟩,⟨Z936,(R (R Z4953 u76 76) u87 87),Z936,Z936⟩,⟨Z1825,(R Z5508 u87 87),Z1825,Z1825⟩,⟨Z2647,Z6264,Z2647,Z2647⟩⟩,⟨⟨(R Z270 u38 38),Z3706,(R (R Z7679 u44 44) u108 108),(R Z270 u38 38)⟩,⟨(R Z1126 u88 88),Z5087,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R Z2053 u38 38),(R (R (R Z5654 u38 38) u96 96) u102 102),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u49 Z2929 49),(R (R Z6514 u44 44) u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z472,(R (R Z4068 u76 76) u90 90),Z7839,Z472⟩,⟨Z1377,(R (R Z5199 u38 38) u102 102),Z1377,Z1377⟩,⟨(R Z2212 u44 44),Z5772,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3110,Z6719,Z3110,Z3110⟩⟩,⟨⟨Z706,(R (R Z4815 u90 90) u96 96),Z706,Z706⟩,⟨Z1516,(R (R Z5386 u38 38) u102 102),Z1516,Z1516⟩,⟨(R Z2476 u44 44),Z5982,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3252 127),(R (R Z6987 u44 44) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3525,(R (R Z7429 u44 44) u108 108),(R u65 Z115 65)⟩,⟨Z980,(R (R Z4980 u76 76) u96 96),Z980,Z980⟩,⟨Z1863,(R (R (R (R Z5533 u38 38) u90 90) u96 96) u102 102),Z1863,Z1863⟩,⟨(R Z2696 u120 120),(R (R Z6332 u44 44) u108 108),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u15 Z314 15),Z3760,Z7712,(R u15 Z314 15)⟩,⟨(R u24 Z1196 24),(R Z5108 u90 90),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2104,Z5704,Z2104,Z2104⟩,⟨Z2980,Z6556,Z2980,Z2980⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4519 u38 38) u96 96) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1404,(R Z5247 u96 96),Z1404,Z1404⟩,⟨Z2327,(R (R Z5795 u38 38) u102 102),Z2327,Z2327⟩,⟨(R u127 Z3154 127),Z6768,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4849 u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5427 u87 87) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2518 49),Z6030,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3268 63),Z7062,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z164,Z3595,Z7581,Z164⟩,⟨Z1044,(R Z5013 u76 76),Z1044,Z1044⟩,⟨(R Z1919 u102 102),(R (R (R (R Z5556 u38 38) u90 90) u102 102) u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2745 113),(R (R Z6432 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z383,Z3813,Z7738,Z383⟩,⟨Z1273,(R (R (R Z5139 u38 38) u96 96) u102 102),Z1273,Z1273⟩,⟨Z2136,(R (R (R Z5721 u38 38) u96 96) u102 102),Z2136,Z2136⟩,⟨(R Z3014 u90 90),(R (R Z6612 u44 44) u108 108),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4744 u76 76),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z5316 u87 87) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2361,(R (R (R Z5814 u38 38) u102 102) u120 120),Z2361,Z2361⟩,⟨Z3199,Z6838,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4874 u38 38) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1733 u38 38),(R (R (R (R Z5455 u38 38) u87 87) u96 96) u102 102),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2542 49),(R (R Z6084 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3322,Z7121,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3412,Z7159,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4924 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1809,(R (R (R Z5480 u38 38) u87 87) u102 102),Z1809,Z1809⟩,⟨(R u49 Z2609 49),(R (R Z6150 u44 44) u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3666,(R (R Z7655 u44 44) u108 108),(R u65 Z225 65)⟩,⟨(R u24 Z1091 24),(R Z5058 u87 87),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2028,(R (R Z5608 u38 38) u102 102),Z2028,Z2028⟩,⟨(R u63 Z2826 63),Z6486,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z441 65),Z3873,(R (R Z7798 u44 44) u108 108),(R u65 Z441 65)⟩,⟨(R Z1310 u18 18),(R (R Z5164 u38 38) u102 102),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2181,(R (R Z5753 u38 38) u102 102),Z2181,Z2181⟩,⟨Z3086,(R (R Z6682 u44 44) u108 108),Z3086,Z3086⟩⟩,⟨⟨Z689,(R (R Z4799 u87 87) u90 90),Z689,Z689⟩,⟨Z1503,(R (R (R Z5364 u38 38) u96 96) u102 102),Z1503,Z1503⟩,⟨(R Z2400 u102 102),(R Z5870 u120 120),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3227,Z6885,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3462,Z7356,(R u65 Z65 65)⟩,⟨Z951,(R (R Z4962 u76 76) u87 87),Z951,Z951⟩,⟨Z1834,(R Z5515 u90 90),Z1834,Z1834⟩,⟨Z2670,Z6288,Z2670,Z2670⟩⟩,⟨⟨Z275,Z3719,Z7685,Z275⟩,⟨Z1155,(R (R Z5091 u87 87) u96 96),Z1155,Z1155⟩,⟨Z2074,(R (R Z5660 u96 96) u120 120),Z2074,Z2074⟩,⟨(R u113 Z2943 113),Z6522,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z481,Z4121,(R (R Z7846 u44 44) u108 108),Z481⟩,⟨Z1390,(R (R Z5211 u87 87) u96 96),Z1390,Z1390⟩,⟨Z2235,(R Z5776 u120 120),Z2235,Z2235⟩,⟨Z3119,(R (R Z6726 u44 44) u108 108),Z3119,Z3119⟩⟩,⟨⟨Z711,(R Z4820 u90 90),Z711,Z711⟩,⟨Z1520,(R Z5400 u120 120),Z1520,Z1520⟩,⟨Z2494,Z5990,Z2494,Z2494⟩,⟨(R u127 Z3256 127),(R (R Z7004 u44 44) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3553,Z7440,(R u65 Z126 65)⟩,⟨Z990,(R (R Z4999 u76 76) u120 120),Z990,Z990⟩,⟨(R Z1869 u108 108),(R (R Z5538 u90 90) u96 96),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2706 49),Z6344,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3764,(R (R Z7718 u44 44) u108 108),(R u79 Z335 79)⟩,⟨(R u24 Z1200 24),(R Z5114 u90 90),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2110,(R (R (R Z5708 u38 38) u96 96) u102 102),Z2110,Z2110⟩,⟨Z2986,Z6566,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4601 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1408,(R Z5264 u96 96),Z1408,Z1408⟩,⟨Z2343,(R (R Z5800 u38 38) u102 102),Z2343,Z2343⟩,⟨(R u127 Z3165 127),Z6818,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4854 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u24 Z1617 24),(R Z5431 u87 87),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2525 113),Z6044,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3272 63),(R (R Z7077 u44 44) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z174,Z3615,Z7617,Z174⟩,⟨Z1057,(R Z5020 u76 76),Z1057,Z1057⟩,⟨Z1977,(R Z5561 u90 90),Z1977,Z1977⟩,⟨(R Z2774 u38 38),Z6448,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z394,Z3828,(R (R Z7754 u44 44) u108 108),Z394⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5145 u96 96) u120 120),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2144,(R (R Z5729 u96 96) u120 120),Z2144,Z2144⟩,⟨(R u63 Z3019 63),Z6632,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4754 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1468,(R Z5326 u87 87),Z1468,Z1468⟩,⟨(R Z2374 u38 38),Z5824,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3208,(R (R Z6843 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨Z758,(R Z4891 u120 120),Z758,Z758⟩,⟨(R Z1737 u38 38),(R (R Z5460 u87 87) u96 96),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2547 49),Z6096,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3327,Z7127,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3420,(R (R Z7164 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R Z4934 u76 76) u120 120),(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨Z1814,(R Z5493 u87 87),Z1814,Z1814⟩,⟨(R u113 Z2623 113),Z6162,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3683,(R (R Z7662 u44 44) u108 108),(R u65 Z233 65)⟩,⟨(R u82 Z1108 82),(R Z5074 u90 90),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2036,(R (R Z5623 u38 38) u102 102),Z2036,Z2036⟩,⟨Z2871,Z6494,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z450 65),Z3878,Z7817,(R u65 Z450 65)⟩,⟨Z1343,Z5176,Z1343,Z1343⟩,⟨(R Z2185 u108 108),(R (R Z5757 u38 38) u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3094 u44 44),Z6696,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z693,(R (R (R Z4804 u38 38) u87 87) u102 102),Z693,Z693⟩,⟨Z1507,(R Z5372 u96 96),Z1507,Z1507⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5954,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3233 63),Z6899,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3498,(R (R Z7372 u44 44) u108 108),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z966 u81 81) u87 87),(R (R Z4966 u76 76) u90 90),(R (R Z966 u81 81) u87 87),(R (R Z966 u81 81) u87 87)⟩,⟨Z1847,(R (R Z5521 u90 90) u96 96),Z1847,Z1847⟩,⟨Z2682,Z6306,Z2682,Z2682⟩⟩,⟨⟨Z285,Z3735,Z7694,Z285⟩,⟨(R u24 Z1187 24),(R Z5098 u87 87),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R Z5673 u38 38) u102 102),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u113 Z2953 113),Z6532,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z503,(R (R Z4360 u87 87) u120 120),Z7852,Z503⟩,⟨Z1395,(R Z5218 u87 87),Z1395,Z1395⟩,⟨Z2241,Z5784,Z2241,Z2241⟩,⟨(R Z3123 u108 108),Z6737,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z716,(R Z4827 u96 96),Z716,Z716⟩,⟨Z1546,Z5417,Z1546,Z1546⟩,⟨(R Z2503 u108 108),Z6008,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3260 127),Z7020,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3566,(R (R Z7479 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z1004,(R (R Z5004 u76 76) u96 96),Z1004,Z1004⟩,⟨Z1886,(R (R (R Z5542 u38 38) u90 90) u102 102),Z1886,Z1886⟩,⟨(R u113 Z2727 113),Z6410,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z353,Z3773,(R (R Z7726 u44 44) u108 108),Z353⟩,⟨(R u24 Z1205 24),(R Z5127 u96 96),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2116,(R Z5713 u96 96),Z2116,Z2116⟩,⟨Z2992,(R (R Z6584 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4620 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1413,(R Z5274 u120 120),Z1413,Z1413⟩,⟨Z2348,(R (R Z5806 u38 38) u102 102),Z2348,Z2348⟩,⟨Z3182,Z6826,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z745 79),(R Z4858 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5440 u87 87) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2530 113),Z6058,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3293 127),(R (R Z7102 u44 44) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z186,Z3620,Z7634,Z186⟩,⟨(R (R Z1071 u81 81) u87 87),(R (R (R (R Z5026 u38 38) u76 76) u102 102) u120 120),(R (R Z1071 u81 81) u87 87),(R (R Z1071 u81 81) u87 87)⟩,⟨Z1990,(R Z5568 u90 90),Z1990,Z1990⟩,⟨(R Z2778 u38 38),Z6454,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z402 u88 88),Z3832,(R (R Z7759 u44 44) u108 108),(R Z402 u88 88)⟩,⟨(R Z1287 u81 81),Z5149,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2154,(R Z5737 u96 96),Z2154,Z2154⟩,⟨(R u63 Z3037 63),Z6648,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4765 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1479,(R Z5333 u90 90),Z1479,Z1479⟩,⟨Z2380,(R Z5840 u120 120),Z2380,Z2380⟩,⟨Z3214,(R (R Z6851 u44 44) u108 108),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z763 15),(R Z4901 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1762,(R (R (R Z5464 u38 38) u87 87) u102 102),Z1762,Z1762⟩,⟨(R u113 Z2570 113),Z6110,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3352,(R (R Z7132 u44 44) u108 108),Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31605 ok31605)
