import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s17546 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1099005861554978920) (lf 90117) (lf 90117)) (node (lf 130303739076749) (lf 8560235113882099269700) (lf 130303739076749) (lf 130303739076749)) (lf 7047258149) (lf 107214866874426)) (node (node (lf 1155085) (lf 8560054943508725055508) (lf 1155085) (lf 1155085)) (lf 1499317) (lf 7852679219) (lf 119856968712216)) (node (node (lf 7822230218758660702340) (lf 945846087204601892) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1663051) (lf 3359023) (lf 12483264570)) (node (node (lf 1466531) (lf 1044932977064558640) (lf 1466531) (lf 1466531)) (lf 16443416773) (lf 3277173) (lf 1098968478159634468))) (node (node (node (lf 7158066364012550996100) (lf 7674584201973245181964) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 3288719405) (lf 1892455) (lf 113262784905294)) (node (node (lf 9731956875) (lf 7453286327881157722132) (lf 9731956875) (lf 9731956875)) (lf 68723570860077) (lf 1103514964915290292) (lf 819749698234925100)) (node (node (lf 153933305790484) (lf 1098968476816998436) (lf 153933305790484) (lf 153933305790484)) (lf 114363102445710) (lf 3178821) (lf 14630715482)) (node (node (lf 819750800901554310) (lf 1098986069003108400) (lf 819750800901554310) (lf 819750800901554310)) (lf 51133398278219) (lf 3539327) (lf 936842190108885034))) (node (node (node (lf 13221666949) (lf 801717703512834060) (lf 13221666949) (lf 13221666949)) (lf 8929061901273753084066) (lf 7181262891) (lf 783705506442493968)) (node (node (lf 114908697059469) (lf 8560172037099036901396) (lf 114908697059469) (lf 114908697059469)) (lf 1728707) (lf 14020088513050675347548) (lf 94566053838892)) (node (node (lf 1794203) (lf 765703200144965670) (lf 1794203) (lf 1794203)) (lf 120410953392339) (lf 3244369) (lf 765688911594078220)) (node (node (lf 129204361732267) (lf 1099005860212703280) (lf 129204361732267) (lf 129204361732267)) (lf 794719) (lf 107212585238552) (lf 134149546344496))) (node (node (node (lf 9731907717) (lf 8560027921910960783380) (lf 9731907717) (lf 9731907717)) (lf 12148170901) (lf 130307833233580) (lf 79172891050000)) (node (node (lf 12013756563) (lf 9003074038853966594068) (lf 12013756563) (lf 12013756563)) (lf 8486466157489704943750) (lf 3277077) (lf 116560312827956)) (node (node (lf 221199) (lf 93462515286058) (lf 221199) (lf 221199)) (lf 46734814781461) (lf 3309923) (lf 81372987752468)) (node (node (lf 33538124898317) (lf 9003056040948131495986) (lf 33538124898317) (lf 33538124898317)) (lf 1990885) (lf 963877534318641198) (lf 990899679288590404)))) (node (node (node (node (lf 155659) (lf 6567707499954620760076) (lf 155659) (lf 155659)) (node (lf 129753983303820) (lf 9003056050843736145988) (lf 129753983303820) (lf 129753983303820)) (lf 7852564549) (lf 14228676692)) (node (node (lf 1206988890464952324) (lf 882786895388868628) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 12215287960) (lf 16309182643) (lf 10201563160)) (node (node (lf 5838921751) (lf 1098968476816900132) (lf 5838921751) (lf 5838921751)) (lf 981897982089117834) (lf 3326259) (lf 13825343566)) (node (node (lf 99517413499013) (lf 114354578489392) (lf 99517413499013) (lf 99517413499013)) (lf 134704470204565) (lf 3408249) (lf 882796795557085222))) (node (node (node (lf 4630618117) (lf 8560036924712169029644) (lf 4630618117) (lf 4630618117)) (lf 62125695688721) (lf 15638257831) (lf 119859854671962)) (node (node (lf 11745222795) (lf 8560090972305744085012) (lf 11745222795) (lf 11745222795)) (lf 11658900734477227950124) (lf 7986667575) (lf 116559775957036)) (node (node (lf 10268893333) (lf 8707755005684329529380) (lf 10268893333) (lf 10268893333)) (lf 53331750412305) (lf 3293509) (lf 983152)) (node (node (lf 8486322024707295297670) (lf 936859778536783920) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 121510733373595) (lf 963877532305375248) (lf 1062942979675488298))) (node (node (node (lf 4765048839) (lf 1098955282677465100) (lf 4765048839) (lf 4765048839)) (lf 1482805) (lf 1941613) (lf 98965710602256)) (node (node (lf 114358941237384) (lf 7674755343157132083220) (lf 114358941237384) (lf 114358941237384)) (lf 1459221259480481796) (lf 1007727) (lf 810743598760230958)) (node (node (lf 14698373275) (lf 936839987327270950) (lf 14698373275) (lf 14698373275)) (lf 120410953375891) (lf 3424599) (lf 882782501905924108)) (node (node (lf 8633913991695816810658) (lf 1044932977064640562) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 1585320401457348688) (lf 837764099630121004) (lf 945853787410153522))) (node (node (node (lf 5033271307) (lf 747678906030800916) (lf 5033271307) (lf 5033271307)) (lf 12148056213) (lf 7584211023) (lf 774702706307989528)) (node (node (lf 1220629) (lf 7453232293481722200100) (lf 1220629) (lf 1220629)) (lf 1908935) (lf 3424537) (lf 12080578612)) (node (node (lf 1237135) (lf 1044928579018031146) (lf 1237135) (lf 1237135)) (lf 64327672045589) (lf 3244397) (lf 990873291009523732)) (node (node (lf 26941055082509) (lf 1062964968028782652) (lf 26941055082509) (lf 26941055082509)) (lf 1990887) (lf 13087703092) (lf 1098989368880562250)))) (node (node (node (node (lf 1204357) (lf 7748299120674179547148) (lf 1204357) (lf 1204357)) (node (lf 91277957943850287122169870) (lf 9002956974950468698186) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 16443580645) (lf 1597552)) (node (node (lf 95117487743109) (lf 945837291111579668) (lf 95117487743109) (lf 95117487743109)) (lf 94905178124558541550600218) (lf 66528305913909) (lf 95669054717996)) (node (node (lf 12282159251) (lf 9002812838871671652388) (lf 12282159251) (lf 12282159251)) (lf 1695823) (lf 3522871) (lf 14227865684)) (node (node (lf 1026919682161262724) (lf 129749620326448) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 12618104422856248573974) (lf 3539321) (lf 990883186614173734))) (node (node (node (lf 9463472261) (lf 8707628891700623392780) (lf 9463472261) (lf 9463472261)) (lf 7583703057) (lf 8121032807) (lf 94567664025616)) (node (node (lf 13892968591) (lf 1044916484390223892) (lf 13892968591) (lf 13892968591)) (lf 516143) (lf 206716307144808) (lf 11543740460)) (node (node (lf 10268876937) (lf 8117504231320823922724) (lf 10268876937) (lf 10268876937)) (lf 14027448465) (lf 3227975) (lf 113257751642190)) (node (node (lf 7046832165) (lf 1044949469739221040) (lf 7046832165) (lf 7046832165)) (lf 120960977551514) (lf 878304192119652376) (lf 107761266884656))) (node (node (node (lf 13355786375) (lf 9002956940865608237068) (lf 13355786375) (lf 13355786375)) (lf 29140480991253) (lf 13429788193594314408036) (lf 102264245534736)) (node (node (lf 5570207763) (lf 8117504222524730900500) (lf 5570207763) (lf 5570207763)) (lf 1630279) (lf 3187075) (lf 11677728814)) (node (node (lf 14832279693) (lf 7674647266661679644710) (lf 14832279693) (lf 14832279693)) (lf 8929188018558074372242) (lf 3318163) (lf 1044912088491556876)) (node (node (lf 1417261) (lf 8117450195821876772914) (lf 1417261) (lf 1417261)) (lf 1585320401457250336) (lf 981891932693938220) (lf 107761266884668))) (node (node (node (lf 11476770955) (lf 765693303735009300) (lf 11476770955) (lf 11476770955)) (lf 1098977826827436180) (lf 62129722695729) (lf 98966247473176)) (node (node (lf 10268876947) (lf 765702100633337892) (lf 10268876947) (lf 10268876947)) (lf 15638077637) (lf 3309861) (lf 98964368916532)) (node (node (lf 6509830161) (lf 1098971775351881770) (lf 6509830161) (lf 6509830161)) (lf 16443416787) (lf 3285391) (lf 747687707224096804)) (node (node (lf 59926672416781) (lf 1062977062656868412) (lf 59926672416781) (lf 59926672416781)) (lf 1925315) (lf 13087719478) (lf 1098992667415445584)))) (node (node (node (node (lf 1597575) (lf 6125057699778824273932) (lf 1597575) (lf 1597575)) (node (lf 11745444006) (lf 9003074085033454960744) (lf 11745444006) (lf 11745444006)) (lf 15906676901) (lf 981897981551394894)) (node (node (lf 1140973575) (lf 1098959680723877908) (lf 1140973575) (lf 1140973575)) (lf 12550815898) (lf 112434676543674628493180980) (lf 810742499248603180)) (node (node (lf 14429905047) (lf 936838887815741476) (lf 14429905047) (lf 14429905047)) (lf 114912858300559) (lf 3309885) (lf 14362083414)) (node (node (lf 3154436103) (lf 936856480001851440) (lf 3154436103) (lf 3154436103)) (lf 1761433) (lf 3416479) (lf 93467615559722))) (node (node (node (lf 10000375941) (lf 945832893065068556) (lf 10000375941) (lf 10000375941)) (lf 92487031319405306755432466) (lf 15638249700) (lf 774698309066784784)) (node (node (lf 10035389081661512728588) (lf 7453367392674450538516) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 680003) (lf 68727329366109) (lf 954857687056285740)) (node (node (lf 6107389979) (lf 8707854084876131860516) (lf 6107389979) (lf 6107389979)) (lf 63227757764691) (lf 3359055) (lf 1044926379995160614)) (node (node (lf 90068884478223274941366282) (lf 1098993765584617520) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 68725987057755) (lf 963859940656201752) (lf 115457848393776))) (node (node (node (lf 13355901063) (lf 738671706776043540) (lf 13355901063) (lf 13355901063)) (lf 64325524299813) (lf 13429788191944845590572) (lf 9664593936)) (node (node (lf 12013707411) (lf 9002956945263654748180) (lf 12013707411) (lf 12013707411)) (lf 14430101703) (lf 3326221) (lf 95665834033198)) (node (node (lf 14765211788) (lf 8560199068592405823526) (lf 14765211788) (lf 14765211788)) (lf 51132995625029) (lf 3473761) (lf 747678911131074580)) (node (node (lf 59926672416811) (lf 9002956961756329164850) (lf 59926672416811) (lf 59926672416811)) (lf 942187) (lf 94568939749420) (lf 129751499767868))) (node (node (node (lf 11476885643) (lf 7453250299084138692628) (lf 11476885643) (lf 11476885643)) (lf 12282388647) (lf 13577312605488510795824) (lf 837753101628162072)) (node (node (lf 14295441557) (lf 90163980402724) (lf 14295441557) (lf 14295441557)) (lf 1908945) (lf 3162411) (lf 113262180548666)) (node (node (lf 417827) (lf 882803388063301680) (lf 417827) (lf 417827)) (lf 134704470319301) (lf 3506545) (lf 936838891574001700)) (node (node (lf 59927477723149) (lf 7748569367438147846212) (lf 59927477723149) (lf 59927477723149)) (lf 8929278100447367282850) (lf 107214598438966) (lf 1044956068956667996))))) (node (node (node (node (node (lf 155653) (lf 1099008060578234476) (lf 155653) (lf 155653)) (node (lf 95119165653132) (lf 9002956971651933814852) (lf 95119165653132) (lf 95119165653132)) (lf 7852630117) (lf 102265521143866)) (node (node (lf 9887652990688889487364) (lf 9002776801278559600660) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 12282405017) (lf 7718199347) (lf 10201333784)) (node (node (lf 1237015) (lf 990882084149395492) (lf 1237015) (lf 1237015)) (lf 12175328513094792527882) (lf 3162419) (lf 102262635233338)) (node (node (lf 1351717) (lf 1062947375842476080) (lf 1351717) (lf 1351717)) (lf 14295802005) (lf 3309941) (lf 765703205245239334))) (node (node (node (lf 1089541) (lf 8117306059743079727116) (lf 1089541) (lf 1089541)) (lf 62125695688749) (lf 7047274567) (lf 981902379597906006)) (node (node (lf 9731956871) (lf 7674647256766074994708) (lf 9731956871) (lf 9731956871)) (lf 68723570810925) (lf 134705476960436) (lf 819749698503360556)) (node (node (lf 153933775577110) (lf 8560172045895129923620) (lf 153933775577110) (lf 153933775577110)) (lf 113813011087502) (lf 3195205) (lf 917600)) (node (node (lf 1035927981531652258) (lf 936857579513495600) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 104576584825608357357961242) (lf 878285499884830736) (lf 945849389363642410))) (node (node (node (lf 13221798021) (lf 882782497342455820) (lf 13221798021) (lf 13221798021)) (lf 8929043885775664726162) (lf 15906726091) (lf 783705507516235792)) (node (node (lf 114908697043081) (lf 9002893894868871446548) (lf 114908697043081) (lf 114908697043081)) (lf 1613893) (lf 14020088513050675347516) (lf 94566322274348)) (node (node (lf 12550627475) (lf 8707628905994274553894) (lf 12550627475) (lf 12550627475)) (lf 133605361361107) (lf 3162451) (lf 76974941143052)) (node (node (lf 102815948431499) (lf 1099008059235991600) (lf 102815948431499) (lf 102815948431499)) (lf 778331) (lf 810742501865848876) (lf 97865662169138))) (node (node (node (lf 10268844169) (lf 9002749779680795328532) (lf 10268844169) (lf 10268844169)) (lf 16443154611) (lf 15906717868) (lf 79172891181072)) (node (node (lf 14161240211) (lf 747687701318516772) (lf 14161240211) (lf 14161240211)) (lf 14027382981) (lf 3293461) (lf 119858847760436)) (node (node (lf 188431) (lf 882798990016774186) (lf 188431) (lf 188431)) (lf 64327135158293) (lf 3342691) (lf 882786899952435220)) (node (node (lf 59927477723179) (lf 1062957271447273532) (lf 59927477723179) (lf 59927477723179)) (lf 1876163) (lf 878301994975412276) (lf 1044942874817134660)))) (node (node (node (node (lf 77978150488493595035746308) (lf 666609714691473420) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129753983254668) (lf 9003074065242245660740) (lf 129753983254668) (lf 129753983254668)) (lf 7852564517) (lf 14362894422)) (node (node (lf 9731940491) (lf 891794094777827348) (lf 9731940491) (lf 9731940491)) (lf 1531963) (lf 2007157) (lf 981868289167409176)) (node (node (lf 10268893331) (lf 801730897652367396) (lf 10268893331) (lf 10268893331)) (lf 1053955576127045770) (lf 3359031) (lf 13825409102)) (node (node (lf 810742502000967812) (lf 115454224334896) (lf 810742502000967812) (lf 810742502000967812)) (lf 9003002017000365523092) (lf 3424633) (lf 909818393321357350))) (node (node (node (lf 2483200005) (lf 765688905688498188) (lf 2483200005) (lf 2483200005)) (lf 3288702993) (lf 15503777959) (lf 83572547584016)) (node (node (lf 13892706443) (lf 9002812830075578630164) (lf 13892706443) (lf 13892706443)) (lf 1423205656064065580) (lf 1693419988264583272) (lf 11543511084)) (node (node (lf 10268893333) (lf 8560199067492894195748) (lf 10268893333) (lf 10268893333)) (lf 62127843434513) (lf 3342661) (lf 1015920)) (node (node (lf 3288653861) (lf 1044946171204288560) (lf 3288653861) (lf 3288653861)) (lf 120410684874907) (lf 107212048302096) (lf 1098971776694517802))) (node (node (node (lf 9597689991) (lf 7748515293456293724172) (lf 9597689991) (lf 9597689991)) (lf 33538661834789) (lf 68727060930667) (lf 810727105280507920)) (node (node (lf 114358941221000) (lf 8117477200926966628372) (lf 114358941221000) (lf 114358941221000)) (lf 11953940565910645915652) (lf 974959) (lf 102266258800686)) (node (node (lf 10403094669) (lf 1044926379994775590) (lf 10403094669) (lf 10403094669)) (lf 133605361344659) (lf 3359067) (lf 909804099670196236)) (node (node (lf 8633859947400709554314) (lf 1062947375842558002) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 12986944728738600452128) (lf 878304193461829676) (lf 1044932979212484658))) (node (node (node (lf 5033517067) (lf 7231871355800711905300) (lf 5033517067) (lf 5033517067)) (lf 16443154597) (lf 7584210991) (lf 774702706844860440)) (node (node (lf 46732801155093) (lf 7674593222366639472676) (lf 46732801155093) (lf 46732801155093)) (lf 1630345) (lf 3490073) (lf 12080611380)) (node (node (lf 10335993998) (lf 1062942977795948586) (lf 10335993998) (lf 10335993998)) (lf 64327135043605) (lf 3260781) (lf 1044916486538067988)) (node (node (lf 59926672416805) (lf 1098993765584617532) (lf 59926672416805) (lf 59926672416805)) (lf 1892547) (lf 963877534721294388) (lf 990906276358357072)))) (node (node (node (node (lf 1597573) (lf 8117234002149041668108) (lf 1597573) (lf 1597573)) (node (lf 91277957943850287122137102) (lf 9003002010946742485066) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 15638241445) (lf 1597560)) (node (node (lf 11611021453) (lf 990873288056373268) (lf 11611021453) (lf 11611021453)) (lf 102816351084699) (lf 68727329169461) (lf 783720900679024684)) (node (node (lf 14429642899) (lf 882795691481989156) (lf 14429642899) (lf 14429642899)) (lf 44535523139655) (lf 3359035) (lf 14227996756)) (node (node (lf 8412526040113556504708) (lf 134148203708464) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14430134471) (lf 3187075) (lf 1044926382142717990))) (node (node (node (lf 10000343173) (lf 76969840869388) (lf 10000343173) (lf 10000343173)) (lf 1466419) (lf 7584161893) (lf 7600833256674315042832)) (node (node (lf 7600842263877932630150) (lf 1062930883168141332) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 565315) (lf 8389615707) (lf 927836087681400876)) (node (node (lf 10268876937) (lf 8560226089090658467876) (lf 10268876937) (lf 10268876937)) (lf 14027440272) (lf 3293511) (lf 113258020077646)) (node (node (lf 1333122667527847972) (lf 1062963868517138480) (lf 1333122667527847972) (lf 1333122667527847972)) (lf 120410617757850) (lf 10939990040) (lf 108860778528816))) (node (node (node (lf 11208351879) (lf 8707908114877520871436) (lf 11208351879) (lf 11208351879)) (lf 64324987412517) (lf 110016824881924623630630956) (lf 113259361976336)) (node (node (lf 5570453523) (lf 9002947938064399990804) (lf 5570453523) (lf 5570453523)) (lf 12027736550504854511682) (lf 3219847) (lf 11677859886)) (node (node (lf 10335977612) (lf 1062940778772791334) (lf 10335977612) (lf 10335977612)) (lf 8929206032956583854226) (lf 3375457) (lf 1062926487001071628)) (node (node (lf 26941055131685) (lf 8560226096787239862322) (lf 26941055131685) (lf 26941055131685)) (lf 876645) (lf 94568939651116) (lf 114358336749628))) (node (node (node (lf 13624254603) (lf 6567806583544469602324) (lf 13624254603) (lf 13624254603)) (lf 1499191) (lf 62129722499121) (lf 100065759117336)) (node (node (lf 12147925139) (lf 7674611236765148987428) (lf 12147925139) (lf 12147925139)) (lf 1908933) (lf 3326245) (lf 12214730806)) (node (node (lf 303139) (lf 9003001993354556440618) (lf 303139) (lf 303139)) (lf 14295916693) (lf 3375473) (lf 90169080676388)) (node (node (lf 33538124849165) (lf 1099008059235991612) (lf 33538124849165) (lf 33538124849165)) (lf 1925283) (lf 927848737836482614) (lf 990907375869984850)))) (node (node (node (node (lf 1204363) (lf 6272631652368769122316) (lf 1204363) (lf 1204363)) (lf 11745443982) (lf 16443547845) (lf 113262784675918)) (node (node (lf 3154255887) (lf 801722101559345172) (lf 3154255887) (lf 3154255887)) (lf 12550750362) (lf 134706416615636) (lf 100067101294636)) (node (node (lf 7896026202252887867526) (lf 945846087204700196) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 114363102478534) (lf 3326269) (lf 14362214486)) (node (node (lf 88859811120685952352403462) (lf 945863679390810160) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1745049) (lf 3359103) (lf 801734201287524394))) (node (node (node (lf 11074117765) (lf 990868890009862156) (lf 11074117765) (lf 11074117765)) (lf 102816485367955) (lf 1925227) (lf 6641611572038928285712)) (node (node (lf 82209907429036952849072140) (lf 7674728321559367811092) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1614019) (lf 68727329366077) (lf 954857687324721196)) (node (node (lf 1269907) (lf 8707908128071660404772) (lf 1269907) (lf 1269907)) (lf 63228026183699) (lf 3457359) (lf 666609719791747084)) (node (node (lf 90068884532266470469812234) (lf 1062970465587003440) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 68725987057749) (lf 963877532842246168) (lf 120955406614576))) (node (node (node (lf 13356032135) (lf 7231862348601457147924) (lf 13356032135) (lf 13356032135)) (lf 64325524299797) (lf 13429788193594314358828) (lf 9664659472)) (node (node (lf 14161191059) (lf 8560280123490093989908) (lf 14161191059) (lf 14161191059)) (lf 15503843527) (lf 3457297) (lf 819754096549871668)) (node (node (lf 14765162636) (lf 8560226090190170095654) (lf 14765162636) (lf 14765162636)) (lf 64327672045651) (lf 3490145) (lf 765693309640589332)) (node (node (lf 33538124898341) (lf 8707854092572713254962) (lf 33538124898341) (lf 33538124898341)) (lf 106994141370981130044981282) (lf 878301994572759086) (lf 134149546344508))) (node (node (node (lf 13624369291) (lf 7674611227969055965204) (lf 13624369291) (lf 13624369291)) (lf 12282388631) (lf 13577312605488242360368) (lf 113259898847256)) (node (node (lf 12147925125) (lf 882795691481890852) (lf 12147925125) (lf 12147925125)) (lf 1712265) (lf 3244331) (lf 12483035194)) (node (node (lf 1351843) (lf 936846584397054000) (lf 1351843) (lf 1351843)) (lf 14832804037) (lf 3539313) (lf 990882087102545956)) (node (node (lf 95119232770189) (lf 8117504248913009967172) (lf 95119232770189) (lf 95119232770189)) (lf 7315726437) (lf 107214598537270) (lf 1062970467466182748))))) (node (node (node (node (node (lf 286725) (lf 6272559594774731063308) (lf 286725) (lf 286725)) (node (lf 129753983303844) (lf 9003002007648207601732) (lf 129753983303844) (lf 129753983303844)) (lf 7315693637) (lf 107214866972730)) (node (node (lf 1206988890464952330) (lf 801722100888240148) (lf 1206988890464952330) (lf 1206988890464952330)) (lf 1499289) (lf 16443662547) (lf 10201464856)) (node (node (lf 3691192343) (lf 1044925280483147812) (lf 3691192343) (lf 3691192343)) (lf 12175328519691862294538) (lf 3227955) (lf 116562057658446)) (node (node (lf 3557138469) (lf 1098976173398310960) (lf 3557138469) (lf 3557138469)) (lf 16443416725) (lf 3252619) (lf 91268592304166))) (node (node (node (lf 1409392645) (lf 8560027917512914272268) (lf 1409392645) (lf 1409392645)) (lf 3288719377) (lf 6912794663) (lf 117660831318102)) (node (node (lf 11745239183) (lf 7748434233061047418900) (lf 11745239183) (lf 11745239183)) (lf 1423171021246464044) (lf 8121147479) (lf 7822257251347178405932)) (node (node (lf 153933775577108) (lf 8707745998485074772004) (lf 153933775577108) (lf 153933775577108)) (lf 1712209) (lf 3227973) (lf 983136)) (node (node (lf 1035923583015338118) (lf 1044943972181000240) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 104576584825608357357895706) (lf 878301992559493136) (lf 990885385637429290))) (node (node (node (lf 7231862348606289805445) (lf 1044912086343712780) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8929061900174174208146) (lf 15906726059) (lf 783705508053106704)) (node (node (lf 79724123619464) (lf 7674737328758622568468) (lf 79724123619464) (lf 79724123619464)) (lf 1459221260487139394) (lf 14020088513050675216444) (lf 94566322470956)) (node (node (lf 14698111123) (lf 91263492030502) (lf 14698111123) (lf 14698111123)) (lf 120410819158163) (lf 3359063) (lf 801717708613107724)) (node (node (lf 102816082649227) (lf 936846584397135922) (lf 102816082649227) (lf 102816082649227)) (lf 778327) (lf 878300894926897196) (lf 882803392626851890))) (node (node (node (lf 684626317392527492) (lf 747678905225494548) (lf 684626317392527492) (lf 684626317392527492)) (lf 99517816152213) (lf 15906668716) (lf 79173159616528)) (node (node (lf 14161436819) (lf 747687702123823140) (lf 14161436819) (lf 14161436819)) (lf 1630405) (lf 3326229) (lf 12080382004)) (node (node (lf 1269911) (lf 936842186350526506) (lf 1269911) (lf 1269911)) (lf 64327672045637) (lf 3211625) (lf 909808497716707348)) (node (node (lf 59926403964941) (lf 1098989367538040892) (lf 59926403964941) (lf 59926403964941)) (lf 1876131) (lf 837768497676632116) (lf 1062957273326649412)))) (node (node (node (node (lf 1106053) (lf 7231790286609372577804) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 9003002008747719229510) (lf 1433647) (lf 1433647)) (lf 6778560549) (lf 14631329882)) (node (node (lf 11610988683) (lf 909808493555744788) (lf 11610988683) (lf 11610988683)) (lf 33539064487979) (lf 68727597867093) (lf 83570937692184)) (node (node (lf 10268893319) (lf 7674647265562168016932) (lf 10268893319) (lf 10268893319)) (lf 1053962173196812426) (lf 3424567) (lf 13825441870)) (node (node (lf 1026919682631049378) (lf 120952453562416) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1761367) (lf 3449251) (lf 936839991085629478))) (node (node (node (lf 4630683653) (lf 765688906493804556) (lf 4630683653) (lf 4630683653)) (lf 7583703085) (lf 1908841) (lf 6420241635954756255760)) (node (node (lf 11745222791) (lf 936830091722719252) (lf 11745222791) (lf 11745222791)) (lf 516155) (lf 206716307161204) (lf 11543642156)) (node (node (lf 10268893321) (lf 8707773020082839044132) (lf 10268893321) (lf 10268893321)) (lf 62128917192721) (lf 3162439) (lf 1015928)) (node (node (lf 7046750245) (lf 1098989367538040880) (lf 7046750245) (lf 7046750245)) (lf 990912328639266970) (lf 774708756306296856) (lf 97865662087216))) (node (node (node (lf 10134560903) (lf 9002893890470824935436) (lf 10134560903) (lf 10134560903)) (lf 33538661834773) (lf 68727060930661) (lf 810727106085814288)) (node (node (lf 1204243) (lf 8560199058696801173524) (lf 1204243) (lf 1204243)) (lf 11953940565910645915652) (lf 14093861976347205419070) (lf 113261375242286)) (node (node (lf 14832328853) (lf 1098969576328527910) (lf 14832328853) (lf 14832328853)) (lf 8929206034056162730178) (lf 3391835) (lf 945832896689225740)) (node (node (lf 8633913990596238000266) (lf 1098976173398392882) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1585320401457348640) (lf 13087637548) (lf 1062947377721999410))) (node (node (node (lf 9597722763) (lf 7674593213570546450452) (lf 9597722763) (lf 9597722763)) (lf 16443154581) (lf 7449731119) (lf 774702707113295896)) (node (node (lf 10182836929063844724740) (lf 8707610890496253411364) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 15637995657) (lf 3227941) (lf 927840486801653812)) (node (node (lf 2214797329) (lf 1044928579018129450) (lf 2214797329) (lf 2214797329)) (lf 14832804051) (lf 3309933) (lf 1062930885047582740)) (node (node (lf 33538393350157) (lf 1062970465587003452) (lf 33538393350157) (lf 33538393350157)) (lf 1892515) (lf 98966986260532) (lf 1044949471886901328)))) (node (node (node (node (lf 1138823) (lf 8559955859918876213260) (lf 1138823) (lf 1138823)) (node (lf 96218744414351) (lf 9003002015344788996178) (lf 96218744414351) (lf 96218744414351)) (lf 16443613413) (lf 1597564)) (node (node (lf 11610988677) (lf 1044916484390125588) (lf 11610988677) (lf 11610988677)) (lf 102816283967642) (lf 112434676557187077582389332) (lf 98967589650476)) (node (node (lf 12282159239) (lf 891802890870947876) (lf 12282159239) (lf 12282159239)) (lf 100949364644900102929465358) (lf 3178813) (lf 14228062292)) (node (node (lf 1368103) (lf 891820483057057840) (lf 1368103) (lf 1368103)) (lf 118211594469526) (lf 3219847) (lf 1062940780652232742))) (node (node (node (lf 11074084997) (lf 882782497342357516) (lf 11074084997) (lf 11074084997)) (lf 32439284441139) (lf 8121098345) (lf 774698307187736592)) (node (node (lf 1187857) (lf 1098959680723976212) (lf 1187857) (lf 1187857)) (lf 581699) (lf 8389615675) (lf 927836088755142700)) (node (node (lf 1253525) (lf 8707800041680603316260) (lf 1253525) (lf 1253525)) (lf 1728595) (lf 3162443) (lf 8053981280)) (node (node (lf 1400875) (lf 1098992666072973360) (lf 1400875) (lf 1400875)) (lf 1810525) (lf 13087473688) (lf 111059801817136))) (node (node (node (lf 13355835527) (lf 738671705970737172) (lf 13355835527) (lf 13355835527)) (lf 64324987412501) (lf 13429734148749317144620) (lf 116557896908816)) (node (node (lf 10134659219) (lf 8117513229723985657876) (lf 10134659219) (lf 10134659219)) (lf 12027736546106338197510) (lf 3285391) (lf 11677958190)) (node (node (lf 120956615032972) (lf 7674728331454972461094) (lf 120956615032972) (lf 120956615032972)) (lf 8929206034056095482002) (lf 3408225) (lf 1098955284020101132)) (node (node (lf 33538393350187) (lf 8707800049377184710706) (lf 33538393350187) (lf 33538393350187)) (lf 876647) (lf 94566053412899) (lf 120955406614588))) (node (node (node (lf 11476787339) (lf 7231889370199221420052) (lf 11476787339) (lf 11476787339)) (lf 11437512784544503578646) (lf 62129454063665) (lf 102264782405656)) (node (node (lf 14295408787) (lf 8707628904894762926116) (lf 14295408787) (lf 14295408787)) (lf 1613961) (lf 3162407) (lf 12214829110)) (node (node (lf 319523) (lf 8707908131370195288106) (lf 319523) (lf 319523)) (lf 121510330785989) (lf 3457393) (lf 90169080774692)) (node (node (lf 59927477723173) (lf 8117477227315245695044) (lf 59927477723173) (lf 59927477723173)) (lf 1990851) (lf 981891933365026870) (lf 1044950571398529106)))) (node (node (node (node (lf 1597579) (lf 738667307924226060) (lf 1597579) (lf 1597579)) (lf 11745411214) (lf 16443547813) (lf 113257214492707)) (node (node (lf 5301739535) (lf 7231925398996240449556) (lf 5301739535) (lf 5301739535)) (lf 33539064504365) (lf 134706416615604) (lf 7822239236948668891180)) (node (node (lf 1253401) (lf 1044925280483246116) (lf 1253401) (lf 1253401)) (lf 936862535504150670) (lf 3350935) (lf 14362312790)) (node (node (lf 100617059360903) (lf 990899676335603760) (lf 100617059360903) (lf 100617059360903)) (lf 14363033752) (lf 3383707) (lf 93467615658026))) (node (node (node (lf 13221601413) (lf 1044912086343614476) (lf 13221601413) (lf 13221601413)) (lf 102816619585683) (lf 7315742795) (lf 95667175669776)) (node (node (lf 10035389090458612408334) (lf 7748515297854340235284) (lf 10035389090458612408334) (lf 10035389090458612408334)) (lf 1630403) (lf 68727329235005) (lf 963864886311043116)) (node (node (lf 1269899) (lf 9003056033251550101540) (lf 1269899) (lf 1269899)) (lf 102158438002440724053245970) (lf 3178833) (lf 738667313829806092)) (node (node (lf 102816082665643) (lf 1098999263142838320) (lf 102816082665643) (lf 102816082665643)) (lf 14832853205) (lf 981891931351760920) (lf 127552476479536))) (node (node (node (lf 7305658333200028598407) (lf 7674584206371291693076) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 64324987297813) (lf 15906717924) (lf 9664692240)) (node (node (lf 12013723795) (lf 9003001981259928535060) (lf 12013723795) (lf 12013723795)) (lf 13893165191) (lf 3522833) (lf 102266661453876)) (node (node (lf 270359) (lf 9002947947960004640806) (lf 270359) (lf 270359)) (lf 51132995624981) (lf 3514795) (lf 81372987654164)) (node (node (lf 24741897609229) (lf 9003001997752602951730) (lf 24741897609229) (lf 24741897609229)) (lf 1892581) (lf 11678277678) (lf 909834885995774020))) (node (node (node (lf 13624500363) (lf 7748398204264028389396) (lf 13624500363) (lf 13624500363)) (lf 12282290327) (lf 13577312604388730732592) (lf 116558433779736)) (node (node (lf 14295408773) (lf 891802890870849572) (lf 14295408773) (lf 14295408773)) (lf 1908873) (lf 3260715) (lf 12483166266)) (node (node (lf 1368227) (lf 945853783786012720) (lf 1368227) (lf 1368227)) (lf 16443482325) (lf 3178869) (lf 1044925282631090212)) (node (node (lf 130303739125925) (lf 9002947964452679057476) (lf 130303739125925) (lf 130303739125925)) (lf 7852597349) (lf 13087752250) (lf 1098999264485212252))))) (node (node (node (node (node (lf 90119) (lf 666609713886167052) (lf 90119) (lf 90119)) (node (lf 1062944631225090188) (lf 8707908145663846449220) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 7315693605) (lf 13826023502)) (node (node (lf 1206988890263601156) (lf 81367887380500) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 1482905) (lf 16443662515) (lf 10201530392)) (node (node (lf 5838675991) (lf 1062939679261065252) (lf 5838675991) (lf 5838675991)) (lf 120410416439435) (lf 3309875) (lf 13825212494)) (node (node (lf 88255274414894044026257412) (lf 107756703416368) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 134705007206597) (lf 3375481) (lf 91268592402470))) (node (node (node (lf 2483134469) (lf 8707601870102859120652) (lf 2483134469) (lf 2483134469)) (lf 7583703087) (lf 15638257863) (lf 117660831416406)) (node (node (lf 13892722831) (lf 8117369114535909539860) (lf 13892722831) (lf 13892722831)) (lf 11658900734477227950124) (lf 8121147447) (lf 113261241024556)) (node (node (lf 84122774184073) (lf 9002893903664964468772) (lf 84122774184073) (lf 84122774184073)) (lf 62128917192783) (lf 3260741) (lf 1015904)) (node (node (lf 1035927981061849222) (lf 1098987168514752560) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 121510733439179) (lf 13087408144) (lf 1044928581165973546))) (node (node (node (lf 1105927) (lf 1062926485121630220) (lf 1105927) (lf 1105927)) (lf 8929061901273685835922) (lf 15772246187) (lf 783705508321542160)) (node (node (lf 114358941237388) (lf 7748524305053594992660) (lf 114358941237388) (lf 114358941237388)) (lf 1459212463387459588) (lf 14020088513050138345532) (lf 810743597954924590)) (node (node (lf 14698111115) (lf 882796790993518630) (lf 14698111115) (lf 14698111115)) (lf 133604958691475) (lf 3408215) (lf 76974941241356)) (node (node (lf 6862972516324592599178) (lf 990889780730888242) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 778319) (lf 819749701120606252) (lf 936846588155396146))) (node (node (node (lf 2885787659) (lf 6567788569145960087572) (lf 2885787659) (lf 2885787659)) (lf 134702322573477) (lf 7584211051) (lf 94568200896536)) (node (node (lf 7748434236364146507923) (lf 7231871364596804927524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1712327) (lf 3375385) (lf 12080513076)) (node (node (lf 1269903) (lf 945849385739485226) (lf 1269903) (lf 1269903)) (lf 51132995510293) (lf 3178861) (lf 945837294735736852)) (node (node (lf 33538393350181) (lf 1098992666072973372) (lf 33538393350181) (lf 33538393350181)) (lf 1925351) (lf 878304193998700596) (lf 1098986070345678916)))) (node (node (node (node (lf 1138821) (lf 7453151215494289850380) (lf 1138821) (lf 1138821)) (node (lf 26941189349415) (lf 8117513259410799607882) (lf 26941189349415) (lf 26941189349415)) (lf 15906709733) (lf 1597536)) (node (node (lf 9731940485) (lf 936830091722620948) (lf 9731940485) (lf 9731940485)) (lf 94905178124558541550665754) (lf 68727597867061) (lf 83571206193176)) (node (node (lf 12282175639) (lf 8560090981101837107236) (lf 12282175639) (lf 12282175639)) (lf 8634058124478159274122) (lf 3506487) (lf 117661971955796)) (node (node (lf 1026915284114751620) (lf 127550328635440) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 12618104422856248672278) (lf 3506553) (lf 945847190340386854))) (node (node (node (lf 4630814725) (lf 7674611223571009454092) (lf 4630814725) (lf 4630814725)) (lf 62125695672337) (lf 7584161895) (lf 6641602564839673528336)) (node (node (lf 13892706439) (lf 990873288056471572) (lf 13892706439) (lf 13892706439)) (lf 516151) (lf 206716307161192) (lf 11543707692)) (node (node (lf 1253527) (lf 7748569349845961801764) (lf 1253527) (lf 1253527)) (lf 1513271052884099088) (lf 3211591) (lf 113257751511118)) (node (node (lf 7046832167) (lf 945870276460675120) (lf 7046832167) (lf 7046832167)) (lf 120960977617050) (lf 878301993096364056) (lf 9127297072))) (node (node (node (lf 11208302727) (lf 8707800028486463782924) (lf 11208302727) (lf 11208302727)) (lf 64325524299827) (lf 68727060930605) (lf 100065222246416)) (node (node (lf 3422724115) (lf 9002920916466635718676) (lf 3422724115) (lf 3422724115)) (lf 1026937276495052932) (lf 3162371) (lf 116559910174766)) (node (node (lf 14832328845) (lf 801731997163995174) (lf 14832328845) (lf 14832328845)) (lf 8043744303020015894674) (lf 3440987) (lf 990868892963012620)) (node (node (lf 8633913991695749628042) (lf 7748515314347014651954) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 12986944728738600452128) (lf 963864889196724268) (lf 1098976174741028914))) (node (node (node (lf 10403029131) (lf 9002758786880050085908) (lf 10403029131) (lf 10403029131)) (lf 134702322458773) (lf 62129722695761) (lf 95667712540696)) (node (node (lf 10182981059645083369476) (lf 765702099828031524) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1712325) (lf 3260709) (lf 954862085371232308)) (node (node (lf 6509830169) (lf 1062942977796046890) (lf 6509830169) (lf 6509830169)) (lf 14295916741) (lf 3342701) (lf 1098959682066612244)) (node (node (lf 59927477755949) (lf 1098999263142838332) (lf 59927477755949) (lf 59927477755949)) (lf 1990891) (lf 878304194132918326) (lf 1062963870396416080)))) (node (node (node (node (lf 1204359) (lf 9002677717688710758412) (lf 1204359) (lf 1204359)) (node (lf 96218677297294) (lf 9003056058540317540434) (lf 96218677297294) (lf 96218677297294)) (lf 15906676933) (lf 963883583041880142)) (node (node (lf 774698310208405636) (lf 1062930883168043028) (lf 774698310208405636) (lf 774698310208405636)) (lf 12550815914) (lf 112434676557187077582389300) (lf 7822230229749414133804)) (node (node (lf 14429642887) (lf 909817289648865316) (lf 14429642887) (lf 14429642887)) (lf 114912858300615) (lf 3277117) (lf 14228095060)) (node (node (lf 3691372583) (lf 909834881834975280) (lf 3691372583) (lf 3691372583)) (lf 1761493) (lf 3391869) (lf 1098969577671262246))) (node (node (node (lf 13221568645) (lf 936825693676109836) (lf 13221568645) (lf 13221568645)) (lf 92487031301390908245950482) (lf 13282196226605860044900) (lf 774698308261478416)) (node (node (lf 44533509398541) (lf 7305793440084505690132) (lf 44533509398541) (lf 44533509398541)) (lf 614467) (lf 8255135803) (lf 954857685445673004)) (node (node (lf 1253513) (lf 9002947946860493013028) (lf 1253513) (lf 1253513)) (lf 50033618231379) (lf 3195211) (lf 8322482272)) (node (node (lf 32438747504683) (lf 990907372917112880) (lf 32438747504683) (lf 32438747504683)) (lf 53332555817045) (lf 927848735823216664) (lf 114358336749616))) (node (node (node (lf 11208417415) (lf 6567779561946705330196) (lf 11208417415) (lf 11208417415)) (lf 33538661720085) (lf 13429788193594314407980) (lf 9664462864)) (node (node (lf 10403094675) (lf 8560235087493820203028) (lf 10403094675) (lf 10403094675)) (lf 12027736550504384708614) (lf 3244301) (lf 95665565597742)) (node (node (lf 14765211796) (lf 8560172046994641551398) (lf 14765211796) (lf 14765211796)) (lf 1744981) (lf 3440993) (lf 738671711876317204)) (node (node (lf 26941055131661) (lf 9002947954557074407474) (lf 26941055131661) (lf 26941055131661)) (lf 942183) (lf 94568939716652) (lf 127552476479548))) (node (node (node (lf 13624270987) (lf 7305676346494193844244) (lf 13624270987) (lf 13624270987)) (lf 11437512784544503480342) (lf 13577312605488510992464) (lf 837753101091291160)) (node (node (lf 10268876933) (lf 801730896981262372) (lf 10268876933) (lf 10268876933)) (lf 15637979273) (lf 3522857) (lf 100063880413238)) (node (node (lf 352291) (lf 97860561813552) (lf 352291) (lf 352291)) (lf 134705007206611) (lf 3482023) (lf 882795696045457444)) (node (node (lf 59926403915789) (lf 9002920942854914785348) (lf 59926403915789) (lf 59926403915789)) (lf 1597603) (lf 100066497790006) (lf 1098993766927073362)))) (node (node (node (node (lf 1597587) (lf 738667308729532428) (lf 1597587) (lf 1597587)) (lf 96218677297294) (lf 15369543845) (lf 113262784806990)) (node (node (lf 5301985295) (lf 7305712375291212873748) (lf 5301985295) (lf 5301985295)) (lf 68723570860085) (lf 134706416484532) (lf 819749696624312364)) (node (node (lf 1261025489527685140) (lf 1062939679261163556) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 114363102478478) (lf 3547567) (lf 14630649946)) (node (node (lf 127005875364007) (lf 1044942872669356080) (lf 127005875364007) (lf 127005875364007)) (lf 1794139) (lf 3441023) (lf 882798994580340778))) (node (node (node (lf 11074183301) (lf 1062926485121531916) (lf 11074183301) (lf 11074183301)) (lf 6863008549520194945170) (lf 7315742763) (lf 7600842263873569800208)) (node (node (lf 79724190736521) (lf 8117450179329202356244) (lf 79724190736521) (lf 79724190736521)) (lf 1663171) (lf 68726792364093) (lf 94565516967980)) (node (node (lf 1532059) (lf 9003074047650059616292) (lf 1532059) (lf 1532059)) (lf 102158438020455122562727954) (lf 3211601) (lf 747674513084563468)) (node (node (lf 96218878664843) (lf 1062977062656868400) (lf 96218878664843) (lf 96218878664843)) (lf 14832845012) (lf 107212585041944) (lf 129751499767856))) (node (node (node (lf 9731907719) (lf 8117306064141126238228) (lf 9731907719) (lf 9731907719)) (lf 12148170917) (lf 130307833233580) (lf 927820696129224720)) (node (node (lf 14161207443) (lf 9003056024455457079316) (lf 14161207443) (lf 14161207443)) (lf 118211393151111) (lf 3178773) (lf 113261777895476)) (node (node (lf 221207) (lf 8707908129171172032550) (lf 221207) (lf 221207)) (lf 64327135158341) (lf 3162467) (lf 801722106659618836)) (node (node (lf 59926403964965) (lf 8707908135768241799218) (lf 59926403964965) (lf 59926403964965)) (lf 1925349) (lf 13087653934) (lf 945863683014803524))) (node (node (node (lf 7453250302387237781643) (lf 8117333085738890510356) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 100617260679318) (lf 7852679251) (lf 117657945423896)) (node (node (lf 14295670933) (lf 936838887815643172) (lf 14295670933) (lf 14295670933)) (lf 1044949476048404616) (lf 3309867) (lf 12483231802)) (node (node (lf 1400995) (lf 990889780730806320) (lf 1400995) (lf 1400995)) (lf 14832803989) (lf 3228021) (lf 1062939681140604964)) (node (node (lf 130303739125901) (lf 8117513256112264724548) (lf 130303739125901) (lf 130303739125901)) (lf 7047258181) (lf 981891933633462330) (lf 1062977064535949416))))))
set_option maxRecDepth 524288 in
private def p17546 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb2615982c8858b0acc162433d85720cf216ac2b505a90e961e183a4862b0f1c18a45118a3e144227bc51f09ed137628f84dc89d71574275451b8a3a146a279c51d09e5136628e84d88a13147428445758aee15d229dc5770a7515262c685488ae316642cb455f8b3a157a2a2c59d0a89144e2ce85128a17167428545638ae2160228bc5710a2d15062c2854089af161426b453f8b2a14fa1edc59307b5002e2c9800a8a87164c2a144cd8b4213322b0c59f0999157e2cd84cc87b7157c1ed44cf8ac60f6a156c56107b5002e267800a851f0ab41474291855a0a421c7c3c5071d0e461e28390860b0adc182433f85720cfa56fc3c107990f261e083c887970f041e54abf85762afa550c17d1541287e15d8a1e954f0aec5534aa585822a92538c42b14e12a2e0bd8a8a879f05c41e7455188821542533c2bf14cd29a615f8a6894a70afc5294a3d856628f2013c407004d116e0bd845a94b70afc52d42d7856a0b5a510c03f144106460bd8190831705ec0c5418d82f606320e3c17f038d072e0bf81ca839305fc0e44abd857e287a167c2bb059d0c3e15f830e86130afc184434d85820d320d3c17d034d068e0be81a2835305f40d441cd82fe073211fc181047d090e0c0824286ab0b041aa434f85820d3a0d0c17d0341091e0c08246848306041204245830209120e7c17f039d0b8615e82e086170afc185430d857e0c321a9c2c106a527be15f89ee955b0af455e4aab88322ab254dc17f15350fde1fb8aaa84df10741374a8f82f62a3a527c181149d115e0be8456871301041c44add8822127256dc90906d623ea56cc0c900a6069256bc55709d316342744ad584360682569c217015a02940324ad1805a0b2a567c0ef150e0b2a286c58d0a192b3609f8152959706840d1800d07ba0642564c5290b052b1e0a98ac582820efa561c4e30b052b060298a0103492afe20b82ce957b016c21582e0940302b4054802085970acc165435185820d424ffc17b006a2a841ee818e8a9b05ec2148a75001a069a2a5c36313fd151e1b5836314010e8e1e283a3066e152c2a6859d0b32154c2a383cd02ba0e3a1d1c139096e0cdc1d143d187820f4255dc5570b1716342c54ab98126056a55bc42908712ad6027803300c92a1620f8a849567140c2904a0591ba28141b08a1486a312241a84ab1827a02340a94aaf934222641b089b886a303941a84aad807608040c74aab87d600640d34aa9806a013c0324aa780860b3a552c0db06a52a8e00b80649543013c0d3423782f208da54fc1ef03f220724d6c2c106a1269e4d389ad062626d22b2c17d0852068a280c5650a012a7609f81589537111c03e81cc9533024c0634a95952a2a5c41681d9108d2a5e50e81d510612a56415883303c620fa512c1ed14490b1e15982c6952705dc03381ba8e3f1c7c39583b90e452a463ca87bf035e1ffa166c029059915460bb806b03750b3620282cc8a5315442944a8f883e010c0c84a8d883a1272271c55109c52a2e01d818a95130df424f4a878a56139628e84e4950b010c0c747f38fe61ff41af87e0945b10ac5164a8388d60ac4114809b04212a0605280c6941711ac2278478879f0f0419683ce8a6702342998053004109be0bd826f141529fe1598405059129f620184bb08b129ee03581b88a07164c2814a798d56113c3934a7782f609a4505c03f0321249e493840b080e282a493c9250806249a13ac2af04e929d6209818e94e70af402a80b105c129c613c8a2c94df104c536c1fb14d700ec0c74a6980e60c22533c141027a0c22532c11314c7008409d816a94c30cb4193865294bf167428045398aca14e252ec0a50191063e0bd818e834b05f40d24a5b80e60c2a516c17d14592966208843894af11ac113847a842711ac0cb821294ab02c418f4a5380e60c322adc55d0ab5294601c80d50041293e24480e50485293605280c4948f0f6c5238458949709541b580cf01dd0b5e212804905ad13b62b484ec94930f6c523c5670b26157a522c4b906d21262013c173004e07dc0c34a4389760f4a520c2c908b228fe29285698b0a15a226ac4d50b02126229ac5350b261482093c12702d528f6204802d06d60b3251dc36301a203ba51cc4ef09c315c42704a37820e129409184af146b13ac2ae858e94670abc08284a704ee12bc285859d0b0d116e209818c81af0afc06b4457885209f402b81a687a7116c1e98456946310f422c40d7888e01f418540d581ae03540b54a2182f609a40c54533829602340b580d502fa00840a58a20800b078c00245058aa214ca27cc50509f115962ce85728a5b164c29a44d189a214b21c4c2bb071114de2c984f88a5f14bc29b4005800a000421f81b889a7134c2b2452f89a614ba517c4590a6a14162c985668713106c1c482ce89eb164c27a44fb8a0a161427d419382f6064a26dc55908cb15dc26d41138226045c010446388ca0f7c231410d822a0444010410b821a042c0104a2d80b6069a251c1bf0435127e25183e1093d28ae514882b03ee25aa514c1eb03d2074c4184a27903a241c0f288ee944b07c40eb896e93df04f40a0830c93d7059c0ac49e5827e0a624efc2c1057e27944f589ef074218324c1ca25130611d44ef4a2588e611bc4c04a2380a6288602b816a943f00f41674a1d83f207bc0f1882a9437078c0f781f511dd) (ReplayFast.packedGroup 6 0x52414d4b75887a2d1e2028b46879b0f041dd848d079a2aec2564b4580d22d125b9c3d9067d2dc6222846096df110c1854b6d83960f9c0d24b6b888e0c325b4c8010f0206c43e04b67825e05aa5b2c3bf16c705041d94b61887a11bc22a4b5f80d210f40c34b5d84f2069a5adc27904852d660178172945f01a421e8a2f030d2d5e00d809696ab034c241833e96a7002411c4b518ac615aa267c2390a12133a5a7c239169b140c28a4b4b887e11525a4c015012d2d1e1658a3f08a92d161d0830480070a34001452f8a5e061a282c20b040611140e742ad8a0a0ab25a1c3e708b92d0620a849b07de117259fc107163e2cf651a811e9677110c52d4b39874e0d3259bc3ef09392cd6006801702012cce03881ce9663081404b4b2f80ce020a596c52905912cae223807d039d2c46220818695eb110c5294a93874e294a53cc069010d27b61b582ca8e6f0dec55f4735890a126a390c0e50912091a386c44308b9000e0008003037613ec11c470388e211522bbc4050aed1bfe146843f15251bde20884a08deb01c40e3433d8906034c19e468b81b6040201bc037059d19e601a841d0321139e0bf817d0431128e0108a0109450e462528107072110b6252810702de047c27384e909d615142ab858f07220f4425782d1064a10b417f467782920eba335c0a10146008213bc4a9021209da1fbc0a507ee086a334c107094a0e3a1fbc73501260fdc3348a7887ef19a41fb872288af06c44f843f78e6a024c143868b050219a4052873500e2087422b86c1045a19dc1fb870288af1cd403880a5043a19ac14084350cf2073422b8669032a118c37a4457814a115c39746f5886a26fc1168a330d3d19e61f383df088a19e2345c66b0cd2029410e819505021cdc21a86f68cd70a04052873500e2087434581cd088a19aa345c0a50e6a01c410e83f7811e04fc1fb466b80e2073433583e707be10d433ccaa1156e1ffa334c281050e1bd40528735043a19a4344467785160a8458881cc8cd301c4052808f0126118c1fb870d028204fc0a781cd0cd60f7c55b86690cf2199a334c7ff086a19a433b868b05420ee44f646f58e6a024c57a86f5023a029439a8071043a023c14083f70e1a050409f8a5d064a1bfc1dc8720824713ac0914b298aae15642c58575095e132c23b4af582de029439a8071043a0654047809305021c3452e832507a2155c286858b164e1bcc1fb813b027e052c0e683df07de29b41238271091629ee21a84b087ef0fdc511816b034e2bd453d470d87ee05fc0278aa100420f9c09d81cd15ea05aa37ac0a5043a065414080a5043a2ca45168b1d0e5a1bd438683270e551bd60b783d10aae143437a4b29864a05bc1e885570a1a1cb437acb270de92946038817f14a11bde51986f6964f04142538276964b2c940fb81f112092c9641e81eb1049214e49d89bf03d2214a53cca790e452bd60bf81c515ea0a622d0c4350b412c8e08c8394964305bc0914b1f894a12b2572c1050e6129ee1f381cc927304ec0a940df81c6037c0b5468f83e224e2346c0ff02a519e622786848cd71a34347866b0cf2113c11682a113211bfe35787290dfe1a1c396844f096a0a840b78a7a8e6b293417d8a808e6305bc572472f827e05aa385c13f05351986193870a8cbf197c39a866306521cc232fc65f065a0cac397465f8cc20c9c32f4b1d81620c8258dc8f9106607744b04b1980e212de22281ca827312dc09c44db8cb61c9419687288177136c05d457b82e215ea571c17115c602f258bc41509392c5617383228a1f13ac287453b8a761562589c3bb02de14422cfc3bb0991144656f859f0989133628884cc962311144c84b0f843a06741444b0d94020872585c2c1057e0eb2584c0b1043916160b180bc8993113c117832d079e131c2ac84c90b0913fe27184fe960f02c410d4b0581062c0e26c852a89a7134c2914b0181ea0e7257fc03d157d166e019859b00412bf62cd806495f7059c0644af985ba0c7257bc14102d52bd606e802095e310740c641c383862bc22bdc469013a15ea579c03f0321154e2a2855307a12bc611e802095df04ec09e802095db050c0b54aeb82820562574c13b01ea055a573c3d115ae04922b7c4d90add08462368210958306f414d8167158120be2ac84650462026c05e40f783d220ba078c0f701e20082572c3d115ae048a263c4c7079d13ce279852a95c7136c1e84ae1895204241c8431588d20c5256ac821105e074c41b4ac1837a086a1d2c0a7019104e609c83a4953f013c0d24a9785da032253dc4c70795292e20c818c89db05041d841b7880e07dc01384ed08b1058625a8a0b08d606dc2b98a5f0a2605841084a45814a086a520c03503210c5604e8314852300d42ce416182c20a422d0c46908f515e62ad857889bb02f426e847a898f131c2cfc5710aa9167620981908b37012c026816a8b33103c21c457b817611e426ec4dd0af5165e00a80648b2b00d40c5459391f61024484458d86be22222c2c57508f116060728489048914ce01c85328aef0acc520455d82fa2b521d1c4a50745147e0be8ac08a3b07b454b43c788062912109c22704250f0e0fa8a9e8607110453d42d3805a292a108c2b1042106ee0bb81ba837305dc0dc42af856a0b4a13bc2af04ed066e0ba819a830f0adc181417382e6061a11cc1790471)) (q (ReplayFast.packedGroup 6 0x282650b8a08985f30bc4ce89bd06d6224a61bc367133530d61ee83e708bd30ce4ce89b706c2224a5c3c1670126054c60480fb0cd5273e06880cf139d209e1b58b7e8817102c5c34161844605821d1c3b70745077e41381de940f10345034a1b8892286a3bec42b0ef9002e15c800a899f05e42674c2396f60f42515ca3f0589289e01a8c3083bf289c0ef8a2b03ba20fa557c6a70d560c9c356494591d62512425c3631095285e50b836111bd1636611858d155d1e163c2898e986310640c74c2f985e22641b28888985f0da41b389a0928b23fc4d881ad12911e1647c81ad12891dc63b88784985b0dd455341df944e077c5154b1180d62c42615c36506b21fda5acc119073924ce3898711064e1c123b8c9330ee124f6204893c89e72d642798302985309e41384a07880a0ffc49d44018802101c2068a068b27164c205840d1341309e23f84810f911d9e61387630ece0d7c3b74c27984e0dac1b087f6984f1f9c1b187de984b11bc3df47858f7a1e143b94c23955e0d8c1b5899a8f0b06b43c24c2188fe126260fc01706a5303e2448c0e97af00ac3b14a1b880a249a427cbd703d6213c0f48bd692d723fc0fb883692c3307c50d896b03b6241a0f2c96103ca264250ec1e1143a25aa60fc9611322077c47c434f81be0d3a5c5c8d506be22fa2c6c58d11210f2e5c583ca8cc31984394428f86f62a9a0afc27502be0a3a091c10702462c7a60ec0ff02b5306e16c8394983301c41024c1784ae234a60ac587179d304e0b883d0982315c42604c0f81ca0d4a16fc2df00b9303616e805c973312045cc4c0b82b20dfc0a94c0981e6054a603c41508b9275e4eb824b126d301648c89c504a6279a601c0a70639300604980c497ff05fc0bd820697fb0a640e7406f80de01b40b54bfb85fe0e641704bf9848a09fa5fbc3b90dc52fd622786ea944b289454a4343877a0d0a08fc105094e047a5f9c3d1094a2e125f8c58b09612cf608284a716792d365a682a897df29ac0c7803501952fb60b480c897d705a40634be995be155c2748120964b05e45924ad795ae2b7a1e6c16f07992aee55d84b0875f1234256434386860eba531c10b14c52f9e25284ae97cb05041a94be380c6032a5f0c07503952b6639684910dd5256e24986e8926706c40d5879291d723ac49981ab12b528a654f8ad891d706c40d788ea904f28a44134b3d967a12b2366c6d106521b32349c11904fd0e3e0318692821304241c74bdd86521c22319c32d0c65218611586588c670c9c31943f987f221845ee893c8b7316e449b885d04aa24325efc05106392f7612a825d121d11de193816f08ed1fb63f681b10ef116262b8858890c30fe44304bdb81aa046a5ecc4a7095d11de23b83d08d27029c19880c882bb09444e941258962163c2758121824a0574090462d8c8618b431b82250d25085e5568a73042d2f5602b81a6904f2f544134643845a190a5ebc93503e220825e5c713089e1c5a3bec05b03491dc63b881af0ef92f1e02b8bca904f23d40eb8826815302a45e34bd583e2076440d4bd3894e0f32091c1230b1d190e11582210c852f4613f8288823f13a4286858b04ea047c12a84ac949329242294bcf891e12b2026c04f009a09fa5e6c16f07a118b611382310c592f2e13e81a697932f2c2398bc8979724ec23a8934979311c44994bc780e2085a5e2c0d904852f0e0b480c493ab0ccc11a89d481131a5c35d848f0d710216044800101091ad619486b488ef15642ba8476978301c404b4bbf892612443624bbd82ce03125ddc031012d2ee624080cf04712ede5db81ef03da209a5dbc81f03e2247a5dac25f053119a60678668973b0f841ee827916ba005c123453382fa14ca592c2b91739128e27384a295cf05bc5734b0f815a2c3a429cb2510a515ee195857a82c30a840b04bb3880a0b1205dc17101752dfe2068b7e95a30ffc5684a31880a28c25b0c3fb16c11bfe0f186fe959705ec5654a0b8446282a109c2b104250c0e2068bb2859b0acc166417782ee0c0a58cc1ff16312ece01782c89763059c0634b8786c62e1a5d7c3a706192eb610e81c686830ef41a04275894e09d20dec1bd16ed2786038806d04350d061a083af82820eba02ac05502d5236e051816a8b770d941b588da8b7316e4128825d13ad16e6469825311450fe61fc89e104ba22a21fcc25304a2237a1d4c0a702d508a62dc85bb07f102ee114809b065a02ec1e7407b80f60ea41864b7f805e2dfa5d5c07103992e1e015825d170d19a624082368aa705bc2a9866897530ee43444ba784c6090a5d2c48709392e8e20e826b031915162a2858696e710741358190968b0e845b98b449743107413584a093db00b44f644518a4a15a4228420f82ee07541078302973f01c40e54b9d81a6120c26744d389a60b225cdc27903411c0e21f8702954f107c5534b9981a608e25cbc31300912c0e1658b03010d2e5618985670a5a2d7a5c9c0331546040219dc4450399002e005833b07b52e46194809d15c52e3e06c8244957f010455f4b8d8052021c26c852b05912e2e2bc847896b310345ac4b89890e1282024c049084a0b525c3c47f042228ea5c2cabb095d2e0e26a852697030dbc01b4b7f859613cc5ac4b7d890e0912561c3270d0908465618498813f027c1084b7b8af211ea579c41915e52de620c8a4096ef) (ReplayFast.packedGroup 6 0xe8e2468614845f31342fe422985760afc16089f5141e0d7c509409b886a12ba00ec60f023e2c2c30a83f507c6004c24d828b0c26007c00e83f1057a0b04304860d013612341d185a90c16073c5918973048e277414689de823f004c15f82c116c90276009839c81370edc3044019865a08bc23c40138c2a0e6c26284c1002617042df8229179e163c2ad858705620af415f83c1095a16f425983b90abe0f2423683250aa1004e00c8013098213141fa83e3093a0aec1608613091e183c0b784ad01360e2c07485b107722fa204dc16f091e083415e82c1076a0dfc56f8c510aae162c08f8b1f09d2027404d8b230c4e17e2274c01d07e2024c56688aa898b16a42ef44c1803217a21f5c2bd0582129425384fa84530fd41f183f107d60af416084a5094e08a459185ae802700642f485cd07c6004c00c819309820fd424e84c5091e184a262c01d07e216a40e589711242074c4c944c1803a0fc42d481cb09821714150870b0bcd130600e83f10b52072c151829f0e16172a00cc39b003112b61de8b0a803300643074107857a0b042f98b230c2d027615e82c10b49026e31286270139006600f8019003a004c2da816f01360aec160810709d2155c56f83b501fe0e2a083c4ad057a0b045918b21020e182a256c1050be1026e04d861481a70af416084ad163e129c2fd409d857a0b042ed8b230bc1026e069848b06fa2c2c30380e9057a0afc04d85cd013a0f2456f832502e205bc2d18c031585027658585550ae2055c09f84c1089e027426282a10c0102e609f81568137007c00c801d002616d40748ab9057a0afc04d832502ae059c18e8a610c3e16aa04dc16f15be156423280e902b6020455c85a7013602e2069c35706fa03fc06988af1616181a2d8c2bd05822cfc59e8623164617d2069cb0b091600741f880d303a20a842d481cb02ae04fc2ff85b109660ee40b7887f15be078c608855481a7098c0ad8b0b049200741f882bf0582178c2e885eb0772235446588a70906034c43f85a91485178e0ad8b0b057e0b0430388d51196178c45381fb0906034c43f4607877218322f1c2bb0bc517ae15d85d10772178e45f8b7f10bd154618d85b68983130404ec4b5096617fa04dc09d0136181a27dc5e3164617aa069c0d3051a08e427d85508a6b0c4c4ac853516bd0a5609f82948c4f0cb441746078bbe320430345fb8bf62c8c31348ab839e082244dc171065a0f2a308c48f134d16a630883f707c6004c0c8889b012616a244dc0a5003200741f883eb043a29140e68b5d13c91d3e21a86e88e97226c45545a998a2082a26ec09d065611a4118843509b916962d28b230b5118462d38c8118b60ccc30882310c26181c21a832b1361187e194832d0c3d0e863a7874d07421d2a51bc435146d320615e82bf18e531fe0b28156961705045854c7381620c8a488c13b01e6055a42bc85704b222aa42bc91110c6093c42b4911849a096c4884c3998720cba5a1c91d166f06bc47248298d22089c3564819903206ac63f4819905206c440c4105820a2c8235fc3dd16850cee10a8aed06751ad6577816b018e022c08646378c6e1ad435f49239612248a503c3df166d249607982709247035c10c44018802281c49283fb12452c1658480d6948707ec0e5495f83a2025a4acc029059119e61358678927700a458248ed927606bc0d888ec927724ec0d5895e92af07bc521492b888a31ca487c24d121d239e49588e7035e248a495c1b10356255a474c8e9036206ac4ac48e9925606bc4744c7f835e209263ec9e1012d31ee01682c898f300d40324c77814e02841854c199832082a63ac1fb173d2d4e1468b53037531ce19d81c900ea0872635c9e10b1128760168367159d20fe052821c821f043c5ea451d952a147450e43c38786079c5db43c38786241c0f9883e930b2614128889886ef0ddc6354c71883a063a184c07706320c22637c053043531b61cf8b6a98d712144e6c3a706a5226e129825904ba226a455c8ab04a2095c4e648ab916a092c4554c6983c6116427c855098cf0f8422e4c6588360b3a623c033188d318e3418ac3958619ea630cb1514a930ee12a890889930a8c264415f853e057a5bdca39065a2dea56ccc3b12b62b622dac5b50b66008211bc0d3046d2f6e5ed816a97ff315c5ff4a19880a0ffc2048a18927b0ffc49e4c5f881e117462ec3e707be10e262dc3eb07c610e262cc3ed07ca10e262bc3f307ca1172628c3f107c6117260ac025010d2e1e21f845893b307f461845138a2622ac1af88a48a270dac1b089d88a17105c386415f846a129c25a8c150a16144c0af4a99970e2a621bcc48506f2126a0a3c14718a1313e1ce82d9189e0c8262ac1490531314e208849a98a305140104c4f82d20e52626c1490765312e0538320869b0e4c1b683a7175e0fbc1a64c4981b20402623c0db00412afe1c18abe846f120c11b4c4583fa12da182c43d0609310e52083dd153d3106595831e987f0cb45724b6b80fa2daa5abc01116ad30f651181a8946f05b451b495b891a256a61dc7170dc2123c38a4c398a82149252bc0f501fa2802255c03f0315084e21a809b14ae1404109447b865a28e42ab85590b1615d425584cb08f528e60b8832d07a10d2e1a583b2942f102416984810421162627380211402013c10e44c38b12130a076ca3901d9))) (q (q (ReplayFast.packedGroup 6 0x170e0bf82150fb200c402783e587ca019222bc1eb03ce173c22b45998b86279a1f1c1b10fad0cee03880a502fe00c41f1833b021a30d45ea442986460cca207c4290b310cde20781d116e20e420d4c1a9066e07442e78bb70bd607540f785e111e917ae19b85cf176e06a40e8891f03b2178447845dd807a2f022ebc1d1123e07642eb88f0835306a419b85cf0bba17a60f7877e8bbb06a419b877483530cdc2e78bb703a206a40ea81ef0bba23d20d4c3370b9e2edc0e8891f03b223c40d48b428bcf2f0447a45e5923e07645e088f08bc7245c189891487230e440ea81ed1035177e096806e8bb30bec39e43378bb20cdc0e885df0bc331745cf45df8bb207ac0e981e703a225bc2edcc350b310cde0f481eb03ce074419b8847081e2dc22ecc1eb03ce17642ed85df16321f622efc1eb03a6079c0e8846312dd176e0f581d10bb62c642eec1a911d9176e0e981e7036225b22ecc1e903ce06c442245d780622f020d4c031009e2e7c03883e70352071a2e9c2fb1231174603780968b9f074423141a982fe00840d48143047a0a622e6c0d900410f0625c84bf132507760ee83c08b97012c5ef45c9909e25ac4d945c790461a3c48145c591fe20dc0f989888237037408d41dd84ba261207bcad5010203dc47f81dd12c9170e12e88ac8b8310fc634455181a200942a884df01dd16fe12b8259113116f612f820a8b6f02940b542bf8e960afc42c45b582ce0c8453345b18b62097c2da89ca8b6316c414889f08b6b19e44f9826911660bd44f182d3805a0b4a2d8c7d9132206bc0d885b112a6247c55083dd148116c60d781b112a604c448f4229923e16c412889cb04f208a22d8c02d05961484281822904e609e411b89ca8b5f00d46384229845227c42d7891f036226422d7c13715420f7402781a114820fdc5544131809e00d40bf827d0b62310c2d788b302620194052859a8b5f16c414889f104f2272c139867913e6095433485070a5216ba2d8c279139609cc33c89f3049209a445986690a0e14a42d782fd13e116be1fe82f513da278a169c36b05a62a1c00f45ad803604022d5c14b02d516a62d485ab11b20d9445e45ab86b20d6c46145a9971623722d3cbd9146a04122d2c07902d5168e12e88268b3711e40b543d787d22a7c13f418787b20f5c0c3800705a916261ec84988b0f10941ed457187c210e22b0c1fb1515157e02187368ab70fa42504555801a06922a8c52d0a862d122a2c26104f20a22163c02d01de2a1c163453989320f6453e453584aa285a00cc469064e0c5429c80188a6703fc0ab451f97521a02129c2530dd5118620b84608a0300345a444a9814e0cc454b8320821312a408444fb80622bf2274c41314ed139e2408403097610fc24c857d0a6e140c5a9441188222e92267ca4f1899094e5fb86e480b32264442825310a9015602c8054899b01f422381ca857f0afc49044c5815e0082260c08f02a512ce04a808d02250ab615682d4867f034419f43ed87da10a4213805d004112be52d8c4c868f0d1c24380e68027004c35a44ad80262c32252c013188d051e00981468947004c2c4449d8026295a23cc01315dd070e00981c288ef004c251446d802619aa078c01301e1117e0098a5087eb004c2cd43f38026147a1f8c0130a650fae0098a64821b004c086410b8026042a089c01302250086009802081ef0fac0e980f687d723cc0eb882087cb004c4f08a6287c7004c0308c6b018d0f3625c83d2878b19a45598ad0878330ec47b43b9819e120426743a3880a14d21a5c40d127905160a2834a8583004c10683a314010ac62348476853b04ec6044235815e303210bcb07042d076e41581db1039088e09b8064844311ac5418501003105fe0c0817f052a088416082230bb20e8c1dc8197030205f42e484b505620a742e18235129d0ac61d1819708d60ac40be828718b2175c2d68435094e2c9c39c84cc877306040bf829507ca0fcc160845f07720e8c110846b05820ac40c0817d0d26088c2ec85c90b9e12d41e285d7094a15842c5843517cd088e11083e507e60b0422f822284430f941f982c108be0e8c0bd817f0ba608844b04223874605ec0bf822287730e8c0bd817f0bee171c111c22312c10a7614e85c30bca0a842f6429d853a0a7c15185c8853b176414e8602875f25ec14689648747139c2ee4391903e075c478433783a607a441642c182f605fc62b8204857f095448542bd850e127a15dc013153108be3308724845310a4550411f97ce15141c84107865a18c2069c16702ad027661387cf09061fda00fc4090595007622e82048027183c00f801d0c26041c00980d307760f242ab858b075e0a041f5401f8c26041c00980d307760f242ab858b023e17c200ec613020e004c06983bb0792155c2c5801d07ea007c124809d0486047c4f285ee823f129c1d7409d857a0b0459182850139034e08f8013020e007430982bf058218146268629076e0f242ab858b01a5047e30983a30027004c304410780261824307811f0c2a0ee45858229064a0fd41f180130936184c15e82bf05820eec5068a1506260c6c08383370c31041e310861b020e185c1e083990b6d08a61fa83e30026126c30982bb057e08a41d189f68453007415f82c1045e0fd41f1801309360afc1dc82c114220d641df82288783129c1e643b98c26) (ReplayFast.packedGroup 6 0x1c4a2f1c99f09e624121e2c9a512960f144d845e187de319a1e2c969078a26aa2ecc0111545175e32c84350cb5174e3be842b042d173e35684350d5d11062208257049622a2220c9c904a222c21dcc995132e258c4c3897913420ad422083b88b8b096427944e7849e139a244cbf50d290f5e24483d68a6b0dac29a45c381522582132c03f04c907b60fd81ec832707ec0c945b7890e2e9a208c26308210c5619583148b630e9c1ba83df061a006c1f083528287050c14c41c38302070a2cbc3710e690ee61fe828d077114c612e85311129155611286cc8aa3003c2cb454d80622d24032454b934223ec12e888887c71ebc1f1877481e305fc078815288a72d44229426584ca2e3c1f0819083e30d740f88a028a8305fc236453f81ae080a1a3c49f068e2c5a176c2ed04e101e603c81ce8a3b14743dd41ef940a07bc2a585a88a1f2b1c55c4105964e143c08241dd81d207721f2cafb07c914f651181a48a6306b4432452f890a09c2291c08b011e008228ec79103561dea269cc0f07ae0d4a257c0f301f60082256c4051456115224dc6930efa2c8a22fc35d0aa1115e0a08af4886f09c45668246881f0ffc269843687630ec41d9836d135906360c6818b07ba1552206c3dd07d2126a1fdcc3914fd0f962db8a28878b110403583130a5e2e5a0f2c51d0152079454a43c3910e09744c94391975e16320f0c0a90b89076e054839103b607cc0f088ee83b702a40ed439181522c6a19dc0a9078623e441981f713210cde23680c4865f01e40e6430f882629aa17bc409081a286c49f42ed8e420e2a15cc11302d50a8e51181a0845b0dbc55341d3802a074a114cb090665086604781ea8423062c0c6800d045107c61b385a883df16a41b58a0483a700340e941ed80762f020ecc3711741075e1b0836b10a10756406881706be20420e4c3df1755064e63a83df14d5061e03a80b282630844077412b825605aa054c18703a202a4545818d0b2a10640f640a9826202a40c381d1032628940f68035031e0f7c0e481cb00f22ed20c9c1310152061c0e88c31144e003c0c9413183a2061c09880a9107e07540f68035043a059c1438afc83ab097c10e821902ce0a6449540a9830e0744555803b14ea29ac1ef8131015231d40f881d503ae061c0d785b103b225b20eac1d503de250c0d7897481530f7c0bf80a9095a08640e6823b13c9064e622819283d32ef40a9419383d2064a0f6c22d03d907c60f881d503de1ea20f8c7d903b21e720f6c7d903e21d1a0f4c1d503da1d020ebc94103b2254a0e3c0710532071a0c9c79d03ae1d1a098c18703a204c42a6828108b504c609886430326061c0e881e9144a0a8c0c5818d001e00fc1ef8acd03990a8e0c981e9144a08540c381d1150a04c451082a3159a0a0454d8a2d08520bfa151caa9050627fa116c1ef03da1d4a0f4c18703a207a2114c3dd034d07a620c8c31031a003414081e8832704c40c381d114d62a2c1ee83df04be18b414089e5034e2eac6374131830e0744151819303a208a41168131018a118c05080a316da2892098c18703a227fc1398595049200d46188a850b5e288412f813103e221144248843101621041b583c48327061c0e881930547104c17c8bee832707b40f781d5030e0744114822d0b9e20c40c9805f177a288a0c9c1a516da06841ee800f0502064a116c229030e07445358a8b07ba0a040d1422984520bec0e88187149a05fc01d80a514d60f741ef89e1148a07340f580570e5d08ae1be839c8453061c0e882290456310c14089fe8457061c0e88a8504521df417f4229814a031c052818702fe074401d8a5d13fe2fbc1ef89e1094629140868aed175507ae0d3847903cf04340b541d3802e128a0d4c14f02d5061e2e7818703a617a40e98775030f061c0f781d503ce00c40e981d10352030c23185e6835306a40f5883f03ce06a40f580a9045507ae0c381ef03ce00c40e981a902fe074402781eb014a0bac58e822900e20cec01089351252037c116892d06260a8c17e8bc885470fdc37682a30e6508a60d48a4503d7079c01881d11782061c0f781d503ce00c40e981d103d623d20c3c1d3030e079c061803103a2118c2f241878352061c41f81d303ce08a42eb422b8062257a0c3c1d3030e0bf448e418783ce00c40bf81d30452247c0ec88f100e2013c01081a9042a246423981d107f608ac05a80df05d6246c58e89150572108c11689170bc610f430e832f0a7a1344296818707b508b60388447153612bc187422b83ce05fc0e98229123e0764478804f0352085401883e48453074c48c81e703520744114891d05da2c7448a8b3b122e178c115840f11c908ae5cb85310a8208ac116832e84532cdc114833b148908a601881eb809e019414281e9986a069a0f3c1e903a617640e981ed03cd07a60f48a81035107a60e98bb7066e07a40f681d30e7a0bec0e981e903da2094410847510c107a60e981e78eea0bf40e9877503a62edc1c8844503a2079c230891283cf074c48e8391103e174c1ff8475016e2564291853f065e0c4417580d70bc5074e0f381eb0b9e17840d485c3014a115c0f581e703a6173c4b781e9108e08a44f182f105ee0322114c7d9081a02940388031009e128c22f80df116627a41b082288b8707ac0f381d30b9e25bc0f488470352170c2f0c1ab12a5)) (q (ReplayFast.packedGroup 6 0xc4418541e1808e0bf40f041ad808e0bf4175818f16f2002c221855106162c740ae894483332dbc0054047808e002c063818f033229041ef8c768333002c5f58bb10752031c0508206808f011c1758175163a03de2f68659044e18f2023c2fd0562011c02cc0a7018d011e0c782eb056201642ec8b1d05ea0a240058047073a04641ca83d701ee136c11480610cf212840cc8415035901660198058808f0bac1588047006a0166032804b0641011e17582b1163a063c144800b008e136c02c8199035b214c1058106833310d439184a50d0901662218c06808f0bd4023835706220bac2c984db03ba152c02c8603059609e421a84310a4206b436984d111fa238c0cc82d48563063c0058175018e028415882d794820f7c18542b182ea031c050800b040f035c5b781df040e2aba0bac1750b4d01860308c2e81ef2c74269839480c30e9c2c64047878a00b401488068017011c07b80c701422a040308bb105fa002c0c7860717fe17f41588b7914820a661ef829885632514158820a808f011c0c78a4107be2de407b859500c205ec2fe80c701422a045d882998412073c14c823d05110ac6540815d8d7e2a7a023c0f705fa002c1758c0315020bd40c780a9155e082c35f8a9f008e04865038c0681ef0bf400580f7006a048411882270bf218f2090c5d90aa2196425185ec81ef0bac18d812101ee0bf4005818f128a2ad41448279128a0b5c1588231089211c4315865715ce05745e442b185ae08c431586570ca6175c15842d78e46196434282890e5209e460985b90aae122c2528bf082430bf4005818f0a6103de17e800b01ee00d403285cb024205d65308bdd0cb1049610585fa82431c8c118865681ef063c17e800b05d60c6c29885d905ea03dc17a8b93156a0e1402340f7851203dc245865f0bf60ca4631855509622b042c78b7d09d60484220890f123903de023827906520fe2023c34b016e2062005c18f05ea04944d88837133226a41ff8029059201a429584d9001602d454080c7010602840e885950b9212dc07b400b85ea266441b802913620ffc16485210a5a13444d4806905d6268c211818f0bb20c9c01a8b7914822aa403289b307c22524023843d060a05d416b800b073e0e341aa89ae864f0bd40f0c18f03c20a2447f8945156a09e4447825112f5049617a82eb024a0d1c1d182eb1806063c6318327045e10d439187090e561844252c16f086a122c091871b072e127a1a3c18f05120d1c09280c70142018402f82eb02fe11b42528b2316010d1e0c78b79024a031c0308beb17620bac601822f064e05fc23683471806180c21a8709134e123c39543278dbe1b9c19386e4824b0bd4175812507460bac18d83288747267c41e89ab134a0e8c4df41f384b62422092c18f16f2183c17a80e900662ad403285e709b6172c631832903e61e1409285c51209183e0c78b7905d6077418d8c630652183c44a80eb0451183e0ee83290c060df40ad460d849e0964486460b824205bc56b434b8152239c4748819069601a4304c93b12b1180e30189048b47266447f89b50b46223a303c0a910510f0e1e188f88c0b181411282310d8d181632582270c7517ee05485fa8a631b9c1188648835b07740d685311299180e44a825d138118063158685065a1a0a0eec6e70c920cb4372405983ba01622f5c923032d15562f585550cb117fe62a8b6a8be331dc06345cf93f20d6c4fe45af960e2a6c6394535912a27044c0899f097614d22d3c6570e0e0cac39142bb86ae2a9a083c6ad020e1aaa0cbcb6b18aa2caa0c7c2f505f6065c0bf818f0b4e16f41058269050219e415d819704162aa463c85af03a617bc2f6864f0be218aa2d7c2eb0b5e06bc4ae895512a20b4c43645a7831e02a414085cf0d5e199c35585a70d35063e17a818e8bfb11b406345e3886a1ae20c7c17f032e063c2de820b0cf209a417d82bb05f617a417e85f505d6065c1058c790b5f012c19083288583264c443836b130d063e17d85e3144217fc14085e3006a097c4ff82c1031e0f7c17e85af144217d40cb85fc85830fdc2ec82c10439178e17e81970492178a2ffcbb102a517f62a885cf039607922f1c33b0b9e178a2fdc63104621ab22f1c8530bc517e62ec8551094515c61f4857084531c4432a832d0e2507860f082288bcf179c4cf419785f617e4513819702f60aea2fcc19707ee118c17d817f1762031c0508505053208ec030846c8bef17dc11382310c8d17de33282250db117d64cf898113820b4c44a45ef8bde089c11886448bdf1b5c11286628bd7089c118863f064e19021e2c835004a2222114c8ff09e626620f9c83d120a07cc4c7419785020f140cb803513b1065e222819708ba317c1ee8aa10bd617bc11489448bd7136c40c80b70c9e18ac32b85d70b4d065e231844503a2092422e8c5f07ba105c2f18aa105d60bec4a284db06522c7421a85e70de61b4c279819711c50f1614085eb006a2aa463c8ad300960f1402885ef064a17ce19085ef09b6318c19485ed0c9e17c62d386568bdf17b4327862b15ca195a2f6c22504621b4a1e2c2810bd631e4025825f04d219e4554841905fa0bd417582fb0e1a0c841e285e90653136c2eb84350e120ca439145eb8406076c318869b0d561ab461f86668bd326644bd89b505a6223a2f3c947035a23ea2f2c715086a) (ReplayFast.packedGroup 6 0x2afc03a42b180222d6c1f48b5c848302ac190421786c2240203ac075038704dc00541bf80c6002a0d6c85516fe22220c9c4cf048104860d5877880eb317c03a4119960a2caa08bc1af0f2d01d608b86bf00ea0a1408c820103fe29142c94119822e01d4078c0c5177a028c05080f080eb045c2f086bf024201d4100841903fa29340628bc3177a028c14d8289032206940088bf880eb04840c98289022e024c1018045149a031408c844500ea028c0e181ce8327045c0498117023215143b84119949a0462090c1170242080421b81e882430a0408b86bf07ee164a08cc203018a2ef4222807517f9045e08b8285073604d409082ff145a0462090c39b0d7e0ccc17385a5023315e40f84117822e105460381210e1a1114135828103260ccc58383230ee1045e08c8201086e045c1cb81f0822f046421b8419022e1c340fe820105fe1afc224821702b6128c1da831f02ea0b84006819104be17a42f7849d0bda0f240d686588233045c17f811915821df43b84119822e0bfc2f081d105da0a040df839705b20e4c0ba83a302322cec29f411996c60efc08c41bf822e0bfc35f817f073a1dc43be85d300b629cc15881ff037e01140f542ed822e064e17f8a2d0ee104660c986e0822f045c1408119083207f421b870d05da136c14d42ed8d7e0ccc0fe8b070832064400681a5002208042f0824500a209fa08cc1170666178435f811915820bb416c839716461dc413c81a518aa307a176c119022e0ccc0bf89e5027e09ec11e816b0e1602ac0ff839d01fa011208cc11705020ccc35f82ed02320b64591858104fe115c0d285a70a5e0eac511445781622bdc2a542ed8ee20ccc35f839d05da07fc58381a50a5e115c51142ed85ce0ccc2d385a11815045e35f82ed022e080420c84370b1d045e144859905ce0ccc0bf85a51612045c2d3808d012a12cc010839501ca24922d3c2030a0a2cac03a84b68b4b068c0d38a230b4305042a542ed85120bb42d081fd04be0a5a2d0c6bf05da1666560859383461dc2176c39d0666178435f80ff05da080420c858f89461c3425b42ed81fe0a7417681ff029e2c1c61e877087570eac57a457984021dc22aac75d04a21eb22a6c1b10eed0d6e4cd89a106b62672018c03105fd152e5838b6b18e50d76619835d186d151e0168756866f2ef419b81528a5f1afc19984b7015e0692158c0fd056113ae56280f089bb023404a802089b7059c25b44d3849a011c47b44c5826a312225bcb15066512963ae87b10f5a0b4c3e044a382ce054a19bc0f501fa0cda250c7ed0f6d10de20c8a7682030fe4080810d01b209fa191c77d0342014c191429d853a10da055c0ab09890e8e0f08b8f0745127632b87230d061c6451b872488ef2b1422ac13502a50e8e1d18c0488a305340b543f9801e16b203dc07b02d50fae086827e87af005c5ae43c598561f7c1ad87e6876f1b8c1db86e487732ddc6078296835b10d45944193835a064c2e741bd981e06f42c043a38c1a275a1aac283001507be607852f06a507860f081ef126e096c42e434b860611520ebca090a8e235c1af88c083ab07540eb884b10990d1e03a85a485bf264c4c884b91319045e08b80af05bd0ca60148b46864f10fc5a34305877a294a181ca3f05910b5e24e815485ab10142288a7e858f03cc1f842bf80761672158c0f508ed090e02c824285331a9c5e685790b41087e058821e85271efc3b981f70e8508be02c8246845705b426e4207814a2f820f9c059048907c6563815a83df096460b41e18b3224620d6c9fb09e624c20c9c4f3125e0d7c49b406590ae0afa028c16502a500c652a8aac80170bf4005401d86ce240a005c2f500a2002c144401386220122005c0130016024c0288013001600c4032817f0aa204342ec801c80bf221c4c9825512ed01360f98854803b012c018872f009a128c12283ef07c2073c520801c802705fc00581ad017e017c0618031002501460c9800b00a202fc02f817f01aa148a0c9c00b00a2024c0c941d3805a2b3a0c9c05103260fdc303419380a2002c04980510016030c02f83f703a62fbc1ef819304be19e40bf80bf04920784066801b01be24442fa83b50bd216342f283bd05d60c3418e8207045e318c16384350c161c8a0f0c00b00be148a0e9c17f001602fc01881d3003601641f58911045609c20e9c17f0a46002a028c00b03c20bec0f78281001600c4032804b00a2074c2f941ef85f607bc12f867903e1081e4ca888908460ee20f8c00b0062019402580510bd20c840ba41ef85f6002c01880650096013c028832102ea25120f0c03102962bf20d6c54d0015066606a8100831f07bc2d4836903e105764448359112104965d783ef1399031e12282930411016607080dd02d5002e17d800a808f095c128897680170bd409280c701420164005818f05ae011c0928a810332082c3034125824a2aa40cc800b124603da092c199024a011e00584430be20bf40cc818f16f2011c00581ad02ba23aa0d6c2eb0aa22c745b74199833206b406380a115022ec405a80471332002c0c781e102f600d42ca8a41053217f20f0c837005223fc0f084d90a560c0a0f0c8370b92082c59784cd12c906660d680c7014201640cc41ad8aa2011c4cc88370052002c0c781ad13661014164852109a20bac4d181e114822aa41ef89490092)))) (q (q (q (ReplayFast.packedGroup 6 0x145c154423b8a1e0b22115c02d0052205a0f3c17f066d076e55d8bcc82c7056c5ab8244827b19f438987050e2a08ac32a411b86b60d6421441118f9a1f0c25d87ce81f703ec02240dd87c20f741eb8b5a815f11bc1a540798ee215c462e80af022201e40b484a30066046c2ed833b027a0a2413f8b8f0e162f8405880dc827b059c22a411b886e082a03cc7710ae2044456e80af18ba0874062811b0512090c4f2816302d604f403c850503b618b417c82f305d204d4190841682c704a4028411b823604443b88571050a08ec0b1411b815e1dc42b88111023603e4144816302ca302a0b1c72f069d046e0288acd073607cc5e84111815e1dc42b882810222031408d80ff0d1a30740288939053a04f452c8387008a0fb208dc7710ae2314c073820b06760be4174813106420caa088c0af0ee205fc25180fb01e609b401980ab01ce082c19d80dd86560602057c0af05020372057c0af0736046a057c7710222079c0988167015e055c14481630982024c41f84a918be08f45574163826205d43b88c5d04a60c6c182816284a70ba43b841638ee2317418d8a93189d046e0888167015e055c3b8857115ba317403182f905e60ba4098817506362a4c080c767045102be088817f007200cc057813502020a22057c06d02fe0b84057833302c504463b8857115ba05fc10e811b022204a401c80330512039c11d810d04f60d5c04680710c5a14ba11dcb590511044608d87710ae22b740bf812f051209ec088811500ca148c0ee818185f204c208dc7710ae22b740b5872f035205040a581f30a3a019412940dd8ee20be406e811b016202940b1c175026316843db411b81ba1dc462e811b0bb62e7c2e1813109520a6208dc77118ba05fc0498437012a081459989e5082208ec05582b881bb0a1c3b88c5d02fe08740f380c90302058c5588437012a0814599872f13ca044c20880dd02360b7415cc1750fa61edc3f785f709761fc20b1c0c9043a1dc462e85db173e058a0c0c77118ba09b413080e713ca2ccc10281638b8604c631681070f6d00c61cb80308117058c57140418902033c098403382fe00cc031800b0082022c05080a3014a11b40c080f301b6126a045c0c50116052c15c40418082150224dc49b0511156e031800b01911506031839c899f018c00580ca81eb0dcc345404181fe05fc031800b01ea0a22019c041007200fc10584cf007200cc0628a4d007e003c0068be116da31743b844cf808200cc01c8bbd17860ea4526803f0072077e0ef82998c0e0a62020c0410579079e17c877081eb03d407e846d018a052c04581e68533018c35786ad0cce1aac5578298837710fc0dd43a5837e0e92262c2551771012e02580b288a307a414083f708a204fc1518bb50ee111461fb80c10b4a114412f8a850c0e1292228c27100b2091c1f4859282b31f5c0d78786814f056407980fb014d105e55785a28783105c03a438f897230821a7c1f304fd0af603a846283ff12f41e089c281e326ec25d89bc811f0d944684063811e317407880930bb60c3c09a839b05f2018c0648a5d071e2f842e18aaf050e043c0f0869481e303c45f1410f8ae21bda078c2f9011f018c04740a78a821142047c1ff01e20324047839907360af405382cf07ba043c3b840a7814e131215ec0a70146024c1cd8aa70ab62fba11fc0c10b5507fe09a82ef03d20304049808f07320e6c0978b670e5e06a409d8141069e0a1c0c58285047e0af40ff80a9099d169604981e88b4304843c6459982ce3102285c50b0f61163e5b583228b0310fc2a24579910e262c1b08986842f085c47d423d82fe170c23681c7047a1bd22afc95b177e1a62267c18f099d0bde17b892680b705f402d80208ab70f745fd454d87ba156a2a5c7ff035e1e52297c52f0f7d15162018459147e28f2204c40917050a0e3978157027607cc14182468a7f00ec0c841ab8f621ddc0d587888a5f1e643d787c1078a1eb2287c0290e75142e2a687e289cf1fe40d787908497092c4424047910e011c47c44db807217421d7c193077d0d661b28359137107fe03281ff075d131626282fe899f1a7435c86bb0d2e057c35244c5955a1dc21d7c3af1379127621b846288af003400b82dc88930e6c24f4367930e221c1b3898c886f039c03a838116810ece39a83b2885326dc1af89bc882b06c43ab440b8dca1b841dd86ea830f08540c342db85b60c821f2c8db0a010f160f184e6876f02bc57c431f80a60c7a0c0c1810b9907ae0be81ea8763024c28742ad856a0ab2087c10f07c905260a483b0875f267444982d312fd0b7616e8240865718dc319863506561aca1d5c47902b10b8607e80f50041086e2a58c550b5d039e073846281cb03942c641ff876e1b82073c0e700ea0b84140821b155607fc57f82710bc21c2c123837b1221086e170807502b6157c17080e70502178414e40e780ea0b840738201154e0dec0ad40e780ea105c22e84450e160b84285820315fe0eac03281dd06f6039c36e83af043618121d7c3af13110eae03a841708ba11141018aff0e160b842f081f302ce0dec0ab41a79446069a099c13300150d161e287f2861b016411f407f827a01fa171c40b135d086e069821a81cf034c171401b8036039c1a2830c864728b4639832287470984262431f842a0682171c2e308510bb607a83f085c3) (ReplayFast.packedGroup 6 0x12ec10c840304be0adc21e84590ace01ac44e8179148e1d8c21082eb05ba22dc15a886a80d709ac1348005045612ec10c843d00d600a42bb406b849209ac134800504560864024825f101206e417c8814806f09ac1348005045612ec10c8249006e1204035843d000a100c5538357093215fc2b4845880d709241358269000a08641158037090212ec4468403154e0d5c24c857f0ad20f4c2388473119a0bc4464404b85760f1201bc41f04d609a4002822b09760864201825f0492228421e84590ad6158c01b847f114a2e043af4037883e100c24c8357006e1d7a024c26b04d2001411584bb0432097c124804900d6012c20f8c2d143e29b41ab808f02722284452843d08fe0b3a025c04904d609a4002822b0976086412f8249009629bc09688a1113a21cc4428a310ace14dc0bb820f041a219c0ff875e825b05a40e1875a809701ac024803b04d609a4002822b09760864201825f049208dc0c78277170e05a42b385370a5a1d7c4508177162206fc121820d0622012c0a7812c848706fc121427790e621e40dc8874846f07ec35841b9856612040bc84bb080610f45188a470ad6158c218849682d312ec201843f170e159c29b850302d1063e45488cd11020a342e0416989022d4a035c26b009209a4002822b0976086412f806b083e2a9c1ab8a6d011e1caa09cc4bb09020f14167843d10f1023e1a5847108e6023c1e288a305e222a2047c87b05e22202035c0050976100c35881fb011e01ac0578c2f02d102be11382310daa0fdc32e406b90e62284442843f00d62e1c11384f90371023e00284bb0e5501261358269000a08ac25d82df154e02bc02482c5185e023c239872a811f023c45d404985be01241d383be8093097c15c829700920b7c1358269000a08ac25d830b154e001425d887510fa0d7c38b40af84d609a40028049090205e412f82b905be2a9c180822b0976100c124818f076a0bec1e2849910ea15f415985030a8602bc43e8b99046e2d5419e839f027229a4529854f062e10ec286887707b6109413b42fb84d209ac11582df04be0ae4024818f000a0bec1af8309015e21f2184c26b04d2001417d835f056601cc11582df04be0ae4024818f090205e4553803b02f610fc1a28a93074e0fbc1848b3906a6044c071816a868b09ac1348005045612ec10c840311220b9c46382f903ae108c2388a4885f709a4135822b05be097c15c8049031e2a9c0028403049221d421f828d05ce02bc45b88bd164a108c17c81d6831f2a9c00284bb058a063c1dc82fb10ea0c2e146870085f70d9417d8768858b12ec38b404985be2a9c1358269000a08ac25d821904be22740248717000a144c1b280af114d012615c8873154e2274039803b000a100c0bd8b870ace15b42688529058a144c1b288a715260e9c1a683e714d2227c1208311163a005c02481a510cd0b16553889d000a100c16242df86ae08ac10c826b04d2001412f824905720c2c1a58345078a0b7c440847305f221ea1a2c26904be09ac002822b06ae0ae4185834b043221cc454843f06aa0bcc1a2435588e60be4451430b84be0ae41ab822b04d609a4002830b069705a44424345895a2272185c25f04d609a4002822b0432092423882df03861d7a16fc3570976100c24084990afe15a41e942cf8806114c24c42b983f6111c2ff8baa8457070c11542b5856a161a115c2690ec1086613480a90407070c3ae41a18fa2078c3cf41878eda1f3440182d30fc905f613e82a282d30f14438412584f216da085c5b106ea0b3c0078011024901de03b80ab061503e61248a8e81c30d54514405380a6061a06fc17d0431031e07080c6818705fc1d540b78416080c23184450782117205acb0908562c72057ca93074e0fbc18480df06a500163b7800510c60bf446f81b1113101ee11582b8800b00140b48594800b001417a88c2800b226405482fd11be0ffc05788d3016a2384238807b0456030c0fd88b511062d2c2b38537000a06bc106886f18860a1c554407b91320bf446f80b511c211c41ff80a9006a05ec164834b0a4a10ec21f843d0ad2220c46783d3035e01f4005886f116a042c02784bf0342237410a807a816b0bf446f83ff113202a40fe82011106205c11582c90a56136459780b5086d02be17e88df07fe226405480af11c207f41008883102e019c05b8608815f0bf446f889908ea0ffc05480af102e08ac05b834b07f610fc21e831101f102be17e88df113211d41ff80a903f622d4441843f169602bc2b38537000a06bc106886f03ff310c0b4c287001503e646780d71105015e0298057035101e607c83970a02052c26d816917b609fc13e84fb00f103c616f81ff01e109fe1348a8b04d204f2132c9cb0972271a09ec135051205fc09e81fb00720234086827f0e16099209ec1fb026a14fc1ee8a8f04de00e40a8814b05da14f43458b0700160d1409e435b8152171c41d81f7137502461f5827f01222f0a1acc0291605029e0f48bbd1786029a1aac0a50ab50cbe5d5832f02a50d3e0bf8acd15620254085433785de0e2a190c44308c10c1617784ce85bb0d5455042b98592021c292429d80c610da14cc3a716d5094e202834a848b070c3e7412d835204b457e42438bbe15420d0c1a106aa310a043c06709ae021a08bc117100101361e185bf009908f637f828d09fa)) (q (ReplayFast.packedGroup 6 0x16e01c827f00c601040cc404f800209c2024cb1d099a0c6a009c05b1162004c42c81b1110d004e3b08069009e01240094069910e21a402d81af1161016e17e87608093018c0058760808700045474041800205ec01d846d01b202fc06080a1095606441ee80e100c60244144402583a2009401ac001151500960e885c3040e31740e885c3014a028c05f80a116da1dc200fc00108b5006e055831c802700d41114003812604f2000c0490386000412f826b04d2061c1478049038600043ec826b1006097c13487fb097a061c20f800314da056a001c04903861f641358803011e004c12487a9051a04e40a34001811e070c009825f04d6092400087db0902100c0018aa706ae006c3ea84b9078e15f428184c50516007c021879d0f5e10fc05a847308e21f4c17887d6803f01043a3401b851e000e13581c30002004c12f805a8003023c0e1801304d2092400180010902100c25d801f003600943a481f9008208f41b4879f0fc20a6409687dc804b30b40ad401f805a0dac00f401b800212ec04781c300260924169801b004a1e7c0d0828d028d009653681fb00e207b41ef83f70395006e11680028003000c009808f019e070c12f826b04d2092400d8111004a107c5538c2d14da0d5c3e087fd0f5602a425f82a90a2a146429b84e30376000407740258fce101401280a9094900961248c7b0a56146c152401b8eaa07e40ad8c2d0fce01ec3d58405143a2e343fe806905321fa2001c013011e033c0e1825f04d609a4124809d01ae006c3fb80030eaa009403580ef0f56137c27085430a4e2d54166839f0fce2dac14787e908be1ff2001c1c304d6004c04780cf0492044411c85090a56000c3d58a6d083e2ecc3f34003819e08e428384e303c610fc00180ee8223023c0e1826b05160a3402187aa803709a413581c301ae023c0098249080612ec020801a81af0d5c5538766803712ec201826b0386097c04e808f002609241e284990afa160c28185430a52131451e828b01ae1d243a68741051e0bbc5aa801b0741035e04781c300861e7c3d182f3051e0bbc5aa87a70f4a1e841cf846f0e3d010601280408087010c536408f83860124009825f04d6092406b81690f86044417982450f8a00b41b5808f003e0c3c1ec81d10aed05a612f81c300921f3206bc25f038601243e68169051e097c135824502ee035c0e18049002609a412487c5011e11443e28245097607b43cd81e30b01023e1b584bb011e012c3a2417784be070c3e1416981ae097c13582450092004c134816904ca271c1b4817682d3035c024826b04be0914009826902f2276c25d8169154e1c5c1b589d082f3097c1358245002609a41b484bd02ef1c5c0b4c325066e0cd41cd83970e5a1c9c34485530e39035e135825f0386035c02482450f9a05dc4e489c504ca05a20bbc25f03861f2c12f826b048a01240e187cd09761f1c0b4c46f0e55035e06b825f03860a3c3e240d784be09ac1228013009200b40e18249147a14ac2728a3b0f920db43e68245147a149c2b1836b143200b406b89d313061c4a06bc24502221f1c23780d6828f2d34262413983a22a12096c1f9087a01a453e856f1829035e2c482d4816b1f543e187af0972120405482ce815f07e403e407b880a01ea047c74503f21f32043cb4f054901f625d84030a71012e02583d90a8901ae06780250dfe13fc077405b8fb61f4416987c2803f102400f4037899e10da009c269002600dc024c49d057a2aac182404383f6072201bc1c30ed9004e1358269000a100c10c822b0976010c024802900260c0c1e940138026010c1358269000a092411584bb00d601240258029006e08642018577059210ec21f85270ac6125c02d84351101016e161826b04d201f402d847103ae2ebc2dd405b872230ba009c05b04d609a40028043045612ec0248029006e086420184130aee0b2421f852109a210e455b842705f221ec43680131189016e1358269000a010c024802908060b24239826b04d208ac02180490052086412f85210a4a134404381c300b609a401b841308722adc213875b11162194009c01301ad016e239846f058614d2025c40309322b24166404984d2097c024880904d6001411582190492012c0b48804809709a412f80491012010c161806b006e09ac002822b097608645b58807009607541b283a71025012e1cf80050806092424c857d0afe150c2b48b5510220e9c40980af0799010e02582ef00960bd4021404b84d2070c3b1404384d209ac002822b04be1d7c025875b006e006e2238aa70086097c134817b00fa035c5b581970bd602d422b8b1d028e016c5e3801a80d701241358269000a08ac25d82190806097c1ec848108fe202445284590ada14a403582cd045a2272035c26b04d2001412f848106ae01ac553889c80d70f6410c826b04d20014201822b0976097c02484811012023c22c4037809209ac1348005045612ec10c840304be00dc03583d909021164404889d011f15b40148b2c80d709a4024826b000a08ac25d8219080601ac047812d101e23244ac85250ad20f4c239888c825b023c134826b000a08ac25d80490432100c518856d0a52070c11d408f84d209ac002822b0976012401b806b0432100c40688b9117628bc18988b705d61d8a035c26900d6070c3b2406b84d200dc13580050456) (ReplayFast.packedGroup 6 0x2d606781d28113157c0444011815200444c74049864a012203dc009015900fe01f807a815b070c3db4085870a09b424f407b800201ea03bc0e5009d01be1248288805b00bc2a3402b805a00ac3bb404986f60dbc172806f02ea2c74024811116d60c6a024c04905ca01bc021817500ee0822024c2e500de05d403b8043009207940834077886e0c8418d406f80860bd4065404385ea006e177801b00860bcc1728c4b0942024c0428aae807b00243dd401b808600f405182f305ca0bbc09180b5143e2bfc1ee83df07c2037409a83990ba2081400d81a9077e01dc00b806f000d01de0bf83f3004201dc0a4401b82fe055c06985b502760a0c00d8065009e05d420587ea80df08540d2402182fe01bc2e88021040a01740568b3281bb02d450f83e115fe010c09182ef007a0bcc172839d0ba20e5407180e702a20e8c3458aa5058e037427640e782ae042c09084a081c7038c5f240b580860bbc0bf803d01460bcc172836f07060dec0738ae9048205d43f680f10169048e091838306f631fa091c2f3143e0f745e3800682430c6c0ba408f8e560cb43934005800a023c3c04119809e016413d8246822f095c12c8004822319dc595859907590416000859c81ef059c16b40ef89260012076c4150ed5030e574817f0a46056c07e80c281c32e545b040df8736002a057c06d015e0fe206ec0730bd62cc206cc4ef07b2135206bc0130359011604a804481ab02a4149408b84620cb404587308027215444b81f50025011e02384d304962152020c9eb0082034a064c127001502fe10a81ea816b23fc44782e3136902ce1ae815d18650106020827e815f04a42d540978072036c1f8809681470e0463240a1805229fa04ec4890dcd0216031800b0109023e01580ed02e502160658463004b0094064407d8d9e01f403181bf051220fc05280c504fa06740cf806f01bd020e054844f079501f61fb86ce80ab052c02a84ae80cf0d1c0e7405b966a02cc0cc404b849a093c0024011815224140fa89be8013002402d83f705020a1c000804b001600440ca8b0902ea0ccc09040118022019c1188435146618aa033c685020a1c8a02dc06700fa002c004805b014a02a460086ac80cf02a404186b100fa002c004806700b5020e03e800b0012016c05280a90106300434a4083802210d403e800b0012016c52e83250152123c041866703b61aaa041c00900cf0294600405b802201f400485fb0a622b0403380830cb2175c315805b091e0a7c25a865703b612c423984c2810700242fd8ac100ce14c403e82310d0a05b439586850022123c14f84b502461c6c34287230a222c4c38f83410e2501f6008800900c60a142fd8ac1009614c402d815f00cf1bf4118865080b71974118872a80971bcc118864e8023004432d82310e51004605486af0012018c052800b1801002607b801100c6002c00481e68023181c01983b08013024c30340078386023c00381af015e0ffc050805b005202a43b8815900122a4423882cd06522dd429085270a4a0c9c1ec878b0a86158c2b48783013a0f4c08b84bf04de2dcc273875900220ddc3c78c6d067d00263b8808f000e00040d780af07fe028402d80a9149607f40338782800f028402d80af0586023c3b88001000e152c03a8a4a800f05643c9802901520b34290852b09ea139426c804b022e09bc5b9876b0022305404280070012089411880ef065209341ea87cb033609cc2db404b859a14942b485270ac614ac26c852109ea000401480a900fa012c4ab8a7d049e1dac118822707aa1f2c53b808307c2001c5e282730335012e12d84bb00950286057808f0ee20284051876b06d60d8408b80910fe9028e000803f04de045c1af807b0fe90286057808f0ee206bc00080a10eb200fc137811706be01ec3c740a186d60d8408b80910f1d016e057808f0ee2028402d81af01461cfc1b5803b16e6045a02dc0af01420d5c04787710ea200ec0008b73022e016c1b5876a815f023c3b880af035e010c3c440af8ee2010c3f140a1811e1dc40ac80a101461d44001876a8147023c3b881af0e7e1d64001c0010005028604780a90ee202843a88aab00762a445b98001022e158425d85810f4d028604780a90ee20ffc0d78ad10e7e14940008aab0ad2158454887030f05027625d8a7d07a60f6421a8494812312140ec408f8ee2000454787b1011e1f04137875d01220d5c1b087b9090a2e82048c7bd0ee2023c3e08b7300761d0c0008af103a22a3c3d883ff012202843df40918f7a1dc404787c116e600ec3a1826f0eba1ebc0008a8f0f620b3429584d915e207441ff8c150012074c12687ad090e2a32047c08f013a1efa047c7bd0ee2122c047875d012200ec3a18001151e1ec41b583ff14960744050c1fd0f32019e0338358813b1dc4245808f0eba024401d874300022a3c3d8836b059a149c29285630ad21ebc12d80ae81231dc40008a8f0f6206440c5841903a21efc048874303f61e643d784bb0b0102463b88001032210643df818b03a22a3c3d8836b059a149c29285630ad21ebc12d807c811f1dc40008a8f0f621f04255803f15e602443df80030e860b3429385250ac615a404781d10f7a0ff423f87af0976125421a83d28007000c25540918f620d7c047c7b900f704d407a406b9656046410a80d507e101a600080dd0321))) (q (q (ReplayFast.packedGroup 6 0x2ae0bf80aa81bb003c0ee40db801e140206bc00f02e9033600785dc819705fc23c40c5801e1932061c00f0c710306007862e8147003c31e4093801e192203ec00f0665018e00786508073003c3184025801e197200dc3bd0071003e00d81bf0196024c01b8063037e006c5f68afb004a0ea4557400d81c6028c007800d00860e0403e84eb003101f608e804305ca0e24028838108360de403e40b580a6001a053c1830675029600487ae808b2f342ac84650089027e124849e80c701ec00dc1bf014a030460081bf0036002417c80a5013e2a2c3df800700c60a2413e823f04f2011c04e40a586620be4003801b013e06fc5de80c5149a14f41f380a5040e06340ef40a5837e2ef417c8007149a14f41ee801b041629dc0a9409f8012092417781bf006e0004053809f06ae029402a82630802142c3d680b501ad02960df82f908a1027e053800101860fdc05280c10352027c064c2f9000d030e00482ef02ae24440a081ef0166016a053c1bf002a029a057c18901f502960df80a6804300843ff4097862a14ec1e7408d81d603ba03fc08302e501f61ca839c805700ac42d4055810a01f417e82f914b2015403f817515f6055a03fc0d305b501f600482f9015901d6140807e80b71c4c2f2807d00b6018c03a405b8e22002400c808b02de308c02d865480fb179438a8325045224cc0318c4b00320b4416c811f0e1d01d62f286550e261c4404580190e2a002423d828715b101ce00d843680db10741338b8880d700243ae87ad04aa09443e08af10ee501a661287bc80ab0df402a4037806e0af200dc463037e01d4177801a80b711ac03e4055881a2962029c00100d2003415840458b0a1cc2020cbcb0d5100e60a08aeb002a055a01ac9ad06a2050a019c04305fd00863df81b10efd005600a8135073a008403c815115d205fc0a5808d07ea137417680ff026a00e4144810d046a0ccc0ba814b02fe02341fa827f0261008607f8151029604d404980c307ca04541444015872e00cc010814b00720e8c01a81c704fe12742e18041002a02bc0368073050212dc08380c90aba04c2020c13502fe044c0b5804101e60a041fa80ab05460cac0c08006808303d460d805a806b008401c8c7c8043024c13f8039093a0e5c1d18205072e024c24e827f02fe12cc0468151029600e406e806b09da00d406d8393012e0d4c1fa83ef004100d6049814b02fe12cc0b5808d026a306c1ca805300aa1a4c1444005850e0014142813500c601141998035014a010425183190a7e0e6c1f083ae814b0a14143813501ee0d3c186405d84b6221201ac05d008a018c1998287000a0a1409a80a5006a2b2c003404b8096017a01acb07006a0ae40a08152814b0174022806306660a14191800680bb0be4022c287000a0a1409a81370736011423b815a808b2a3c15f82ff145a001a002c285050e0a740e8813500c605fc08e81370736039c19282ef05f2011420080fd0dd2017419980ab0162033422486e1014a123400240a58db6193436482130de1017609b813501ce0bbc02282e7025e0a14031817f02d6166c0a0805d016e0ccc01a8323014a294a07ec137026a039c177804505ce0e6c0978285050e018c0bf833301fa05ac07b859b0282019402e80350a9a068a07ec0e700c60ccc09b813505de01141cd8285050e05fc06980ab063211241df8065028a064a073c28700c6039c0ee82870892018c09a8285025e0e6c09b8065149e03dc2518043020103de397830c81cf0e6c0978137050a0a1c14e81350942043c0f0820b040a04c418f840b03521faa052c3e7050a068a017c02f0ee501ae0358a9a813f05940be4083805e2f5a03fc22f009d00d6583858f1611006634186890d0a00240738667089e00d4315809f0cde029400c80810af62c1c33d4019814a039c33386830d121a1401a862b089e020c33a82a1096a131c28f859f0cfa0d0c1da81410a660444338809f0cde180423185b302aa03dc07e816b00320b840868a230ce6087c4ea40198b661a0c0738667006a18ac3428689010619d4150859f0cfa113c25a84c7076a027c33780f7014a147c03f8301060e006433d40a581ce199c34186890d0a00d4315844f010619d415084b5098e0ed428f8a9b09d9020e04f866f01ce1a0c34480350b661c2c0e28083076a0eec05c8a9d0cfa1404170408381ce199c34186890d0a00d431580a518aa08cc04f866f02e218041e784c90106155c33884690a1a0a0433d86870ce602c413a81030e5d0296385809f0cde039c33386830d121a1401a862b02e2180428f8b6b010611a433d80b118c1027e07386670d061a2434280350c561804227800908d608840b0889b036a19d45bb851e806b1a2434280e70cce113c2318009013e0fdc05281bf0ce203140c28035120d027e09086890d0a039c33380090cde282c0b085730cea297c09f81230cf6027c0da829a82470cc409080e70cce1a24342844f08c606fc3f741218d060c941d28ac281cf039c04981bf006607a2073c68902461a0c31581710c021a1434380e70cfa10d45f9812082471a2434186710c561a140048687086a123c23d4025804a032a090c3970cfd04465c7816281cf0a045e9867281cb0bbc056403785de00da071c3890086056a01bc03708c5006e00d80ca806f10dc0df801b006d037601c83a313c9) (ReplayFast.packedGroup 6 0x142c0678083007a015c1be840d015e023a01ac2870029007601a8055007e06c400e403f802e070c2aa401d8882005e00b8043007e098c0c1801705e6070c1438b69006e00841f184bb001e02fc00e403f802e010c00b803f08360e245c4838702b500fe01b8015030601da00bc1c30306005c00a803f010a01541f1825701da1d7201fc017002a000c01ac1c3022e029200bc03f002e0ba417c8b1d00f5005e0048035002a005c02a81830006013200bc003001200d400a8183009a001c5cd8017024900d600481c304c200dc0c1826305ee0924007807f09e214a4015803f005a00d40d5403f801200dc05e81c304c2060c13182f70492003c03f84ef0a2e00fc160858d00821c8414582a709762da2020c279000d00fe00781c303062dfc285403594fe02f2000c055000213a40308014805f2b0400c40298502005200cc0a30da6003c34880050da2022c00c40038012000c0148085006e03c2014c029007e021400181c300920034177811b026a03a402d8019072e1c9c396842d0e3900a605381c30ee5000e02481c3001a070c02487bd06fe00bc553800303860b9c014807d029a0c6409587b100fa0c4401b81c3017a00d429084d10f66108c157838d073900a60e187b1005e000c0e18037017a00d401481c30f6900d605087428053000c0e1800f0e8614ac26c802914f100be01b81c302a203d200ec66d003a030a013c433089a11f2011c0010029007e0278014803b1ab404586c2802b024c00a86e50dce022c1cd8018802b1b84007801d0dca03040b880150dd10076002801d0dca05c406e8009008a006200ec6e50dce007406e83c90aae162c37480c512b629ea00ec3570815005600486e701ba003c37280d90181004e253809a80230174104400f83a2118c00f80270b8601c40e8800f0022015400a801f002600740118185003e02a43b9401d8022009c021801f0026170c05480bd03a20d5c017803506ce07d400e88fa806b1214038859707be2e7c0e68a93006a0e4c17f8c7300f900be00f8013015202f42bc81f5042d008e0088027008602a405e801f00b60df41b8802303ea0f8a011c8fb1206018c48040118152007c008802301e50046054801f005e010402680bd0b86074400883bd013a00945b580ad00fa0a0419180c8802302a400f802f0082013401385c300e2074406980b9065e2eb41ef83ef156e01d4008874f0de1010601381d100f100be00f85c3004e074400a80cd005d005600a8026805f02a405e81d1005e0102011c0a9017a008c0fa80ee805f007c00980a9017a0b040fa8ada804f007c19d4023803e00dc19d81d10b86033405480bd026a0a1c0118449009a30bc078839b0ddd008e00f80a903a22a24036809c803f008c00f80a9004e00dc05e40238002008a00fc1d1003e001c142802e80930bf417c80f6805f00041084027801602a43a181f90149008e01d8a8a801b003401180810f61008e01b80ad00d200340008023004e00bc57887c0805f00340008023004e1f0401d8001010a2a240ad4023804600a40c5803b0e85009e01780270f7900be00680010dcd009e01b80bd14fe14942b4800d000e014c000802703a22884035402784a60f4c1ea848f081d00363b9800d006e02f4053802b004e00bc0fa87ae805f00dc05e840102e613c42948a7f0a15009e0538027000e29c42aa402785fe003600680ad00920b9401b80bd00861ef43a1877301aa1ecc3e0805b005e0384013875d0f6a0d8c08587b8804f1d743dd8773004e1d0a03dc0d700f50206553804901c901de040800900ed0206105833b0d6101de02680a701e501b600a804c80c3018402f82490522096c052406184920a443ae405f8096017c00380530099017e026824905221f0202ec03b0409011e00480468077002401d8061020a02d2025c05f00960174122406180da01841ab81fb0402037c297406d80762dca031c0d101050186004806300c201b420e814f07660efa036c06100b6000c553807680c70184036805b083a07ec00181d1157a018c03bc0910165018e1da83bf052a0e9c2bc808100ee018c14686fc8103021c4b14077810225e2031c077010e018c146808192fa0d84442406386020204031408792ce0d8443840638df6018c04b80bb0df22c1c365407792c622244bc899b139e09341468483010d0186002805b00122a9c01d8003185e16341df806100ee01f41ce83490156038a03bc003015a009406b8019011a0edc06e807701cd03de274800901ee0dfc01b80ad00aa03c401240f785e6015407b8151014e240c48488fb06ca016a07bc03701eb00bc3b940a7838600dc00a802f81ea029c0178259014903d604287c0805f060c01780f5015a0bcc05e80f708de1ef207bc20b0d5903d6177802f8f6200bc0a88183067613ca017c02f00b600540c1836506b613ca017c18306ae0e0c1bf837302661ec401780f500f207445bf40f5830602f420182cb16fe149c0fb835b0ac60e3c41c40bd83861efa04cc099017903ce48388f909762422013c4b904ba0da401340ef80160292075c4671135036621a8b7b07a2132c5c240af812a02ba05fc0370b79023e05f81a4804b023c01240138152004a041c4051439009e203802701b206da016cc290ac900ae01680830055003e0078bba81cf05fc26e4079801e01e2071c00f096d)) (q (ReplayFast.packedGroup 4 0x2e72002c00300e60064008801b013e00140048ab1009a012c01d8acd094600dc1f78060800b006400d809f000a015c00e803b03e100760398011008a02dc032809501ce018c065805902ae007452d8b64803701cc0088005003200a401180b70016001c516831f006601f4191844713de016c0d3816b005e0fa4206806c803301cc010802b00762b340a9801100a2006403383ef005a0174004804a803301cc008801b16d600ac01d84a30386008402780f901c60062015c39b0042001c0378279008d00861ab807303a200d4011800b00420f8c01884010a1600ac165852b0a36010c1be803d097e0aaa021c3e316d212ec15540318046010c05b401980620062006c00d01e500b61248a06802b0834016801480d70924035406d82320052034c2490111019e106806680c7006412481bc80c309240f9405d8492031a02dc20d0545015e1248b0f0031013e10e801880930034482404583820062020c00d036500fe0068772806f08340e7401d8162006200bc5e30d59003601b8009001a000c00e400d807e02f4203800f002e070c0c180150006013c02a80070f5a003410182ef019e142c03f808309e200f4294837d05ce103403e80a104361d0c06d81a4807f02f400b81c30306000c00e80150416004460c804f0086015400387ad0406) (q (ReplayFast.packedGroup 3 0x2c004803f00520024018803f00a60004003401d806a008c004800b007d006e007802e802f00bc0108013004900160178a390ab215d4196802702e2119404c85570a9210d42178005003a006c00f83bb02122b8419c8b91055a112c0754005800a005a018c00500d500be00286ac805b0014034402b800a2e8a014c0051441009600286a280430014362401f800a1af200ec0050ba9006e00286a08033001434f4015800a1b02008c0050d6d003601c8005800a0bf4002800d00030024000400d80060034002805500120132006c0050046000c02a801100e60be4098802500120032008c055003e008c00a8ab7005e) (ReplayFast.packedGroup 2 0x7800d0036003c0008285000e28e42ab858b002e003c00e800100060024002802b00be0e6c01640058036003c0008009000e0cb405682f9050a01241cd83990009001e00d800f0002007414280030012005400c84350026164427b839b008200440ca8491000e015402f4001803a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17546 : (runProg 6 (evenMask 217) (s17546,get4 s17546 0) p17546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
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
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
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
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h20 h38 h78 h88 h94 h96 h100 h102 h108
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u84 := (R u20 Z970 20)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u92 := (R u96 (R (R (R (R Z1653 u80 80) u88 88) u94 94) u95 95) 96)
  have u128 := (R u96 (R (R (R (R Z1656 u80 80) u88 88) u94 94) u95 95) 96)
  have u124 := (R u128 (R u108 (R u92 Z3116 92) 108) 128)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u28 := (R u92 Z1394 92)
  have good : Claims4 f s17546 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6882 u4 4),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1121,Z7756,Z1121,Z1121⟩,(R u49 Z2545 49),(R Z4504 u120 120)⟩,⟨⟨Z247,Z7079,Z247,Z247⟩,(R u96 (R u92 Z1421 92) 96),(R u49 Z2921 49),(R (R Z5024 u38 38) u102 102)⟩,⟨⟨Z509,(R Z7209 u88 88),Z509,Z509⟩,Z1871,Z3536,(R (R (R Z5679 u38 38) u102 102) u126 126)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z7498 u88 88),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u108 Z2176 108),Z3847,(R Z6763 u4 4)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6910,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u20 Z1183 20),Z2594,(R Z4648 u126 126)⟩,⟨⟨(R u79 Z328 79),Z7099,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1509,(R Z3015 u124 124),(R Z5350 u124 124)⟩,⟨⟨(R (R (R Z589 u4 4) u28 28) u44 44),(R Z7247 u94 94),(R (R (R Z589 u4 4) u28 28) u44 44),(R (R (R Z589 u4 4) u28 28) u44 44)⟩,(R (R Z2028 u111 111) u119 119),Z3632,(R (R (R Z5809 u38 38) u102 102) u124 124)⟩,⟨⟨(R Z964 u84 84),(R Z7530 u88 88),(R Z964 u84 84),(R Z964 u84 84)⟩,Z2300,Z3886,(R Z6786 u4 4)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6960 u94 94),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1283,(R u49 Z2719 49),(R Z4809 u112 112)⟩,⟨⟨Z383,Z7134,Z383,Z383⟩,(R u113 (R u65 Z1705 65) 113),(R Z3198 u64 64),(R (R Z5413 u112 112) u124 124)⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R Z7296 u94 94),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,Z2110,Z3691,(R Z6716 u4 4)⟩,⟨⟨Z1053,(R Z7565 u88 88),Z1053,Z1053⟩,(R u63 (R u15 Z2411 15) 63),(R Z4116 u124 124),(R (R Z6805 u4 4) u88 88)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z7050,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u92 Z1317 92),(R (R Z2802 u102 102) u120 120),(R (R Z4899 u112 112) u124 124)⟩,⟨⟨(R u65 Z449 65),Z7172,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1817,Z3417,(R (R Z5552 u38 38) u102 102)⟩,⟨⟨(R u15 Z732 15),(R (R Z7400 u88 88) u94 94),(R u15 Z732 15),(R u15 Z732 15)⟩,Z2145,Z3773,(R (R Z6737 u4 4) u94 94)⟩,⟨⟨Z1084,Z7631,Z1084,Z1084⟩,(R u113 Z2527 113),Z4348,(R Z6844 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z6888,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1126 u88 88) u94 94),Z7767,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,(R u49 Z2549 49),(R (R Z4596 u38 38) u102 102)⟩,⟨⟨(R (R Z273 u14 14) u38 38),(R Z7085 u88 88),(R (R Z273 u14 14) u38 38),(R (R Z273 u14 14) u38 38)⟩,(R (R u92 (R Z1444 u84 84) 92) u124 124),(R u113 Z2958 113),(R (R (R Z5028 u38 38) u102 102) u126 126)⟩,⟨⟨(R u15 Z531 15),(R Z7214 u88 88),(R u15 Z531 15),(R u15 Z531 15)⟩,(R Z1919 u102 102),Z3561,(R (R (R Z5793 u38 38) u102 102) u120 120)⟩,⟨⟨Z907,(R (R Z7515 u88 88) u94 94),Z907,Z907⟩,Z2182,Z3859,(R Z6769 u4 4)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6929,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1192,(R u113 Z2624 113),(R Z4708 u126 126)⟩,⟨⟨(R u79 Z340 79),Z7104,(R u79 Z340 79),(R u79 Z340 79)⟩,(R Z1525 u14 14),(R u63 Z3037 63),(R (R Z5383 u38 38) u102 102)⟩,⟨⟨(R u92 Z594 92),Z7263,(R u92 Z594 92),(R u92 Z594 92)⟩,Z2039,Z3639,(R (R (R (R Z5814 u38 38) u102 102) u120 120) u124 124)⟩,⟨⟨Z969,(R Z7539 u88 88),Z969,Z969⟩,Z2330,Z4028,(R Z6791 u4 4)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6991 u94 94),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1288,Z2753,(R (R Z4817 u38 38) u102 102)⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z7145,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,(R (R Z1735 u36 36) u38 38),(R u63 Z3238 63),(R Z5430 u126 126)⟩,⟨⟨(R u79 Z660 79),(R Z7313 u88 88),(R u79 Z660 79),(R u79 Z660 79)⟩,Z2122,Z3719,(R Z6721 u4 4)⟩,⟨⟨Z1071,(R Z7585 u94 94),Z1071,Z1071⟩,(R (R Z2475 u44 44) u64 64),Z4266,(R Z6812 u4 4)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z7057 u94 94),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u92 Z1328 92),(R u63 Z2814 63),(R Z4949 u120 120)⟩,⟨⟨Z459,Z7180,Z459,Z459⟩,(R u108 (R u100 Z1852 100) 108),Z3434,(R (R (R Z5557 u38 38) u102 102) u124 124)⟩,⟨⟨(R u79 Z751 79),(R Z7408 u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2155,Z3813,(R Z6744 u4 4)⟩,⟨⟨Z1088,(R Z7721 u94 94),Z1088,Z1088⟩,(R u113 Z2531 113),(R (R Z4388 u38 38) u102 102),(R Z6862 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6895,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1153,Z7807,Z1153,Z1153⟩,(R u113 Z2569 113),(R (R (R Z4612 u38 38) u102 102) u120 120)⟩,⟨⟨Z285,(R Z7089 u88 88),Z285,Z285⟩,Z1471,Z2981,(R (R Z5318 u38 38) u102 102)⟩,⟨⟨(R u79 Z550 79),Z7226,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1977,Z3579,(R (R (R Z5798 u38 38) u102 102) u112 112)⟩,⟨⟨(R Z914 u84 84),(R (R Z7520 u88 88) u94 94),(R Z914 u84 84),(R Z914 u84 84)⟩,(R Z2214 u44 44),Z3864,(R Z6775 u4 4)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6944,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u20 Z1201 20),(R u20 Z2656 20),(R (R Z4790 u38 38) u102 102)⟩,⟨⟨(R u79 Z346 79),(R Z7125 u94 94),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u63 (R u15 Z1573 15) 63),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z5389 u38 38) u102 102) u126 126)⟩,⟨⟨(R u92 Z605 92),Z7274,(R u92 Z605 92),(R u92 Z605 92)⟩,(R u100 Z2063 100),Z3645,(R (R Z5835 u120 120) u124 124)⟩,⟨⟨(R u20 Z983 20),(R Z7549 u88 88),(R u20 Z983 20),(R u20 Z983 20)⟩,(R (R Z2345 u111 111) u125 125),Z4076,(R (R Z6796 u4 4) u88 88)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z7026,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1296,(R Z2774 u38 38),(R (R Z4840 u38 38) u102 102)⟩,⟨⟨(R u1 Z415 1),Z7154,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1765,Z3318,(R (R (R Z5477 u38 38) u102 102) u112 112)⟩,⟨⟨(R u78 Z715 78),Z7325,(R u78 Z715 78),(R u78 Z715 78)⟩,Z2133,Z3756,(R Z6728 u4 4)⟩,⟨⟨Z1076,Z7593,Z1076,Z1076⟩,(R (R Z2479 u44 44) u64 64),Z4296,(R (R Z6829 u4 4) u94 94)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z7068 u88 88),(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1339 u94 94),Z2872,(R (R Z4970 u38 38) u102 102)⟩,⟨⟨(R u78 Z486 78),(R Z7191 u94 94),(R u78 Z486 78),(R u78 Z486 78)⟩,(R u100 Z1856 100),Z3495,(R (R Z5585 u120 120) u126 126)⟩,⟨⟨(R u15 Z767 15),(R Z7443 u94 94),(R u15 Z767 15),(R u15 Z767 15)⟩,(R u108 Z2165 108),Z3823,(R Z6748 u4 4)⟩,⟨⟨Z1092,(R Z7730 u94 94),Z1092,Z1092⟩,(R u113 Z2535 113),(R (R Z4436 u38 38) u102 102),(R Z6868 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6901,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z7852,(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,(R u113 Z2574 113),Z4632⟩,⟨⟨(R u15 Z305 15),(R Z7094 u88 88),(R u15 Z305 15),(R u15 Z305 15)⟩,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2990,(R Z5339 u126 126)⟩,⟨⟨(R u79 Z557 79),(R Z7241 u94 94),(R u79 Z557 79),(R u79 Z557 79)⟩,Z2007,Z3603,(R (R (R Z5803 u38 38) u102 102) u112 112)⟩,⟨⟨(R u20 Z923 20),(R Z7524 u88 88),(R u20 Z923 20),(R u20 Z923 20)⟩,(R u108 (R u100 Z2277 100) 108),Z3875,(R (R Z6779 u4 4) u88 88)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6953 u88 88),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1260,(R (R (R Z2695 u84 84) u120 120) u124 124),(R Z4798 u126 126)⟩,⟨⟨(R Z375 u4 4),Z7129,(R Z375 u4 4),(R Z375 u4 4)⟩,(R u49 (R u1 Z1679 1) 49),Z3194,(R Z5401 u124 124)⟩,⟨⟨(R u15 Z634 15),Z7288,(R u15 Z634 15),(R u15 Z634 15)⟩,Z2086,Z3680,Z6283⟩,⟨⟨Z1046,(R Z7556 u88 88),Z1046,Z1046⟩,Z2351,Z4098,(R (R Z6800 u4 4) u88 88)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z7042 u94 94),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1306,(R Z2778 u38 38),(R (R (R Z4873 u38 38) u102 102) u120 120)⟩,⟨⟨(R u65 Z440 65),Z7162,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u100 Z1796 100),Z3380,(R (R Z5507 u120 120) u126 126)⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u94 94),Z7374,(R (R (R u78 Z721 78) u80 80) u94 94),(R (R (R u78 Z721 78) u80 80) u94 94)⟩,Z2141,Z3761,(R Z6732 u4 4)⟩,⟨⟨Z1080,Z7622,Z1080,Z1080⟩,(R u49 Z2518 49),(R Z4310 u126 126),(R (R Z6837 u4 4) u94 94)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z7074,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u92 Z1369 92),(R Z2883 u64 64),(R Z5000 u124 124)⟩,⟨⟨(R u78 Z498 78),(R (R Z7204 u88 88) u94 94),(R u78 Z498 78),(R u78 Z498 78)⟩,(R u108 (R u100 Z1861 100) 108),Z3517,(R (R Z5672 u38 38) u102 102)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z7491 u88 88),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2170,Z3831,(R Z6757 u4 4)⟩,⟨⟨Z1096,Z7748,Z1096,Z1096⟩,(R u113 Z2540 113),(R Z4460 u120 120),(R Z6878 u4 4)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6883 u4 4),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1123 u88 88) u94 94),Z7758,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,(R u49 Z2546 49),(R Z4510 u126 126)⟩,⟨⟨(R Z270 u38 38),Z7081,(R Z270 u38 38),(R Z270 u38 38)⟩,(R u92 Z1423 92),(R u49 Z2932 49),(R (R (R Z5025 u38 38) u102 102) u112 112)⟩,⟨⟨Z512,(R Z7211 u88 88),Z512,Z512⟩,(R Z1894 u38 38),Z3553,(R (R Z5703 u112 112) u124 124)⟩,⟨⟨Z864,(R Z7499 u88 88),Z864,Z864⟩,(R u108 Z2177 108),Z3848,(R Z6764 u4 4)⟩⟩,⟨⟨⟨Z35,Z6913,Z35,Z35⟩,Z1186,(R u49 Z2597 49),Z4676⟩,⟨⟨(R u79 Z331 79),Z7100,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1518,(R (R Z3017 u124 124) u126 126),(R Z5351 u126 126)⟩,⟨⟨(R (R (R Z590 u4 4) u28 28) u44 44),Z7254,(R (R (R Z590 u4 4) u28 28) u44 44),(R (R (R Z590 u4 4) u28 28) u44 44)⟩,(R (R Z2029 u111 111) u119 119),Z3633,(R (R (R (R Z5811 u38 38) u102 102) u112 112) u120 120)⟩,⟨⟨(R Z965 u84 84),(R Z7532 u88 88),(R Z965 u84 84),(R Z965 u84 84)⟩,Z2318,Z3976,(R Z6787 u4 4)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6982 u94 94),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1285,(R u113 Z2732 113),(R Z4810 u120 120)⟩,⟨⟨Z392,Z7136,Z392,Z392⟩,Z1712,(R Z3199 u64 64),(R (R Z5414 u112 112) u126 126)⟩,⟨⟨(R u79 Z656 79),Z7305,(R u79 Z656 79),(R u79 Z656 79)⟩,Z2115,Z3697,(R (R Z6717 u4 4) u88 88)⟩,⟨⟨Z1057,(R Z7566 u88 88),Z1057,Z1057⟩,(R u63 (R u15 Z2417 15) 63),Z4258,(R (R Z6807 u4 4) u94 94)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z7052,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u92 Z1318 92),(R (R (R Z2803 u102 102) u120 120) u126 126),(R (R Z4901 u120 120) u124 124)⟩,⟨⟨(R u65 Z450 65),(R Z7174 u88 88),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u100 Z1845 100),Z3418,(R (R Z5554 u38 38) u102 102)⟩,⟨⟨(R u15 Z735 15),(R Z7401 u88 88),(R u15 Z735 15),(R u15 Z735 15)⟩,Z2146,Z3774,(R Z6738 u4 4)⟩,⟨⟨Z1085,(R Z7695 u94 94),Z1085,Z1085⟩,(R u113 Z2528 113),Z4372,(R Z6845 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6890 u94 94),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1128 u88 88) u94 94),Z7768,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,(R u49 Z2550 49),(R (R Z4600 u38 38) u102 102)⟩,⟨⟨(R u78 Z275 78),(R Z7086 u88 88),(R u78 Z275 78),(R u78 Z275 78)⟩,Z1447,Z2965,(R Z5048 u120 120)⟩,⟨⟨(R u79 Z539 79),(R Z7216 u94 94),(R u79 Z539 79),(R u79 Z539 79)⟩,(R Z1920 u102 102),Z3572,(R (R (R Z5794 u38 38) u102 102) u124 124)⟩,⟨⟨(R Z911 u84 84),(R (R Z7516 u88 88) u94 94),(R Z911 u84 84),(R Z911 u84 84)⟩,Z2187,Z3860,(R Z6771 u4 4)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6932 u88 88),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u20 Z1194 20),(R u113 Z2636 113),(R (R Z4742 u38 38) u102 102)⟩,⟨⟨(R u79 Z341 79),Z7106,(R u79 Z341 79),(R u79 Z341 79)⟩,(R (R Z1526 u14 14) u32 32),(R (R Z3092 u44 44) u64 64),(R (R (R Z5386 u38 38) u102 102) u112 112)⟩,⟨⟨(R u108 Z595 108),Z7269,(R u108 Z595 108),(R u108 Z595 108)⟩,Z2040,Z3641,(R (R (R (R Z5815 u38 38) u102 102) u120 120) u126 126)⟩,⟨⟨(R u20 Z971 20),(R Z7543 u88 88),(R u20 Z971 20),(R u20 Z971 20)⟩,Z2339,(R Z4040 u120 120),(R Z6792 u4 4)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6995,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1293,Z2755,(R Z4823 u120 120)⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z7148,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,(R Z1736 u36 36),(R u63 Z3241 63),(R (R Z5445 u38 38) u102 102)⟩,⟨⟨(R u78 Z702 78),(R Z7317 u88 88),(R u78 Z702 78),(R u78 Z702 78)⟩,Z2128,Z3733,(R Z6723 u4 4)⟩,⟨⟨Z1072,(R Z7586 u94 94),Z1072,Z1072⟩,(R Z2476 u44 44),Z4268,(R Z6815 u4 4)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z7058,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u92 Z1329 92),(R u63 Z2815 63),(R Z4950 u124 124)⟩,⟨⟨Z475,Z7181,Z475,Z475⟩,(R u108 (R u100 Z1853 100) 108),Z3437,(R (R (R Z5558 u38 38) u102 102) u126 126)⟩,⟨⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R Z7409 u88 88),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111)⟩,Z2156,Z3814,(R Z6745 u4 4)⟩,⟨⟨Z1089,(R Z7722 u94 94),Z1089,Z1089⟩,(R u113 Z2532 113),Z4400,(R Z6865 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6897,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1154,Z7814,Z1154,Z1154⟩,(R u113 Z2571 113),(R (R (R Z4616 u38 38) u102 102) u124 124)⟩,⟨⟨(R u78 Z287 78),(R Z7091 u88 88),(R u78 Z287 78),(R u78 Z287 78)⟩,Z1490,Z2984,(R Z5324 u120 120)⟩,⟨⟨(R u79 Z551 79),(R Z7238 u94 94),(R u79 Z551 79),(R u79 Z551 79)⟩,Z1978,Z3589,(R (R (R Z5799 u38 38) u102 102) u120 120)⟩,⟨⟨Z915,(R (R Z7521 u88 88) u94 94),Z915,Z915⟩,(R u108 Z2217 108),Z3866,(R Z6776 u4 4)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6948 u88 88) u94 94),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1235,(R u20 Z2660 20),Z4791⟩,⟨⟨Z349,(R Z7126 u94 94),Z349,Z349⟩,(R u49 (R u1 Z1669 1) 49),(R u63 Z3127 63),(R Z5393 u112 112)⟩,⟨⟨(R u108 Z606 108),Z7275,(R u108 Z606 108),(R u108 Z606 108)⟩,(R (R (R Z2080 u102 102) u112 112) u120 120),Z3649,(R (R Z5836 u120 120) u126 126)⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R Z7550 u88 88),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,(R (R Z2347 u111 111) u125 125),(R (R Z4086 u38 38) u102 102),(R (R Z6797 u4 4) u88 88)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7034,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1297,Z2775,(R (R Z4868 u38 38) u102 102)⟩,⟨⟨(R u1 Z426 1),Z7157,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1786 u36 36),Z3320,(R (R (R Z5478 u38 38) u102 102) u120 120)⟩,⟨⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R Z7351 u94 94),(R (R (R u78 Z718 78) u80 80) u94 94),(R (R (R u78 Z718 78) u80 80) u94 94)⟩,Z2134,Z3758,(R Z6729 u4 4)⟩,⟨⟨Z1077,Z7615,Z1077,Z1077⟩,(R u49 Z2510 49),(R Z4302 u120 120),(R (R Z6832 u4 4) u94 94)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z7069,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1341,Z2875,(R (R Z4982 u38 38) u102 102)⟩,⟨⟨(R u78 Z491 78),Z7195,(R u78 Z491 78),(R u78 Z491 78)⟩,(R u108 (R u100 Z1858 100) 108),Z3496,(R (R (R Z5622 u38 38) u102 102) u120 120)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z7485,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R u108 Z2166 108),Z3826,(R (R Z6750 u4 4) u88 88)⟩,⟨⟨Z1093,(R Z7732 u94 94),Z1093,Z1093⟩,(R u113 Z2536 113),Z4440,(R Z6870 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6902,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),(R u113 Z2575 113),(R Z4636 u112 112)⟩,⟨⟨(R u15 Z308 15),(R Z7096 u94 94),(R u15 Z308 15),(R u15 Z308 15)⟩,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z3012 u124 124) u126 126),(R (R Z5343 u38 38) u102 102)⟩,⟨⟨Z562,(R Z7242 u94 94),Z562,Z562⟩,(R (R Z2024 u111 111) u119 119),Z3604,(R (R (R Z5804 u38 38) u102 102) u120 120)⟩,⟨⟨Z943,(R Z7525 u88 88),Z943,Z943⟩,(R u108 (R u100 Z2283 100) 108),Z3880,(R Z6780 u4 4)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6955 u88 88),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1267,Z2700,Z4799⟩,⟨⟨Z377,Z7130,Z377,Z377⟩,(R u113 (R u65 Z1695 65) 113),Z3195,(R Z5402 u126 126)⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z7290,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,Z2102,Z3684,(R Z6713 u4 4)⟩,⟨⟨Z1048,(R Z7562 u88 88),Z1048,Z1048⟩,Z2360,Z4100,(R (R Z6802 u4 4) u88 88)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7043,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1307,(R Z2779 u38 38),(R (R (R Z4874 u38 38) u102 102) u124 124)⟩,⟨⟨(R u65 Z441 65),Z7167,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u100 Z1797 100),Z3395,(R Z5520 u126 126)⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u94 94),Z7380,(R (R (R u78 Z723 78) u80 80) u94 94),(R (R (R u78 Z723 78) u80 80) u94 94)⟩,Z2142,Z3762,(R Z6733 u4 4)⟩,⟨⟨Z1081,Z7628,Z1081,Z1081⟩,(R u49 Z2524 49),Z4320,(R (R Z6838 u4 4) u94 94)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z7075,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u92 Z1370 92),(R Z2884 u64 64),(R (R Z5021 u38 38) u102 102)⟩,⟨⟨(R u78 Z502 78),(R Z7205 u88 88),(R u78 Z502 78),(R u78 Z502 78)⟩,(R u108 (R u100 Z1862 100) 108),Z3521,(R (R (R Z5676 u38 38) u102 102) u112 112)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z7494 u88 88),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,(R u108 Z2173 108),Z3832,(R Z6760 u4 4)⟩,⟨⟨Z1108,Z7750,Z1108,Z1108⟩,(R u49 Z2542 49),(R Z4468 u126 126),(R Z6879 u4 4)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6886,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1124 u88 88) u94 94),Z7765,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,(R u49 Z2547 49),(R Z4512 u126 126)⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R Z7082 u88 88),(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,(R u96 (R u92 Z1426 92) 96),(R u113 Z2946 113),(R (R (R Z5026 u38 38) u102 102) u120 120)⟩,⟨⟨(R u15 Z518 15),(R Z7212 u88 88),(R u15 Z518 15),(R u15 Z518 15)⟩,(R Z1896 u38 38),Z3557,(R (R Z5789 u38 38) u102 102)⟩,⟨⟨(R u20 Z875 20),(R Z7500 u88 88),(R u20 Z875 20),(R u20 Z875 20)⟩,(R u108 Z2178 108),Z3854,(R (R Z6765 u4 4) u88 88)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6914,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u20 Z1188 20),(R u49 Z2610 49),(R Z4684 u120 120)⟩,⟨⟨(R u79 Z334 79),Z7101,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R Z1521 u14 14) u32 32),(R u63 Z3024 63),Z5356⟩,⟨⟨(R (R (R Z591 u4 4) u28 28) u44 44),Z7255,(R (R (R Z591 u4 4) u28 28) u44 44),(R (R (R Z591 u4 4) u28 28) u44 44)⟩,Z2030,Z3635,(R (R (R (R Z5812 u38 38) u102 102) u112 112) u124 124)⟩,⟨⟨(R Z966 u84 84),(R Z7536 u88 88),(R Z966 u84 84),(R Z966 u84 84)⟩,Z2319,Z4000,(R Z6789 u4 4)⟩⟩,⟨⟨⟨Z87,(R Z6989 u94 94),Z87,Z87⟩,Z1286,(R u113 Z2733 113),(R Z4811 u124 124)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z7138,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,(R (R Z1733 u36 36) u38 38),(R Z3200 u64 64),(R (R Z5417 u124 124) u126 126)⟩,⟨⟨(R u79 Z657 79),(R (R Z7309 u88 88) u94 94),(R u79 Z657 79),(R u79 Z657 79)⟩,Z2116,Z3716,(R Z6718 u4 4)⟩,⟨⟨Z1063,(R Z7581 u94 94),Z1063,Z1063⟩,(R u63 (R u15 Z2420 15) 63),Z4260,(R Z6808 u4 4)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z7054 u88 88),(R Z188 u84 84),(R Z188 u84 84)⟩,Z1322,(R (R (R Z2805 u102 102) u120 120) u126 126),(R (R Z4902 u120 120) u126 126)⟩,⟨⟨(R u65 Z452 65),(R Z7177 u94 94),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u108 (R u100 Z1846 100) 108),Z3420,(R (R (R Z5555 u38 38) u102 102) u112 112)⟩,⟨⟨(R u79 Z747 79),(R Z7404 u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2153,Z3794,(R Z6740 u4 4)⟩,⟨⟨Z1086,(R Z7711 u94 94),Z1086,Z1086⟩,(R u113 Z2529 113),Z4374,(R Z6846 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6891,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1129,Z7793,Z1129,Z1129⟩,(R u49 Z2551 49),(R (R Z4604 u38 38) u102 102)⟩,⟨⟨(R u78 Z281 78),(R Z7087 u88 88),(R u78 Z281 78),(R u78 Z281 78)⟩,Z1452,Z2977,(R (R Z5054 u120 120) u124 124)⟩,⟨⟨(R u79 Z543 79),Z7220,(R u79 Z543 79),(R u79 Z543 79)⟩,(R Z1922 u102 102),Z3575,(R (R (R Z5795 u38 38) u102 102) u126 126)⟩,⟨⟨(R Z912 u84 84),(R (R Z7518 u88 88) u94 94),(R Z912 u84 84),(R Z912 u84 84)⟩,Z2189,Z3861,(R Z6772 u4 4)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6935 u94 94),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u20 Z1195 20),Z2647,Z4784⟩,⟨⟨(R u79 Z343 79),(R Z7121 u94 94),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u63 (R u15 Z1569 15) 63),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z5387 u38 38) u102 102) u120 120)⟩,⟨⟨(R u92 Z599 92),Z7270,(R u92 Z599 92),(R u92 Z599 92)⟩,Z2050,Z3642,(R (R (R (R Z5816 u38 38) u102 102) u124 124) u126 126)⟩,⟨⟨(R u20 Z974 20),(R Z7545 u88 88),(R u20 Z974 20),(R u20 Z974 20)⟩,(R Z2343 u111 111),Z4058,(R (R Z6793 u4 4) u88 88)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z7000,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1294,Z2764,(R Z4825 u126 126)⟩,⟨⟨Z406,Z7149,Z406,Z406⟩,(R Z1737 u38 38),(R (R u63 Z3247 63) u64 64),(R (R Z5473 u38 38) u102 102)⟩,⟨⟨(R u78 Z704 78),(R Z7319 u88 88),(R u78 Z704 78),(R u78 Z704 78)⟩,Z2130,Z3735,(R Z6725 u4 4)⟩,⟨⟨Z1074,(R Z7587 u94 94),Z1074,Z1074⟩,(R (R Z2477 u44 44) u64 64),(R (R Z4280 u38 38) u102 102),(R Z6816 u4 4)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z7061,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u92 Z1330 92),(R u63 Z2826 63),(R Z4951 u126 126)⟩,⟨⟨(R Z480 u14 14),Z7186,(R Z480 u14 14),(R Z480 u14 14)⟩,(R u100 Z1854 100),Z3491,(R Z5563 u120 120)⟩,⟨⟨(R u15 Z763 15),(R Z7441 u94 94),(R u15 Z763 15),(R u15 Z763 15)⟩,(R u108 Z2163 108),Z3816,(R Z6746 u4 4)⟩,⟨⟨Z1090,(R Z7728 u94 94),Z1090,Z1090⟩,(R u113 Z2533 113),(R Z4418 u126 126),(R Z6866 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6898,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1167,Z7839,Z1167,Z1167⟩,(R u113 Z2572 113),(R (R (R Z4620 u38 38) u102 102) u126 126)⟩,⟨⟨(R u78 Z290 78),(R Z7092 u88 88),(R u78 Z290 78),(R u78 Z290 78)⟩,(R (R Z1494 u94 94) u95 95),Z2986,(R (R Z5331 u38 38) u102 102)⟩,⟨⟨(R u79 Z555 79),(R Z7239 u94 94),(R u79 Z555 79),(R u79 Z555 79)⟩,Z2001,Z3598,(R (R (R Z5800 u38 38) u102 102) u124 124)⟩,⟨⟨Z917,(R Z7522 u88 88),Z917,Z917⟩,(R (R Z2241 u111 111) u123 123),Z3868,(R Z6777 u4 4)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6949 u88 88),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1236,(R u20 Z2665 20),(R Z4795 u112 112)⟩,⟨⟨Z353,(R Z7127 u94 94),Z353,Z353⟩,(R u49 (R u1 Z1675 1) 49),(R u63 Z3128 63),(R Z5394 u120 120)⟩,⟨⟨(R u108 (R u92 Z607 92) 108),Z7276,(R u108 (R u92 Z607 92) 108),(R u108 (R u92 Z607 92) 108)⟩,Z2083,Z3661,(R (R (R Z5869 u112 112) u120 120) u124 124)⟩,⟨⟨Z1023,(R Z7551 u88 88),Z1023,Z1023⟩,Z2348,(R (R Z4088 u38 38) u102 102),(R (R Z6798 u4 4) u88 88)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z7039 u88 88),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1298,(R Z2776 u38 38),(R (R Z4869 u38 38) u102 102)⟩,⟨⟨(R u65 Z434 65),Z7159,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1788 u36 36),Z3324,(R (R (R Z5480 u38 38) u102 102) u126 126)⟩,⟨⟨(R (R u78 Z719 78) u80 80),Z7355,(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,Z2135,Z3759,(R Z6730 u4 4)⟩,⟨⟨Z1078,Z7616,Z1078,Z1078⟩,(R u49 Z2514 49),(R Z4305 u124 124),(R (R Z6835 u4 4) u94 94)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z7072,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1364 u28 28),Z2878,(R (R Z4993 u38 38) u102 102)⟩,⟨⟨(R u78 Z492 78),Z7200,(R u78 Z492 78),(R u78 Z492 78)⟩,(R u108 (R u100 Z1859 100) 108),Z3498,(R (R (R Z5624 u38 38) u102 102) u126 126)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z7486,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2167,Z3829,(R (R Z6753 u4 4) u94 94)⟩,⟨⟨Z1094,Z7744,Z1094,Z1094⟩,(R u113 Z2537 113),Z4452,(R Z6871 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6903 u88 88),(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),(R u113 Z2576 113),(R Z4637 u120 120)⟩,⟨⟨(R u15 Z309 15),Z7097,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1505,(R (R Z3013 u124 124) u126 126),Z5345⟩,⟨⟨Z565,(R Z7245 u94 94),Z565,Z565⟩,(R Z2025 u111 111),Z3613,(R (R (R Z5806 u38 38) u102 102) u126 126)⟩,⟨⟨Z960,(R Z7527 u88 88),Z960,Z960⟩,(R (R (R u108 Z2291 108) u112 112) u124 124),Z3881,(R (R Z6782 u4 4) u94 94)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6956 u88 88),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1273,(R u49 Z2706 49),(R (R Z4804 u38 38) u102 102)⟩,⟨⟨(R Z378 u4 4),Z7131,(R Z378 u4 4),(R Z378 u4 4)⟩,(R u113 (R u65 Z1701 65) 113),Z3196,(R Z5406 u124 124)⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z7291,(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,Z2107,Z3689,(R Z6714 u4 4)⟩,⟨⟨Z1051,(R Z7563 u88 88),Z1051,Z1051⟩,(R u78 Z2381 78),Z4104,(R (R Z6803 u4 4) u88 88)⟩⟩,⟨⟨⟨Z139,Z7046,Z139,Z139⟩,Z1308,(R (R (R Z2800 u102 102) u120 120) u126 126),(R (R (R Z4875 u38 38) u102 102) u126 126)⟩,⟨⟨(R u65 Z446 65),Z7169,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u100 Z1798 100),Z3399,(R (R Z5523 u38 38) u102 102)⟩,⟨⟨(R u15 Z727 15),Z7382,(R u15 Z727 15),(R u15 Z727 15)⟩,Z2143,Z3763,(R (R Z6734 u4 4) u88 88)⟩,⟨⟨Z1082,Z7629,Z1082,Z1082⟩,(R u113 Z2525 113),(R (R Z4334 u38 38) u102 102),(R Z6840 u4 4)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z7076,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u92 Z1375 92),(R Z2885 u64 64),(R (R Z5022 u38 38) u102 102)⟩,⟨⟨(R u78 Z503 78),(R Z7206 u88 88),(R u78 Z503 78),(R u78 Z503 78)⟩,(R u108 (R u100 Z1864 100) 108),Z3522,(R (R (R Z5677 u38 38) u102 102) u120 120)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z7495 u88 88),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u108 Z2174 108),Z3842,(R Z6761 u4 4)⟩,⟨⟨Z1109,Z7753,Z1109,Z1109⟩,(R u49 Z2543 49),(R (R Z4480 u38 38) u102 102),(R Z6880 u4 4)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z6887 u88 88),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1125 u88 88),Z7766,(R Z1125 u88 88),(R Z1125 u88 88)⟩,(R u49 Z2548 49),(R (R Z4592 u38 38) u102 102)⟩,⟨⟨(R (R Z272 u14 14) u38 38),(R (R Z7084 u88 88) u94 94),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,(R u96 (R u92 Z1432 92) 96),(R u113 Z2947 113),(R (R (R Z5027 u38 38) u102 102) u124 124)⟩,⟨⟨(R u15 Z519 15),(R Z7213 u88 88),(R u15 Z519 15),(R u15 Z519 15)⟩,Z1912,Z3560,(R (R (R Z5792 u38 38) u102 102) u112 112)⟩,⟨⟨Z889,(R (R Z7512 u88 88) u94 94),Z889,Z889⟩,Z2179,Z3858,(R (R Z6768 u4 4) u94 94)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6915,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u20 Z1189 20),(R u113 Z2623 113),(R Z4692 u126 126)⟩,⟨⟨(R u79 Z335 79),Z7103,(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1522 u32 32),(R u63 Z3025 63),(R (R Z5382 u38 38) u102 102)⟩,⟨⟨Z593,Z7256,Z593,Z593⟩,Z2038,Z3637,(R (R (R (R Z5813 u38 38) u102 102) u112 112) u126 126)⟩,⟨⟨(R Z967 u84 84),(R Z7538 u88 88),(R Z967 u84 84),(R Z967 u84 84)⟩,Z2326,(R (R Z4016 u38 38) u102 102),(R Z6790 u4 4)⟩⟩,⟨⟨⟨Z88,(R Z6990 u94 94),Z88,Z88⟩,Z1287,(R u113 Z2745 113),(R Z4812 u126 126)⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z7139,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,(R (R Z1734 u36 36) u38 38),(R Z3201 u64 64),(R Z5428 u120 120)⟩,⟨⟨(R u79 Z659 79),(R Z7310 u88 88),(R u79 Z659 79),(R u79 Z659 79)⟩,Z2119,Z3718,(R (R Z6720 u4 4) u94 94)⟩,⟨⟨Z1070,(R Z7584 u94 94),Z1070,Z1070⟩,(R u63 (R u15 Z2421 15) 63),Z4262,(R Z6811 u4 4)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z7055,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1323,(R u63 Z2808 63),(R (R Z4943 u38 38) u102 102)⟩,⟨⟨Z455,Z7178,Z455,Z455⟩,(R u108 (R u100 Z1849 100) 108),Z3432,(R (R (R Z5556 u38 38) u102 102) u120 120)⟩,⟨⟨(R u79 Z748 79),(R Z7405 u88 88),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2154,Z3810,(R Z6742 u4 4)⟩,⟨⟨Z1087,(R Z7717 u94 94),Z1087,Z1087⟩,(R u113 Z2530 113),Z4376,(R Z6847 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6893,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1130,Z7804,Z1130,Z1130⟩,(R u113 Z2568 113),(R (R (R Z4608 u38 38) u102 102) u112 112)⟩,⟨⟨(R u78 Z284 78),(R Z7088 u88 88),(R u78 Z284 78),(R u78 Z284 78)⟩,Z1470,Z2978,(R (R Z5056 u124 124) u126 126)⟩,⟨⟨(R u79 Z544 79),Z7224,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1923,Z3578,(R (R Z5796 u38 38) u102 102)⟩,⟨⟨(R Z913 u84 84),(R (R Z7519 u88 88) u94 94),(R Z913 u84 84),(R Z913 u84 84)⟩,(R Z2212 u44 44),Z3863,(R Z6773 u4 4)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6939,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1198,(R u20 Z2654 20),Z4785⟩,⟨⟨(R u79 Z344 79),(R Z7124 u94 94),(R u79 Z344 79),(R u79 Z344 79)⟩,(R u63 (R u15 Z1572 15) 63),(R (R (R Z3096 u28 28) u44 44) u64 64),(R (R (R Z5388 u38 38) u102 102) u124 124)⟩,⟨⟨(R u108 (R u92 Z601 92) 108),Z7272,(R u108 (R u92 Z601 92) 108),(R u108 (R u92 Z601 92) 108)⟩,(R (R Z2053 u36 36) u38 38),Z3644,(R (R Z5833 u112 112) u124 124)⟩,⟨⟨(R u20 Z977 20),(R Z7546 u88 88),(R u20 Z977 20),(R u20 Z977 20)⟩,(R (R Z2344 u111 111) u125 125),Z4072,(R (R (R Z6795 u4 4) u88 88) u94 94)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7020,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1295,Z2768,(R (R Z4829 u38 38) u102 102)⟩,⟨⟨(R u1 Z414 1),Z7151,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1763 u102 102),Z3317,(R (R Z5474 u38 38) u102 102)⟩,⟨⟨(R u78 Z706 78),(R Z7321 u94 94),(R u78 Z706 78),(R u78 Z706 78)⟩,Z2131,Z3737,(R Z6727 u4 4)⟩,⟨⟨Z1075,Z7591,Z1075,Z1075⟩,(R Z2478 u64 64),Z4290,(R Z6817 u4 4)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z7067,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1334,Z2871,(R (R Z4957 u38 38) u102 102)⟩,⟨⟨(R Z484 u14 14),(R Z7188 u88 88),(R Z484 u14 14),(R Z484 u14 14)⟩,(R u108 (R u100 Z1855 100) 108),Z3493,(R Z5571 u126 126)⟩,⟨⟨(R u15 Z765 15),(R Z7442 u94 94),(R u15 Z765 15),(R u15 Z765 15)⟩,(R u108 Z2164 108),Z3817,(R Z6747 u4 4)⟩,⟨⟨Z1091,(R Z7729 u94 94),Z1091,Z1091⟩,(R u113 Z2534 113),Z4424,(R Z6867 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6900,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1176 u88 88) u95 95),Z7841,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,(R u113 Z2573 113),Z4628⟩,⟨⟨(R Z296 u102 102),(R Z7093 u88 88),(R Z296 u102 102),(R Z296 u102 102)⟩,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2987,Z5333⟩,⟨⟨(R u79 Z556 79),(R Z7240 u94 94),(R u79 Z556 79),(R u79 Z556 79)⟩,Z2004,Z3602,(R (R (R Z5801 u38 38) u102 102) u126 126)⟩,⟨⟨(R u20 Z922 20),(R Z7523 u88 88),(R u20 Z922 20),(R u20 Z922 20)⟩,(R u108 (R u100 Z2270 100) 108),Z3874,(R Z6778 u4 4)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6952 u88 88),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1259,(R Z2668 u36 36),(R Z4796 u120 120)⟩,⟨⟨Z369,Z7128,Z369,Z369⟩,(R u49 (R u1 Z1678 1) 49),(R u63 Z3140 63),(R Z5399 u112 112)⟩,⟨⟨(R u108 (R u92 Z611 92) 108),Z7277,(R u108 (R u92 Z611 92) 108),(R u108 (R u92 Z611 92) 108)⟩,Z2084,Z3663,(R (R (R Z5871 u112 112) u124 124) u126 126)⟩,⟨⟨Z1025,(R Z7553 u88 88),Z1025,Z1025⟩,Z2349,Z4092,(R (R Z6799 u4 4) u88 88)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z7040,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1305,(R Z2777 u38 38),(R (R (R Z4872 u38 38) u102 102) u112 112)⟩,⟨⟨(R u65 Z437 65),Z7160,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1789 u36 36),Z3375,(R (R Z5506 u120 120) u124 124)⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z7359,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,Z2136,Z3760,(R Z6731 u4 4)⟩,⟨⟨Z1079,Z7617,Z1079,Z1079⟩,(R u49 Z2515 49),(R Z4306 u124 124),(R (R Z6836 u4 4) u94 94)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z7073,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1366 u28 28),(R Z2880 u64 64),(R Z4999 u120 120)⟩,⟨⟨(R u78 Z496 78),(R Z7202 u88 88),(R u78 Z496 78),(R u78 Z496 78)⟩,(R u100 Z1860 100),Z3515,(R (R Z5649 u112 112) u126 126)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z7490 u88 88) u94 94),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2168,Z3830,(R Z6754 u4 4)⟩,⟨⟨Z1095,Z7747,Z1095,Z1095⟩,(R u113 Z2539 113),(R Z4458 u120 120),(R Z6873 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6906 u94 94),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1181 u95 95) u119 119),(R u113 Z2577 113),(R Z4640 u120 120)⟩,⟨⟨(R u15 Z320 15),Z7098,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1507,(R (R Z3014 u124 124) u126 126),(R Z5348 u112 112)⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z7246 u94 94),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R (R Z2027 u111 111) u119 119),Z3620,(R (R (R Z5808 u38 38) u102 102) u120 120)⟩,⟨⟨Z961,(R Z7528 u88 88),Z961,Z961⟩,Z2295,Z3883,(R Z6783 u4 4)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6957 u88 88),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1282,(R u49 Z2707 49),Z4805⟩,⟨⟨Z380,Z7133,Z380,Z380⟩,(R u113 (R u65 Z1704 65) 113),Z3197,(R (R Z5412 u112 112) u120 120)⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z7292,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,Z2108,Z3690,(R Z6715 u4 4)⟩,⟨⟨Z1052,(R Z7564 u88 88),Z1052,Z1052⟩,(R (R (R Z2395 u102 102) u112 112) u126 126),(R Z4108 u112 112),(R (R Z6804 u4 4) u88 88)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z7049,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u92 Z1316 92),(R (R Z2801 u120 120) u126 126),(R Z4881 u124 124)⟩,⟨⟨(R u65 Z447 65),Z7171,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1809,Z3412,(R (R Z5551 u38 38) u102 102)⟩,⟨⟨(R u15 Z731 15),Z7395,(R u15 Z731 15),(R u15 Z731 15)⟩,Z2144,Z3765,(R Z6735 u4 4)⟩,⟨⟨Z1083,Z7630,Z1083,Z1083⟩,(R u113 Z2526 113),(R (R Z4336 u38 38) u102 102),(R Z6842 u4 4)⟩⟩,⟨⟨⟨Z244,Z7078,Z244,Z244⟩,(R (R Z1393 u95 95) u123 123),(R u49 Z2920 49),(R (R Z5023 u38 38) u102 102)⟩,⟨⟨(R u78 Z504 78),(R Z7208 u88 88),(R u78 Z504 78),(R u78 Z504 78)⟩,(R u100 Z1867 100),Z3524,(R (R (R Z5678 u38 38) u102 102) u124 124)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z7497 u88 88),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u108 Z2175 108),Z3845,(R Z6762 u4 4)⟩,⟨⟨Z1112,Z7755,Z1112,Z1112⟩,(R u49 Z2544 49),Z4496,(R Z6881 u4 4)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17546 ok17546)
