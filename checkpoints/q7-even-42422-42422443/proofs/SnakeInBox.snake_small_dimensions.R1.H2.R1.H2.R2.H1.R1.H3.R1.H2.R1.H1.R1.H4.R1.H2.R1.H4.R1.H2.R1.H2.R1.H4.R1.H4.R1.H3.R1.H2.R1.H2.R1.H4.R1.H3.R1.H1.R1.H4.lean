import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s30828 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 127558113624156) (lf 57349)) (node (lf 2214830097) (lf 14228414560) (lf 2214830097) (lf 2214830097)) (node (lf 1053962173196812426) (lf 9150566939844758159404) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1990771) (lf 1004411580500721714) (lf 1990771) (lf 1990771))) (node (node (lf 10268778629) (lf 3375485) (lf 10268778629) (lf 10268778629)) (node (lf 8633913991695816810658) (lf 864791188308672528) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 65426915254343) (lf 105559559356480) (lf 65426915254343) (lf 65426915254343)) (node (lf 70926621122649) (lf 7969624018563054534664) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 1220629) (lf 89620399128600) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 7084369463003828371480) (lf 1515577) (lf 1515577)) (node (lf 1135028616763703452) (lf 138546787516512) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1056879) (lf 9002839847275296391180) (lf 1056879) (lf 1056879))) (node (node (lf 6789122479188201341064) (lf 107214061568046) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11806492703664705568800) (lf 819740900531290140) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911047) (lf 778276) (lf 16040911047) (lf 16040911047)) (node (lf 3424537) (lf 97867675353126) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597575) (lf 3293529) (lf 9003074058645175894072) (lf 1597575)) (node (lf 352291) (lf 119857707090010) (lf 352291) (lf 352291)) (node (lf 43435743043599) (lf 95663954706478) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315731) (lf 1099000916973879352) (lf 16846315731) (lf 16846315731))) (node (node (lf 7453250302387237781643) (lf 107212852920336) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142112669538808283150) (lf 7516831760) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 66526426882073) (lf 981890279399964736) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905641238745) (lf 93467615510536) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10268876933) (lf 116559172567068) (lf 10268876933) (lf 10268876933)) (node (lf 136902151184567) (lf 864774698855563288) (lf 136902151184567) (lf 136902151184567)) (node (lf 942183) (lf 1004403881100640264) (lf 942183) (lf 942183)) (node (lf 2023647) (lf 127553281785876) (lf 2023647) (lf 2023647))) (node (node (lf 14698111123) (lf 102265520767034) (lf 14698111123) (lf 14698111123)) (node (lf 1459221259480481796) (lf 116558702313500) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449976939) (lf 127550328922148) (lf 7449976939) (lf 7449976939)) (node (lf 3260709) (lf 107763548586026) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 9003074085033454960744) (lf 4630683653)) (node (lf 819750800901554310) (lf 774702701744422928) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410953375891) (lf 1116988373153480750) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980549875) (lf 1004421477447696454) (lf 16980549875) (lf 16980549875))) (node (node (lf 1171471) (lf 117658683621392) (lf 1171471) (lf 1171471)) (node (lf 16308953267) (lf 136347495825424) (lf 16308953267) (lf 16308953267)) (node (lf 1117012018962530456) (lf 1117010363385823310) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 8255332443) (lf 8117540244724680163336) (lf 8255332443) (lf 8255332443))) (node (node (lf 12282175639) (lf 878307491996762156) (lf 12282175639) (lf 12282175639)) (node (lf 1581243) (lf 963853889584152600) (lf 1581243) (lf 1581243)) (node (lf 1990851) (lf 1004400582834143244) (lf 1990851) (lf 1990851)) (node (lf 17249018049) (lf 12348489764) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805813389) (lf 116561118781504) (lf 10805813389) (lf 10805813389)) (node (lf 14430036103) (lf 9150368781461153497132) (lf 14430036103) (lf 14430036103)) (node (lf 62129722662957) (lf 12819185706) (lf 62129722662957) (lf 62129722662957)) (node (lf 3424567) (lf 107764085456946) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9597689991) (lf 3457393) (lf 9597689991) (lf 9597689991)) (node (lf 1333122668064718856) (lf 783720896249823248) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 121510599237781) (lf 1116992771199860790) (lf 121510599237781) (lf 121510599237781)) (node (lf 8121147447) (lf 990910671653404760) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 878296495538143256) (lf 1204243) (lf 1204243)) (node (lf 31339772796967) (lf 774702704026288152) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057755) (lf 138552693194848) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025499227619420) (lf 97865930522636) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 84628054252200188107210772) (lf 1135014320024813612) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1417373) (lf 6862963500321660567580) (lf 1417373) (lf 1417373)) (node (lf 15638241477) (lf 882786897200971796) (lf 15638241477) (lf 15638241477)) (node (lf 3244301) (lf 972878680487821348) (lf 3244301) (lf 3244301))) (node (node (lf 1319067) (lf 1135012670153392192) (lf 1319067) (lf 1319067)) (node (lf 15637979273) (lf 9150449846254446313516) (lf 15637979273) (lf 15637979273)) (node (lf 7449960527) (lf 14966931530) (lf 7449960527) (lf 7449960527)) (node (lf 3178821) (lf 118760409858116) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 90119) (lf 3539279) (lf 134155988795496) (lf 90119)) (node (lf 4362346521) (lf 14228676720) (lf 4362346521) (lf 4362346521)) (node (lf 1663117) (lf 1135001672419639340) (lf 1663117) (lf 1663117)) (node (lf 7852679219) (lf 1099000916571226162) (lf 7852679219) (lf 7852679219))) (node (node (lf 2885787659) (lf 3539325) (lf 2885787659) (lf 2885787659)) (node (lf 1417261) (lf 864793387331960848) (lf 1417261) (lf 1417261)) (node (lf 103367511432038939215151174) (lf 963886881375436864) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66527500640313) (lf 81372987424776) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10182728842672787832836) (lf 1116999920173121560) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3825655833) (lf 819738702581776408) (lf 3825655833) (lf 3825655833)) (node (lf 778327) (lf 666607518017028104) (lf 778327) (lf 778327)) (node (lf 909407) (lf 801722100888141844) (lf 909407) (lf 909407))) (node (node (lf 7969822190145161576584) (lf 1135014320159031342) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1597507) (lf 7896071240443822080028) (lf 1597507) (lf 1597507)) (node (lf 15503777959) (lf 101161445556260) (lf 15503777959) (lf 15503777959)) (node (lf 3391773) (lf 118758396592166) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335443) (lf 3440987) (lf 8117540277710028996676) (lf 1335443)) (node (lf 1466531) (lf 10939662432) (lf 1466531) (lf 1466531)) (node (lf 12322920488879339913230) (lf 963886880167477294) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2007157) (lf 1004413780731969604) (lf 2007157) (lf 2007157))) (node (node (lf 15944059559941) (lf 100066497314832) (lf 15944059559941) (lf 15944059559941)) (node (lf 131403384971431) (lf 14227865616) (lf 131403384971431) (lf 131403384971431)) (node (lf 1549304248486510616) (lf 1116998268757999680) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 141303956185273) (lf 9002776794681489833992) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14295408773) (lf 89620667432988) (lf 14295408773) (lf 14295408773)) (node (lf 16711622809) (lf 963853888912998424) (lf 16711622809) (lf 16711622809)) (node (lf 1892581) (lf 1004411577682149384) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 8707691946493453205524) (lf 8658067577) (lf 8658067577))) (node (node (lf 1286173) (lf 981891933633462330) (lf 1286173) (lf 1286173)) (node (lf 1876165) (lf 963856088607408156) (lf 1876165) (lf 1876165)) (node (lf 16040960235) (lf 12819152934) (lf 16040960235) (lf 16040960235)) (node (lf 3162411) (lf 120957688315946) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221568645) (lf 3309923) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 963853888912556048) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8929188018558074372242) (lf 954868686333149238) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980582645) (lf 1062958370959122502) (lf 16980582645) (lf 16980582645))) (node (node (lf 5301739535) (lf 10939531280) (lf 5301739535) (lf 5301739535)) (node (lf 1515699) (lf 7084252369413516525592) (lf 1515699) (lf 1515699)) (node (lf 51133398212635) (lf 136347495825486) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599003) (lf 81373255860236) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159239) (lf 963864889196724268) (lf 12282159239) (lf 12282159239)) (node (lf 1532077) (lf 981868288093667352) (lf 1532077) (lf 1532077)) (node (lf 7315726437) (lf 1004421473555382284) (lf 7315726437) (lf 7315726437)) (node (lf 3195139) (lf 14093533220) (lf 3195139) (lf 3195139))) (node (node (lf 14832345237) (lf 981890277923356707) (lf 14832345237) (lf 14832345237)) (node (lf 13356277897) (lf 7896026213243641315372) (lf 13356277897) (lf 13356277897)) (node (lf 13429788191944845590572) (lf 1099000916034355242) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3391803) (lf 127555295051826) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208351879) (lf 3178869) (lf 11208351879) (lf 11208351879)) (node (lf 58827026571307) (lf 963864884028997648) (lf 58827026571307) (lf 58827026571307)) (node (lf 121510330671253) (lf 954868686601584698) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130803) (lf 1062972122102333528) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570256915) (lf 878304192119652376) (lf 5570256915) (lf 5570256915)) (node (lf 93696104730989123407855638) (lf 774702706307989528) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1567320846489067610) (lf 981902372954128470) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16980599029) (lf 118756651761676) (lf 16980599029) (lf 16980599029))) (node (node (lf 101715094462613) (lf 878307492130979886) (lf 101715094462613) (lf 101715094462613)) (node (lf 1135012671697289372) (lf 7895981168451274506268) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 1099008067021611204) (lf 945837291984273428) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3440913) (lf 972885277557686308) (lf 3440913) (lf 3440913))) (node (node (lf 1826977) (lf 119859854393422) (lf 1826977) (lf 1826977)) (node (lf 15638143113) (lf 1116987273641574444) (lf 15638143113) (lf 15638143113)) (node (lf 110620845065368920025317422) (lf 14967046232) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3293509) (lf 134153572876356) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1106053) (lf 3342675) (lf 7305793456577180106802) (lf 1106053)) (node (lf 6510092321) (lf 117658683703382) (lf 6510092321) (lf 6510092321)) (node (lf 1941701) (lf 954863188238057518) (lf 1941701) (lf 1941701)) (node (lf 8255332403) (lf 1004413779926663224) (lf 8255332403) (lf 8255332403))) (node (node (lf 5033517067) (lf 3441023) (lf 5033517067) (lf 5033517067)) (node (lf 59926403915789) (lf 963875879145439248) (lf 59926403915789) (lf 59926403915789)) (node (lf 9076798002144061571270) (lf 1117009268706312256) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955258445145505848) (lf 801715503818375176) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1243008891927830532) (lf 783715955829489692) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 8120705081) (lf 7896044216647034552344) (lf 8120705081) (lf 8120705081)) (node (lf 12987084341976450695256) (lf 122604673597448) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2105591) (lf 91269397528596) (lf 2105591) (lf 2105591))) (node (node (lf 6107144219) (lf 963870386754863158) (lf 6107144219) (lf 6107144219)) (node (lf 680003) (lf 9150449837458353291292) (lf 680003) (lf 680003)) (node (lf 8121032807) (lf 122608834625572) (lf 8121032807) (lf 8121032807)) (node (lf 3522845) (lf 134151559610406) (lf 3522845) (lf 3522845)))) (node (node (node (lf 872488965) (lf 3244381) (lf 9003056050843736145988) (lf 872488965)) (node (lf 3691372583) (lf 136352529055840) (lf 3691372583) (lf 3691372583)) (node (lf 12470512451469747699730) (lf 1135023666007867438) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1675407239156768882) (lf 990899676537126980) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 9887652997286160605194) (lf 105557411520528) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1071961176664260750) (lf 117654187327504) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311441764505) (lf 9298276011418640646208) (lf 119311441764505) (lf 119311441764505)) (node (lf 9445854497302812360888) (lf 118756383326216) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1677910023) (lf 1116999920441557020) (lf 1677910023) (lf 1677910023)) (node (lf 11585104751532957909018) (lf 1134990677303214104) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876131) (lf 1004418174752014344) (lf 1876131) (lf 1876131)) (node (lf 8658034801) (lf 972868784883023908) (lf 8658034801) (lf 8658034801))) (node (node (lf 10477894764999764770828) (lf 1116999922454822970) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1630279) (lf 1116978477548699676) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 1004410480183771174) (lf 16040943819) (lf 16040943819)) (node (lf 3359023) (lf 6789203553321033809962) (lf 3359023) (lf 3359023)))) (node (node (node (lf 882786900221427845) (lf 3244397) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 3825524745) (lf 1134990677302771728) (lf 3825524745) (lf 3825524745)) (node (lf 134704738771155) (lf 116560447143990) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664461525) (lf 1004421477716131914) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5301985295) (lf 7516741648) (lf 5301985295) (lf 5301985295)) (node (lf 2007219) (lf 8043483061248158040088) (lf 2007219) (lf 2007219)) (node (lf 138003542139091) (lf 1117010369560117334) (lf 138003542139091) (lf 138003542139091)) (node (lf 9298289549712696230074) (lf 801717702841630732) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13745439023113) (lf 94565516541987) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980074669) (lf 83570400690200) (lf 16980074669) (lf 16980074669)) (node (lf 7852630117) (lf 122605478903828) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 15838576676) (lf 3285391) (lf 3285391))) (node (node (lf 270359) (lf 105564055797824) (lf 270359) (lf 270359)) (node (lf 15638143175) (lf 837764096207568940) (lf 15638143175) (lf 15638143175)) (node (lf 15906676909) (lf 14966784056) (lf 15906676909) (lf 15906676909)) (node (lf 3350935) (lf 108863999754296) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 1116987273641295888) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9003002018649834406036) (lf 9150449853951027707962) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880279) (lf 1062977062656868447) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013707411) (lf 107212584894488) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 783709903281045528) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053766869) (lf 1135024762163822678) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249050869) (lf 134149814779916) (lf 17249050869) (lf 17249050869))) (node (node (lf 88520954912905) (lf 116561320198190) (lf 88520954912905) (lf 88520954912905)) (node (lf 516143) (lf 9150359765465805717532) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 1044916484390510612) (lf 7047274567) (lf 7047274567)) (node (lf 3178773) (lf 972888576092618788) (lf 3178773) (lf 3178773))) (node (node (lf 1826971) (lf 13087146062) (lf 1826971) (lf 1826971)) (node (lf 50033081278475) (lf 116559776186412) (lf 50033081278475) (lf 50033081278475)) (node (lf 62129856946281) (lf 15571083368) (lf 62129856946281) (lf 62129856946281)) (node (lf 3227975) (lf 127556905664586) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 9002893914660080746552) (lf 1597573)) (node (lf 105563922071704) (lf 1117010366271782998) (lf 105563922071704) (lf 105563922071704)) (node (lf 1941645) (lf 864786792409727022) (lf 1941645) (lf 1941645)) (node (lf 16443662547) (lf 1044936275599810616) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624254603) (lf 107212852977692) (lf 13624254603) (lf 13624254603)) (node (lf 15906218125) (lf 1116998268757737488) (lf 15906218125) (lf 15906218125)) (node (lf 9076798001593970114710) (lf 963875880890449984) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456441) (lf 1062924286098178056) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14295408787) (lf 864780749122306076) (lf 14295408787) (lf 14295408787)) (node (lf 12953526455) (lf 954868684319883288) (lf 12953526455) (lf 12953526455)) (node (lf 12987084341976450662432) (lf 14966390792) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2056439) (lf 101165002326036) (lf 2056439) (lf 2056439))) (node (node (lf 10537361555) (lf 1116999922186387510) (lf 10537361555) (lf 10537361555)) (node (lf 1728707) (lf 85769423798300) (lf 1728707) (lf 1728707)) (node (lf 16712016103) (lf 118753631862820) (lf 16712016103) (lf 16712016103)) (node (lf 3490079) (lf 9002839861568947552294) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409392645) (lf 3408225) (lf 8707836089169320017990) (lf 1409392645)) (node (lf 6912663591) (lf 138549404860528) (lf 6912663591) (lf 6912663591)) (node (lf 133605092925651) (lf 981880383795314734) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104933028083) (lf 1099000917779185732) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537246853) (lf 10939383824) (lf 10537246853) (lf 10537246853)) (node (lf 11289920813158002606098) (lf 1117012562409111568) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16711885013) (lf 14227996750) (lf 16711885013) (lf 16711885013)) (node (lf 9445854496202495295672) (lf 134149546344456) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 5838659591) (lf 783720897659125804) (lf 5838659591) (lf 5838659591)) (node (lf 12550758555) (lf 116558434009112) (lf 12550758555) (lf 12550758555)) (node (lf 1892515) (lf 1062972116733624328) (lf 1892515) (lf 1892515)) (node (lf 8657969217) (lf 882798990016725028) (lf 8657969217) (lf 8657969217))) (node (node (lf 86322065875085) (lf 105564055650368) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027664488512300269574) (lf 6862972516317008347180) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9224444023324234301610) (lf 1004421475300212774) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3277107) (lf 9002839863767970807850) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4764803079) (lf 3285391) (lf 4764803079) (lf 4764803079)) (node (lf 7046897701) (lf 116558701756432) (lf 7046897701) (lf 7046897701)) (node (lf 121510330785941) (lf 963870383332311094) (lf 121510330785941) (lf 121510330785941)) (node (lf 9298276040563618513108) (lf 1099000918181838922) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1224988445433233416) (lf 138549404860432) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16443187349) (lf 9297861658262689251352) (lf 16443187349) (lf 16443187349)) (node (lf 9224371956933029675162) (lf 1117012568583372890) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889558125) (lf 1098955282677268492) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 48932092846101) (lf 1116987273641295907) (lf 48932092846101) (lf 48932092846101)) (node (lf 2072769) (lf 1134990677303492632) (lf 2072769) (lf 2072769)) (node (lf 7852564517) (lf 860285395295158292) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 891810587452260388) (lf 3350935) (lf 3350935))) (node (node (lf 188431) (lf 105560633008192) (lf 188431) (lf 188431)) (node (lf 1908933) (lf 7896071249239915102252) (lf 1908933) (lf 1908933)) (node (lf 7584211051) (lf 13288333382) (lf 7584211051) (lf 7584211051)) (node (lf 3473729) (lf 120958627840056) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1677795333) (lf 3506553) (lf 1677795333) (lf 1677795333)) (node (lf 96218878664843) (lf 95663954444304) (lf 96218878664843) (lf 96218878664843)) (node (lf 1761367) (lf 9150548933142830039098) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 76974940848136) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 981891931351760920) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 783709905562746904) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053766813) (lf 1117012562409160794) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980549853) (lf 7969795157547918180364) (lf 16980549853) (lf 16980549853))) (node (node (lf 119307280490633) (lf 981891932828155950) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564847) (lf 783712103512260636) (lf 1564847) (lf 1564847)) (node (lf 16040927463) (lf 122606686879780) (lf 16040927463) (lf 16040927463)) (node (lf 3293461) (lf 1062977062656868388) (lf 3293461) (lf 3293461))) (node (node (lf 1826959) (lf 117661972848726) (lf 1826959) (lf 1826959)) (node (lf 12175328513094792527882) (lf 963864885774172204) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1657386792662171752) (lf 16375513183) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3162443) (lf 120960775323736) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 90117) (lf 3359055) (lf 129757136912476) (lf 90117)) (node (lf 4362346525) (lf 14227865667) (lf 4362346525) (lf 4362346525)) (node (lf 1663173) (lf 9298140892434703007788) (lf 1663173) (lf 1663173)) (node (lf 7986913395) (lf 1004418177570586674) (lf 7986913395) (lf 7986913395))) (node (node (lf 83572078723204) (lf 3391869) (lf 83572078723204) (lf 83572078723204)) (node (lf 8633859947400709554314) (lf 100062001020944) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48934106488855) (lf 105560633098304) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528306077785) (lf 9002641686692668473352) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 15944596496403) (lf 83570400452632) (lf 15944596496403) (lf 15944596496403)) (node (lf 4362543159) (lf 954863186761662488) (lf 4362543159) (lf 4362543159)) (node (lf 1826911) (lf 1135043453861691488) (lf 1826911) (lf 1826911)) (node (lf 1056863) (lf 7969876222341210996748) (lf 1056863) (lf 1056863))) (node (node (lf 7969714099905612644488) (lf 1116988376039227438) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1441222253865320480) (lf 9150404801462079504412) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16040911015) (lf 1826852) (lf 16040911015) (lf 16040911015)) (node (lf 3473689) (lf 101166210285606) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1204363) (lf 3342681) (lf 7969885260326791331908) (lf 1204363)) (node (lf 417827) (lf 119859854573658) (lf 417827) (lf 417827)) (node (lf 12322920488879339946054) (lf 95665028448302) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16846315699) (lf 891820484734795844) (lf 16846315699) (lf 16846315699))) (node (node (lf 1155085) (lf 94568939094032) (lf 1155085) (lf 1155085)) (node (lf 11142328850567594852366) (lf 136347495546896) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 66526963769369) (lf 9150566950839874437184) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905641238713) (lf 6567806576947399835656) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14295441557) (lf 116561320050716) (lf 14295441557) (lf 14295441557)) (node (lf 136901614297241) (lf 9150449835259330035736) (lf 136901614297241) (lf 136901614297241)) (node (lf 942187) (lf 882780300131205128) (lf 942187) (lf 942187)) (node (lf 2023615) (lf 129752305074196) (lf 2023615) (lf 2023615))) (node (node (lf 14698111115) (lf 107214866595898) (lf 14698111115) (lf 14698111115)) (node (lf 1459221259480481796) (lf 116558702444572) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742795) (lf 129749620613156) (lf 7315742795) (lf 7315742795)) (node (lf 3309861) (lf 108863060230186) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3539297) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981531652258) (lf 819738698689216528) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 133605092909203) (lf 1135002771931398190) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662549) (lf 990900776048754758) (lf 16443662549) (lf 16443662549))) (node (node (lf 1140973579) (lf 117660831105040) (lf 1140973579) (lf 1140973579)) (node (lf 12550824083) (lf 138546787516432) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 119853210615886) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 8707836055084459556872) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429659287) (lf 94568939372588) (lf 14429659287) (lf 14429659287)) (node (lf 12953542829) (lf 963853890657894424) (lf 12953542829) (lf 12953542829)) (node (lf 1990819) (lf 882782499154460684) (lf 1990819) (lf 1990819)) (node (lf 141304157634752) (lf 13153894436) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 14832378013) (lf 116561320345664) (lf 14832378013) (lf 14832378013)) (node (lf 1035945575395639430) (lf 9297942734051098345516) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930605) (lf 14966669354) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506487) (lf 115460666966066) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 10134560903) (lf 10134560903)) (node (lf 1333122668064702472) (lf 864785690750451728) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 119311307415701) (lf 1135007169977778230) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986896983) (lf 1044953867785797695) (lf 7986896983) (lf 7986896983))) (node (node (lf 3422724115) (lf 783715955561054232) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796951) (lf 954857689203441688) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332555816989) (lf 136353669906544) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025499227553884) (lf 101164465455116) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 84628054252200188107210760) (lf 819750800632234030) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 2072749) (lf 7084324429206577840156) (lf 2072749) (lf 2072749)) (node (lf 16443613413) (lf 1004410478975811604) (lf 16443613413) (lf 16443613413)) (node (lf 3293453) (lf 1062950674377408548) (lf 3293453) (lf 3293453))) (node (node (lf 1319063) (lf 1135014321366990912) (lf 1319063) (lf 1319063)) (node (lf 1908953) (lf 9298023798844391161900) (lf 1908953) (lf 1908953)) (node (lf 7449960495) (lf 14966997074) (lf 7449960495) (lf 7449960495)) (node (lf 3195205) (lf 120959433146436) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155655) (lf 3162451) (lf 134156257230956) (lf 155655)) (node (lf 6509830169) (lf 136353670520952) (lf 6509830169) (lf 6509830169)) (node (lf 14832722117) (lf 1116987273641852972) (lf 14832722117) (lf 14832722117)) (node (lf 7986896979) (lf 1004410481391730744) (lf 7986896979) (lf 7986896979))) (node (node (lf 5033271307) (lf 3359103) (lf 5033271307) (lf 5033271307)) (node (lf 24741897609229) (lf 102261024309264) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511432038939215151126) (lf 981901279884951616) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445950943320) (lf 7231790284410349322248) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1243008891927830546) (lf 1135014318682636312) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 8120639543) (lf 9150404799263056248856) (lf 8120639543) (lf 8120639543)) (node (lf 778319) (lf 1004384089891045384) (lf 778319) (lf 778319)) (node (lf 909375) (lf 828743699055018004) (lf 909375) (lf 909375))) (node (node (lf 7969822190145161560200) (lf 864791194952532022) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 565315) (lf 8043645193033766928412) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 122607894986788) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440925) (lf 120957419880486) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597587) (lf 3490139) (lf 8560262135479863541828) (lf 1597587)) (node (lf 6778363941) (lf 13087146080) (lf 6778363941) (lf 6778363941)) (node (lf 1728595) (lf 116559910273070) (lf 1728595) (lf 1728595)) (node (lf 68727597867123) (lf 1004418178778546244) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 24740957921293) (lf 107214597963792) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384938639) (lf 14227996688) (lf 131403384938639) (lf 131403384938639)) (node (lf 1549304248956297240) (lf 1135012667535917120) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 141303956054201) (lf 97865662087176) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 7822122132367603810436) (lf 107212853477404) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 136902151184537) (lf 83569326800920) (lf 136902151184537) (lf 136902151184537)) (node (lf 1925349) (lf 909801897895477256) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 8560172037099036901396) (lf 8658067569) (lf 8658067569))) (node (node (lf 15944730714125) (lf 102265520914490) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613957) (lf 9150548916650155622428) (lf 1613957) (lf 1613957)) (node (lf 16846266603) (lf 14966636582) (lf 16846266603) (lf 16846266603)) (node (lf 3260715) (lf 127554758180906) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000375941) (lf 3342691) (lf 10000375941) (lf 10000375941)) (node (lf 3825524773) (lf 83569326358544) (lf 3825524773) (lf 3825524773)) (node (lf 8929206032956583854226) (lf 864791190456238134) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905641205973) (lf 1099000917913403462) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3154239499) (lf 13087014928) (lf 3154239499) (lf 3154239499)) (node (lf 12416606357) (lf 702645109988229144) (lf 12416606357) (lf 12416606357)) (node (lf 67626072629275) (lf 981902380738756694) (lf 67626072629275) (lf 67626072629275)) (node (lf 16846315739) (lf 6789068428839538032652) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642887) (lf 963877534184423468) (lf 14429642887) (lf 14429642887)) (node (lf 1532061) (lf 981868289167409176) (lf 1532061) (lf 1532061)) (node (lf 7852597349) (lf 990868890211549196) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 14496235556) (lf 3219847) (lf 3219847))) (node (node (lf 14832345229) (lf 981890282822516800) (lf 14832345229) (lf 14832345229)) (node (lf 1777863) (lf 819749696624312364) (lf 1777863) (lf 1777863)) (node (lf 16980484331) (lf 12819251250) (lf 16980484331) (lf 16980484331)) (node (lf 3440955) (lf 129754318340146) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208417415) (lf 3195253) (lf 11208417415) (lf 11208417415)) (node (lf 32438613270539) (lf 981879282806915088) (lf 32438613270539) (lf 32438613270539)) (node (lf 134705007206549) (lf 8043645209526441345082) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130791) (lf 1099000919121363032) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570453523) (lf 864774695634100248) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 9150359763266782461976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1567305453124927516) (lf 9150566962934502342742) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16980599021) (lf 120955675049996) (lf 16980599021) (lf 16980599021))) (node (node (lf 119307280507029) (lf 95668451000366) (lf 119307280507029) (lf 119307280507029)) (node (lf 532543) (lf 8043555121041219354652) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 972858889748545556) (lf 1892455) (lf 1892455)) (node (lf 3457297) (lf 1044942872669356068) (lf 3457297) (lf 3457297))) (node (node (lf 1269911) (lf 10939531342) (lf 1269911) (lf 1269911)) (node (lf 1044953874094915720) (lf 963886880033259564) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16040943791) (lf 14967079004) (lf 16040943791) (lf 16040943791)) (node (lf 3342661) (lf 127556637229126) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 7748515314347014651954) (lf 1138821)) (node (lf 10805813401) (lf 117660831187030) (lf 10805813401) (lf 10805813401)) (node (lf 1613965) (lf 954865387261345838) (lf 1613965) (lf 1613965)) (node (lf 7718199347) (lf 1004418177973239864) (lf 7718199347) (lf 7718199347))) (node (node (lf 9597722763) (lf 3506559) (lf 9597722763) (lf 9597722763)) (node (lf 11611234445) (lf 981890277923356688) (lf 11611234445) (lf 11611234445)) (node (lf 8191327264458147414166) (lf 1135023667215827008) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775554793) (lf 828737101985251336) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 86321931657363) (lf 878297595318222876) (lf 86321931657363) (lf 86321931657363)) (node (lf 66524816023577) (lf 837753100017549336) (lf 66524816023577) (lf 66524816023577)) (node (lf 12986944728738600517664) (lf 1004393985495842824) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2105583) (lf 93468420816916) (lf 2105583) (lf 2105583))) (node (node (lf 3959644179) (lf 107214598307894) (lf 3959644179) (lf 3959644179)) (node (lf 1614019) (lf 9298023790048298139676) (lf 1614019) (lf 1614019)) (node (lf 7584161893) (lf 111057050353700) (lf 7584161893) (lf 7584161893)) (node (lf 3359007) (lf 9002812839971183280166) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409359877) (lf 3277149) (lf 9003074065242245660740) (lf 1409359877)) (node (lf 3154436103) (lf 138549404860512) (lf 3154436103) (lf 3154436103)) (node (lf 12470512453668770955282) (lf 963865984212058158) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1675405039932162148) (lf 1044942872669577284) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 9887652997285959254020) (lf 105564055535632) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071961176664227982) (lf 117655261069328) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16711885015) (lf 117661971955790) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302812229816) (lf 120955406614536) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3691192343) (lf 1135014318951071772) (lf 3691192343) (lf 3691192343)) (node (lf 11585104751532957843482) (lf 963886878691082264) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1925351) (lf 1004421473286946824) (lf 1925351) (lf 1925351)) (node (lf 8658034785) (lf 1062940778772611108) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127537679366701088780) (lf 1135009371618508858) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 56630687948871) (lf 1134992876326617116) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943787) (lf 1004411579695415334) (lf 16040943787) (lf 16040943787)) (node (lf 3506479) (lf 7231952432688632627242) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1105927) (lf 3260781) (lf 1105927) (lf 1105927)) (node (lf 7046897703) (lf 774704900767711248) (lf 7046897703) (lf 7046897703)) (node (lf 119311307530389) (lf 1117009268035223606) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980549861) (lf 990902975072010314) (lf 16980549861) (lf 16980549861))) (node (node (lf 11745222795) (lf 13087146000) (lf 11745222795) (lf 11745222795)) (node (lf 16443138197) (lf 702645111196188696) (lf 16443138197) (lf 16443138197)) (node (lf 120410684874907) (lf 1135024768069632086) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072701) (lf 828739301008506892) (lf 2072701) (lf 2072701))) (node (node (lf 48929945346069) (lf 94568939651116) (lf 48929945346069) (lf 48929945346069)) (node (lf 16980074653) (lf 1116976278525444120) (lf 16980074653) (lf 16980074653)) (node (lf 7315693637) (lf 1004393986301149204) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 16375513124) (lf 3293443) (lf 3293443))) (node (node (lf 270351) (lf 107215269396544) (lf 270351) (lf 270351)) (node (lf 14564253833) (lf 9150422824656682041388) (lf 14564253833) (lf 14564253833)) (node (lf 16980484269) (lf 13154902084) (lf 16980484269) (lf 16980484269)) (node (lf 3375425) (lf 111063023042616) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1140924423) (lf 3375481) (lf 1140924423) (lf 1140924423)) (node (lf 90068884532266470469812234) (lf 1135001672419213328) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 9002984002601856041108) (lf 116560715579450) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880247) (lf 1099008066416705644) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161191059) (lf 116561320017944) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 954858788715085848) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733455517) (lf 1117010363386036310) (lf 121510733455517) (lf 121510733455517)) (node (lf 17249050861) (lf 6789203536828359393292) (lf 17249050861) (lf 17249050861))) (node (node (lf 101715631349909) (lf 963865988708352046) (lf 101715631349909) (lf 101715631349909)) (node (lf 1581247) (lf 9297933718055750565916) (lf 1581247) (lf 1581247)) (node (lf 7047274535) (lf 1062930883168428052) (lf 7047274535) (lf 7047274535)) (node (lf 3195157) (lf 972892974139195428) (lf 3195157) (lf 3195157))) (node (node (lf 1237135) (lf 136352529055822) (lf 1237135) (lf 1237135)) (node (lf 58829979607051) (lf 1117009267364134956) (lf 58829979607051) (lf 58829979607051)) (node (lf 70926084186217) (lf 15839256684) (lf 70926084186217) (lf 70926084186217)) (node (lf 3260743) (lf 134153975529546) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138823) (lf 3178841) (lf 8117459206319666413624) (lf 1138823)) (node (lf 1335331) (lf 1117010368419266646) (lf 1335331) (lf 1335331)) (node (lf 15906414733) (lf 9150449847353957941294) (lf 15906414733) (lf 15906414733)) (node (lf 16443662515) (lf 1062954527768805432) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476787339) (lf 119859854393379) (lf 11476787339) (lf 11476787339)) (node (lf 129753983303820) (lf 1135012667535654928) (lf 129753983303820) (lf 129753983303820)) (node (lf 1777753) (lf 9150548936441364922432) (lf 1777753) (lf 1777753)) (node (lf 136905775325369) (lf 1098953083654012936) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 86321931657349) (lf 878307490923020316) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416639129) (lf 7896071238244798824472) (lf 12416639129) (lf 12416639129)) (node (lf 843877) (lf 801715506838388744) (lf 843877) (lf 843877)) (node (lf 2056431) (lf 107762072190996) (lf 2056431) (lf 2056431))) (node (node (lf 10537361547) (lf 1135014320695902262) (lf 10537361547) (lf 10537361547)) (node (lf 1613893) (lf 1116978477548552220) (lf 1613893) (lf 1613893)) (node (lf 16712016101) (lf 122610042732580) (lf 16712016101) (lf 16712016101)) (node (lf 3522847) (lf 8560262118987189125158) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483134469) (lf 3440993) (lf 8560262138778398425162) (lf 2483134469)) (node (lf 56628540137479) (lf 138551552344176) (lf 56628540137479) (lf 56628540137479)) (node (lf 133605361361107) (lf 95665028595758) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905641320661) (lf 909835982755938374) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11610988677) (lf 13086867472) (lf 11610988677) (lf 11610988677)) (node (lf 11289920815357025861650) (lf 7516979216) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14564368537) (lf 136353669906510) (lf 14564368537) (lf 14564368537)) (node (lf 2056315) (lf 8707664918298619166728) (lf 2056315) (lf 2056315))) (node (node (lf 5838921751) (lf 878297596391964716) (lf 5838921751) (lf 5838921751)) (node (lf 16845856939) (lf 1117009266021957656) (lf 16845856939) (lf 16845856939)) (node (lf 1990891) (lf 1099000913752653832) (lf 1990891) (lf 1990891)) (node (lf 8657838145) (lf 945849385739436068) (lf 8657838145) (lf 8657838145))) (node (node (lf 10537361549) (lf 105558351306816) (lf 10537361549) (lf 10537361549)) (node (lf 12027736546106338197510) (lf 783720898397323308) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941613) (lf 1004423674323501094) (lf 1941613) (lf 1941613)) (node (lf 3309875) (lf 7969876238833885413418) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2617368583) (lf 3375473) (lf 2617368583) (lf 2617368583)) (node (lf 7046733833) (lf 85768349646864) (lf 7046733833) (lf 7046733833)) (node (lf 117112149942421) (lf 9150548930943806783542) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023543) (lf 1004421478253002834) (lf 2023543) (lf 2023543))) (node (node (lf 1224996691971784716) (lf 138551552344080) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 2007189) (lf 6420241640352802766872) (lf 2007189) (lf 2007189)) (node (lf 9224371956933029609626) (lf 1135026967092887642) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926889558109) (lf 91268860657676) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 48932092846089) (lf 1116987276527599660) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953428125) (lf 9298275989428408090648) (lf 12953428125) (lf 12953428125)) (node (lf 6778560549) (lf 801722103908155412) (lf 6778560549) (lf 6778560549)) (node (lf 3211529) (lf 945853783786012708) (lf 3211529) (lf 3211529))) (node (node (lf 516111) (lf 107215269527616) (lf 516111) (lf 516111)) (node (lf 1613961) (lf 8043645201829859950636) (lf 1613961) (lf 1613961)) (node (lf 7584211047) (lf 14966898758) (lf 7584211047) (lf 7584211047)) (node (lf 3506497) (lf 127555697705016) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1677860873) (lf 3539321) (lf 1677860873) (lf 1677860873)) (node (lf 129204361732267) (lf 95665028186128) (lf 129204361732267) (lf 129204361732267)) (node (lf 48934106587207) (lf 116561118085184) (lf 48934106587207) (lf 48934106587207)) (node (lf 2039929) (lf 6567671468958578475016) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 89620398997528) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 9150368770466037219352) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353237) (lf 1135026961187209306) (lf 16980353237) (lf 16980353237)) (node (lf 16980484317) (lf 7231952416195958210572) (lf 16980484317) (lf 16980484317))) (node (node (lf 119309428007061) (lf 95668451147822) (lf 119309428007061) (lf 119309428007061)) (node (lf 1581121) (lf 783712104586002460) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 122606955348004) (lf 16577798375) (lf 16577798375)) (node (lf 3326229) (lf 1099005860212703268) (lf 3326229) (lf 3326229))) (node (node (lf 8191210140627507527822) (lf 119860995842138) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175328519691862294538) (lf 9150548925446248644652) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1657395039200723052) (lf 16376389748) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3195211) (lf 127557845188696) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 155653) (lf 3457359) (lf 134155183489116) (lf 155653)) (node (lf 6509830173) (lf 14228676704) (lf 6509830173) (lf 6509830173)) (node (lf 1810635) (lf 94565516967980) (lf 1810635) (lf 1810635)) (node (lf 8255348851) (lf 1004421476105519154) (lf 8255348851) (lf 8255348851))) (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 8633913990596238000266) (lf 100063074762768) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 65426915254295) (lf 1116998268757852224) (lf 65426915254295) (lf 65426915254295)) (node (lf 66528306077753) (lf 666607514057605128) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15944596496389) (lf 107212585173016) (lf 15944596496389) (lf 15944596496389)) (node (lf 35737953558553) (lf 7896026202248525037592) (lf 35737953558553) (lf 35737953558553)) (node (lf 794719) (lf 14965792804) (lf 794719) (lf 794719)) (node (lf 1007727) (lf 7969885229540465754124) (lf 1007727) (lf 1007727))) (node (node (lf 7969822190145161576596) (lf 1116999921649516590) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 17248559289) (lf 864776895597117468) (lf 17248559289) (lf 17248559289)) (node (lf 16577781959) (lf 122607492284452) (lf 16577781959) (lf 16577781959)) (node (lf 3490073) (lf 107763280150566) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335435) (lf 3359067) (lf 7969903274725300846660) (lf 1335435)) (node (lf 1368227) (lf 1117012567442522202) (lf 1368227) (lf 1368227)) (node (lf 12322848423038629232654) (lf 1116988373153202222) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16309182643) (lf 1004411581708681284) (lf 16309182643) (lf 16309182643))) (node (node (lf 15944059559947) (lf 107213926793232) (lf 15944059559947) (lf 15944059559947)) (node (lf 11142328850567594819598) (lf 117661971955728) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1549304248956297302) (lf 9298140903429819285568) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 136905641107641) (lf 6789167505832317108232) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 117108525670533) (lf 963877533110681628) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526425) (lf 9298023787849274884120) (lf 12953526425) (lf 12953526425)) (node (lf 942115) (lf 1004410478170505224) (lf 942115) (lf 942115)) (node (lf 1958079) (lf 134150351650836) (lf 1958079) (lf 1958079))) (node (node (lf 14698373275) (lf 116561320296506) (lf 14698373275) (lf 14698373275)) (node (lf 1459221259480481796) (lf 1117009266290393116) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742763) (lf 129757338239012) (lf 7315742763) (lf 7315742763)) (node (lf 3326245) (lf 115460130095146) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9463472261) (lf 3162467) (lf 9463472261) (lf 9463472261)) (node (lf 1035923583015338118) (lf 864774695634010128) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8929206034056162730178) (lf 9298276001523035996206) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028069) (lf 1004423676470984774) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1140973575) (lf 119857706909712) (lf 1140973575) (lf 1140973575)) (node (lf 133602945163411) (lf 6346382606463792283672) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133398278219) (lf 7516979278) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599027) (lf 9003074032256896827400) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159251) (lf 107213927071788) (lf 12282159251) (lf 12282159251)) (node (lf 12953542813) (lf 9150548914451132366872) (lf 12953542813) (lf 12953542813)) (node (lf 8929278100447367282850) (lf 909804096918732812) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 13288128548) (lf 3162371) (lf 3162371))) (node (node (lf 10537312397) (lf 963875884313002048) (lf 10537312397) (lf 10537312397)) (node (lf 1630405) (lf 7084369473998944649260) (lf 1630405) (lf 1630405)) (node (lf 13429788193594314408036) (lf 1004421475568648234) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3326265) (lf 118759201898546) (lf 3326265) (lf 3326265)))) (node (node (node (lf 11208302727) (lf 3506545) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 94563234840592) (lf 1400875) (lf 1400875)) (node (lf 134704738771093) (lf 1116992771199991862) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986798647) (lf 1044953867785855064) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570207763) (lf 819744752580083736) (lf 5570207763) (lf 5570207763)) (node (lf 30239992635415) (lf 7895981166252251250712) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718605853) (lf 138552693194864) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020102025498824900700) (lf 107761535320076) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 84628054252200188107194376) (lf 837765199141748782) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 2072733) (lf 774704903049543708) (lf 2072733) (lf 2072733)) (node (lf 15906676933) (lf 891794096455729172) (lf 15906676933) (lf 15906676933)) (node (lf 3326221) (lf 1098979471933243428) (lf 3326221) (lf 3326221))) (node (node (lf 1319055) (lf 14228676686) (lf 1319055) (lf 1319055)) (node (lf 1777801) (lf 116559775907884) (lf 1777801) (lf 1777801)) (node (lf 7449927727) (lf 14497079384) (lf 7449927727) (lf 7449927727)) (node (lf 3227973) (lf 127556503011396) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 155659) (lf 3227987) (lf 7305739413381651562546) (lf 155659)) (node (lf 4362346513) (lf 138552693776508) (lf 4362346513) (lf 4362346513)) (node (lf 15906463941) (lf 1135001672419770412) (lf 15906463941) (lf 15906463941)) (node (lf 7986896947) (lf 891813887665029176) (lf 7986896947) (lf 7986896947))) (node (node (lf 2885804043) (lf 3383707) (lf 2885804043) (lf 2885804043)) (node (lf 59926403964965) (lf 105558351282192) (lf 59926403964965) (lf 59926403964965)) (node (lf 103367511432038939215052822) (lf 116561118232640) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445950943288) (lf 8707529810309797806088) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1243006692703223812) (lf 774708756574732316) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 66524279136281) (lf 7084387477402337886232) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827035) (lf 105012487553032) (lf 1827035) (lf 1827035)) (node (lf 115457138689183988937637950) (lf 882786895388770324) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269787) (lf 878307492667850806) (lf 1269787) (lf 1269787)) (node (lf 581699) (lf 864776896805077020) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 122608700391460) (lf 1908841) (lf 1908841)) (node (lf 3473693) (lf 127554489745446) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 8707836088069808390212) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 136347495694371) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 63227757748243) (lf 116559910404142) (lf 63227757748243) (lf 63227757748243)) (node (lf 68727597867109) (lf 972885277557686335) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 24740957888517) (lf 102265520603152) (lf 24740957888517) (lf 24740957888517)) (node (lf 855780147877691534) (lf 136353669906448) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14564384981) (lf 1116998268758130752) (lf 14564384981) (lf 14564384981)) (node (lf 136904835801273) (lf 101164197019656) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1237015) (lf 89620667564060) (lf 1237015) (lf 1237015)) (node (lf 1116998273120780440) (lf 83570400542744) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1990885) (lf 1004413776705437704) (lf 1990885) (lf 1990885)) (node (lf 8658067553) (lf 8707836061681529323540) (lf 8658067553) (lf 8658067553))) (node (node (lf 51129237069837) (lf 107214866743354) (lf 51129237069837) (lf 51129237069837)) (node (lf 15369674949) (lf 9150566931048665137180) (lf 15369674949) (lf 15369674949)) (node (lf 15906726091) (lf 1004400584578973734) (lf 15906726091) (lf 15906726091)) (node (lf 3309867) (lf 129753781469226) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221601413) (lf 3211625) (lf 13221601413) (lf 13221601413)) (node (lf 2617548809) (lf 83570400100368) (lf 2617548809) (lf 2617548809)) (node (lf 8929206034056095482002) (lf 864791191529979958) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114405) (lf 1004418179181199434) (lf 16712114405) (lf 16712114405))) (node (node (lf 5301723147) (lf 7516479504) (lf 5301723147) (lf 5301723147)) (node (lf 16443187379) (lf 954848893110288408) (lf 16443187379) (lf 16443187379)) (node (lf 104576584825608357357961242) (lf 117661972037718) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 7969660049559096819724) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429905047) (lf 94568939520044) (lf 14429905047) (lf 14429905047)) (node (lf 2072763) (lf 9150566928849641881624) (lf 2072763) (lf 2072763)) (node (lf 7047258181) (lf 1062926485121916940) (lf 7047258181) (lf 7047258181)) (node (lf 3227907) (lf 14764703780) (lf 3227907) (lf 3227907))) (node (node (lf 8117288054694580748428) (lf 981890277923381312) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1908935) (lf 819749697698054188) (lf 1908935) (lf 1908935)) (node (lf 15906726061) (lf 14966734898) (lf 15906726061) (lf 15906726061)) (node (lf 3506491) (lf 134152364916786) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13356032135) (lf 3277173) (lf 13356032135) (lf 13356032135)) (node (lf 58827831877675) (lf 94564442800144) (lf 58827831877675) (lf 58827831877675)) (node (lf 9003002018649834406084) (lf 864793389479493690) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130775) (lf 1044956066809110620) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659219) (lf 864780748853870616) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 9297933715856727310360) (lf 101717107957927) (lf 101717107957927)) (node (lf 1567320846287716380) (lf 117655261151318) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 16980599005) (lf 127552744914956) (lf 16980599005) (lf 16980599005))) (node (node (lf 101715094462601) (lf 107214061289518) (lf 101715094462601) (lf 101715094462601)) (node (lf 516155) (lf 774704904257503260) (lf 516155) (lf 516155)) (node (lf 7449944167) (lf 1004421474092253204) (lf 7449944167) (lf 7449944167)) (node (lf 3490065) (lf 1062957271447273508) (lf 3490065) (lf 3490065))) (node (node (lf 1269903) (lf 13087014990) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 981901278542774316) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 15570821224) (lf 16040911023) (lf 16040911023)) (node (lf 3162439) (lf 129755660517446) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 9002902918560800620594) (lf 1204357)) (node (lf 12953329821) (lf 117658683834454) (lf 12953329821) (lf 12953329821)) (node (lf 1941725) (lf 864786791201767470) (lf 1941725) (lf 1941725)) (node (lf 16577896691) (lf 972882535221231672) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403029131) (lf 3539327) (lf 10403029131) (lf 10403029131)) (node (lf 15906218155) (lf 105559559241744) (lf 15906218155) (lf 15906218155)) (node (lf 9076798002144061571222) (lf 8043744292016778559552) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775554745) (lf 882780298319003656) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10268876947) (lf 878301993364799516) (lf 10268876947) (lf 10268876947)) (node (lf 8120639513) (lf 9150422813661565763608) (lf 8120639513) (lf 8120639513)) (node (lf 106390194929471084095537184) (lf 12818907144) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105567) (lf 6789167512429386874900) (lf 2105567) (lf 2105567))) (node (node (lf 6107127827) (lf 100066497790006) (lf 6107127827) (lf 6107127827)) (node (lf 1630403) (lf 116558702166044) (lf 1630403) (lf 1630403)) (node (lf 8121098345) (lf 122609103093796) (lf 8121098345) (lf 8121098345)) (node (lf 3408159) (lf 7969822193439333613606) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 7969903275824812474438) (lf 2483101701)) (node (lf 6912598055) (lf 138551552344160) (lf 6912598055) (lf 6912598055)) (node (lf 102158438020456222074355730) (lf 963865985285799982) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1675407238955417700) (lf 1062957271447494724) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 9887652997286160605188) (lf 105557613084688) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1466419) (lf 1117010363385823248) (lf 1466419) (lf 1466419)) (node (lf 14564384921) (lf 119860995244110) (lf 14564384921) (lf 14564384921)) (node (lf 9187586568371679461560) (lf 127552476479496) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 5838675991) (lf 783720896249823267) (lf 5838675991) (lf 5838675991)) (node (lf 12550824107) (lf 981901277200597016) (lf 12550824107) (lf 12550824107)) (node (lf 1990887) (lf 1044909887320743944) (lf 1990887) (lf 1990887)) (node (lf 8658034753) (lf 11408850980) (lf 8658034753) (lf 8658034753))) (node (node (lf 10478164982626875818004) (lf 1135014320964337722) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 56630687883271) (lf 1116978477548830748) (lf 56630687883271) (lf 56630687883271)) (node (lf 16846250155) (lf 1004413778718703654) (lf 16846250155) (lf 16846250155)) (node (lf 3522863) (lf 7969822195638356869162) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1006706695) (lf 3342701) (lf 1006706695) (lf 1006706695)) (node (lf 7046750217) (lf 783712100156669968) (lf 7046750217) (lf 7046750217)) (node (lf 121510330785989) (lf 1135023666544738358) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980549845) (lf 1044946171204460618) (lf 16980549845) (lf 16980549845))) (node (node (lf 11745222791) (lf 136350381572112) (lf 11745222791) (lf 11745222791)) (node (lf 1515669) (lf 702645112269930520) (lf 1515669) (lf 1515669)) (node (lf 9224371956933029675210) (lf 119860995293274) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084845) (lf 882782497342259212) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 31337759285257) (lf 94565516730412) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581229) (lf 1134990677303361560) (lf 1581229) (lf 1581229)) (node (lf 7315693605) (lf 12819005460) (lf 7315693605) (lf 7315693605)) (node (lf 3318163) (lf 828760191729549348) (lf 3318163) (lf 3318163))) (node (node (lf 221207) (lf 105560632983587) (lf 221207) (lf 221207)) (node (lf 15637995657) (lf 864785691690139692) (lf 15637995657) (lf 15637995657)) (node (lf 1135037413930598572) (lf 13154115652) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3408193) (lf 115461069619256) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1677795335) (lf 3424633) (lf 1677795335) (lf 1677795335)) (node (lf 90068884532267569981440010) (lf 864786790262095888) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9003002017000365523092) (lf 116560715710522) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781975) (lf 5460866824533992112136) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 963859940656201752) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418983) (lf 7895990173451506008088) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353243) (lf 9298276023513268551766) (lf 16980353243) (lf 16980353243)) (node (lf 17249050845) (lf 7305712370893166362636) (lf 17249050845) (lf 17249050845))) (node (node (lf 119307817394325) (lf 963877534318641198) (lf 119307817394325) (lf 119307817394325)) (node (lf 1564859) (lf 783712102304301084) (lf 1564859) (lf 1564859)) (node (lf 7449927751) (lf 1062972117538930708) (lf 7449927751) (lf 7449927751)) (node (lf 3227925) (lf 990910671452045348) (lf 3227925) (lf 3227925))) (node (node (lf 1564823) (lf 138549404860494) (lf 1564823) (lf 1564823)) (node (lf 12175328519692063694914) (lf 1135023665873649708) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13577380161132323242088) (lf 15839518828) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3293511) (lf 118761349382226) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204359) (lf 3211609) (lf 8117513249515194957880) (lf 1204359)) (node (lf 303139) (lf 1135024766928781398) (lf 303139) (lf 303139)) (node (lf 1062970471896088716) (lf 9298023799943902789678) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16577880275) (lf 1062950674377728056) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476885643) (lf 107212584452112) (lf 11476885643) (lf 11476885643)) (node (lf 1433647) (lf 117653516173328) (lf 1433647) (lf 1433647)) (node (lf 66526963769431) (lf 9298122889031309770816) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956283625) (lf 91268592222216) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537345173) (lf 89620667285532) (lf 10537345173) (lf 10537345173)) (node (lf 16711622839) (lf 8043645190834743672856) (lf 16711622839) (lf 16711622839)) (node (lf 876645) (lf 1004400582565707784) (lf 876645) (lf 876645)) (node (lf 2056415) (lf 118757188632596) (lf 2056415) (lf 2056415))) (node (node (lf 12550643867) (lf 864793393975787578) (lf 12550643867) (lf 12550643867)) (node (lf 178127595151426) (lf 963886878959517724) (lf 178127595151426) (lf 178127595151426)) (node (lf 136355080093924) (lf 120952655151140) (lf 136355080093924) (lf 136355080093924)) (node (lf 3178789) (lf 97867943788586) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630618117) (lf 3473761) (lf 8560262143176444936274) (lf 4630618117)) (node (lf 100617059360903) (lf 1135043458626453624) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410819158163) (lf 1116988373153349678) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712114419) (lf 1004413780866187334) (lf 16712114419) (lf 16712114419))) (node (node (lf 11611119757) (lf 14228414480) (lf 11611119757) (lf 11611119757)) (node (lf 12550856883) (lf 136347495694352) (lf 12550856883) (lf 12550856883)) (node (lf 136903762026649) (lf 138552693194830) (lf 136903762026649) (lf 136903762026649)) (node (lf 8389615707) (lf 8707691939896383438856) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268893331) (lf 878301994438541356) (lf 10268893331) (lf 10268893331)) (node (lf 102816351084699) (lf 1135023664531472408) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925315) (lf 12818939916) (lf 1925315) (lf 1925315)) (node (lf 17249050873) (lf 972870983906312228) (lf 17249050873) (lf 17249050873))) (node (node (lf 14832345243) (lf 107215269249088) (lf 14832345243) (lf 14832345243)) (node (lf 12027736550504384708614) (lf 954858790057263148) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68727060930667) (lf 1062972118746890278) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326259) (lf 8560172049193664806954) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4764852231) (lf 3408241) (lf 4764852231) (lf 4764852231)) (node (lf 7046897673) (lf 85769423388688) (lf 7046897673) (lf 7046897673)) (node (lf 134704470319253) (lf 9150566945342316298294) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121147495) (lf 1062972121699680338) (lf 8121147495) (lf 8121147495))) (node (node (lf 1224996691971784712) (lf 878287699444989976) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 134152768077972) (lf 6715389545532692463640) (lf 134152768077972) (lf 134152768077972)) (node (lf 9224371956382669815962) (lf 14227996768) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366109) (lf 93467883945996) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 84626873552489231146975240) (lf 1116987273641484332) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16980123821) (lf 6420241642551826022428) (lf 16980123821) (lf 16980123821)) (node (lf 15906709733) (lf 860288693830090772) (lf 15906709733) (lf 15906709733)) (node (lf 3326217) (lf 1098976173398310948) (lf 3326217) (lf 3326217))) (node (node (lf 778255) (lf 1116998271643877440) (lf 778255) (lf 778255)) (node (lf 15638143173) (lf 864785692898099244) (lf 15638143173) (lf 15638143173)) (node (lf 7584211023) (lf 13557555274) (lf 7584211023) (lf 7584211023)) (node (lf 3522881) (lf 129754720993336) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9739988966106397196292) (lf 3187075) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129204361715851) (lf 1116988373152940048) (lf 129204361715851) (lf 129204361715851)) (node (lf 65426915254355) (lf 963875879145553984) (lf 65426915254355) (lf 65426915254355)) (node (lf 66528440393817) (lf 6789032397843495747592) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 14161436819) (lf 107212585041944) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651826838) (lf 9297942723055982067736) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832803997) (lf 9298276025712291807322) (lf 14832803997) (lf 14832803997)) (node (lf 9445872513900345131228) (lf 7969822179145682452492) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 101715631349897) (lf 107214061436974) (lf 101715631349897) (lf 101715631349897)) (node (lf 1441187619047669792) (lf 9150368772665060474908) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15638257863) (lf 516132) (lf 15638257863) (lf 15638257863)) (node (lf 3375385) (lf 1099008059235991588) (lf 3375385) (lf 3375385))) (node (node (lf 1318945) (lf 119860996104282) (lf 1318945) (lf 1318945)) (node (lf 15772377291) (lf 9298122878036193493036) (lf 15772377291) (lf 15772377291)) (node (lf 1657395039200723048) (lf 860288695843356722) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3244363) (lf 129756868477016) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 286725) (lf 3490127) (lf 129757942218856) (lf 286725)) (node (lf 2214797329) (lf 14228414576) (lf 2214797329) (lf 2214797329)) (node (lf 1941707) (lf 1116987273641721900) (lf 1941707) (lf 1941707)) (node (lf 7852679251) (lf 1062972119552196658) (lf 7852679251) (lf 7852679251))) (node (node (lf 1006739467) (lf 3506557) (lf 1006739467) (lf 1006739467)) (node (lf 8633913991695749628042) (lf 1116992771199516688) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 65426781003799) (lf 1135012667535769664) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528305946681) (lf 6272559592575707807752) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10182728842672787832836) (lf 1116982327987077144) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524816023607) (lf 819738701508034584) (lf 66524816023607) (lf 66524816023607)) (node (lf 778331) (lf 122610042732607) (lf 778331) (lf 778331)) (node (lf 974959) (lf 9932406804) (lf 974959) (lf 974959))) (node (node (lf 7969822186296669536392) (lf 1135002774548742190) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1153027620231119008) (lf 954868684588318748) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577781927) (lf 105015708942372) (lf 16577781927) (lf 16577781927)) (node (lf 3375389) (lf 108862791794726) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597579) (lf 3391835) (lf 8560199085085080240196) (lf 1597579)) (node (lf 1400995) (lf 1135026965952036954) (lf 1400995) (lf 1400995)) (node (lf 12322920488879339945998) (lf 1135002771931119662) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9224480056519836713138) (lf 909834883244310596) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 24740152582155) (lf 95668450738192) (lf 24740152582155) (lf 24740152582155)) (node (lf 96218744414351) (lf 119860995244048) (lf 96218744414351) (lf 96218744414351)) (node (lf 1549291054346977304) (lf 105560633245760) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 141303956185305) (lf 7231889363602151653384) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14295474325) (lf 981891931620196380) (lf 14295474325) (lf 14295474325)) (node (lf 16711688377) (lf 116558433730584) (lf 16711688377) (lf 16711688377)) (node (lf 106994141370981130044981282) (lf 891787499385962504) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445859000902036996286) (lf 7969795161945964691476) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8043618171440365453450) (lf 963877535123947578) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1745093) (lf 1135023664799907868) (lf 1745093) (lf 1745093)) (node (lf 7181262891) (lf 134155384815652) (lf 7181262891) (lf 7181262891)) (node (lf 3424553) (lf 118758665027626) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10000343173) (lf 3260771) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981061849222) (lf 116558433288208) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8043744303020015894674) (lf 954865387798216758) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104933028053) (lf 1044943972181205062) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3154255887) (lf 119859854393360) (lf 3154255887) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 6715317487938654404632) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626206978123) (lf 136347495694414) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599019) (lf 666609713080860684) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642899) (lf 116561320181804) (lf 14429642899) (lf 14429642899)) (node (lf 16980123835) (lf 9298122867041077215256) (lf 16980123835) (lf 16980123835)) (node (lf 1876069) (lf 1004418175020449804) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 13556596772) (lf 3187075) (lf 3187075))) (node (node (lf 121506572181645) (lf 963877535526600768) (lf 121506572181645) (lf 121506572181645)) (node (lf 15637995717) (lf 954863188103839788) (lf 15637995717) (lf 15637995717)) (node (lf 13429734148749317144620) (lf 1062972119015325738) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3359035) (lf 120958225186866) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355786375) (lf 3539313) (lf 13355786375) (lf 13355786375)) (node (lf 32438747504683) (lf 116559775629328) (lf 32438747504683) (lf 32438747504683)) (node (lf 134705007206597) (lf 864793388271534138) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986667575) (lf 1062968266563772504) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570224147) (lf 878301993096364056) (lf 5570224147) (lf 5570224147)) (node (lf 65424633159703) (lf 774702705234247704) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725987057693) (lf 1135043459767304312) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245805) (lf 115458116829196) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 84122774184073) (lf 864786796906020910) (lf 84122774184073) (lf 84122774184073)) (node (lf 16979959965) (lf 954857689471877148) (lf 16979959965) (lf 16979959965)) (node (lf 16443547845) (lf 1004411578487455764) (lf 16443547845) (lf 16443547845)) (node (lf 3375377) (lf 909834881834975268) (lf 3375377) (lf 3375377))) (node (node (lf 1564833) (lf 117660831105102) (lf 1564833) (lf 1564833)) (node (lf 1908873) (lf 94564443078700) (lf 1908873) (lf 1908873)) (node (lf 7449731119) (lf 14496292952) (lf 7449731119) (lf 7449731119)) (node (lf 3260741) (lf 129755526299716) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277139) (lf 8707691962986127622194) (lf 77978150488493595035746308)) (node (lf 6509830161) (lf 981902379597906006) (lf 6509830161) (lf 6509830161)) (node (lf 1810629) (lf 9298276000423524368428) (lf 1810629) (lf 1810629)) (node (lf 8255332435) (lf 1004411580903374904) (lf 8255332435) (lf 8255332435))) (node (node (lf 2885902347) (lf 3408255) (lf 2885902347) (lf 2885902347)) (node (lf 59926403964941) (lf 116561117970448) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311441748167) (lf 116561118363712) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445950812216) (lf 9127100424) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1243008891726479364) (lf 878296495806578716) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 4362543129) (lf 954865385784950808) (lf 4362543129) (lf 4362543129)) (node (lf 1827031) (lf 74773166325768) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 972858889278357524) (lf 2105595) (lf 2105595))) (node (node (lf 3959660571) (lf 116561320263734) (lf 3959660571) (lf 3959660571)) (node (lf 614467) (lf 864776897878818844) (lf 614467) (lf 614467)) (node (lf 7584161895) (lf 108858027065380) (lf 7584161895) (lf 7584161895)) (node (lf 3490077) (lf 129753513033766) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3178845) (lf 8707908145663846449220) (lf 1089541)) (node (lf 1368103) (lf 136350381572192) (lf 1368103) (lf 1368103)) (node (lf 12470512453668972421186) (lf 1117009267498352686) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13724936103172250681444) (lf 1004421477313478724) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9887652990688889487364) (lf 107214866432016) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1071961176664260774) (lf 138552693194768) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 136903762043093) (lf 1135012667536048192) (lf 136903762043093) (lf 136903762043093)) (node (lf 9445854497302812360920) (lf 107761266884616) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1677910035) (lf 107212853608476) (lf 1677910035) (lf 1677910035)) (node (lf 1531963) (lf 1116976278525296664) (lf 1531963) (lf 1531963)) (node (lf 1876163) (lf 945830694914506760) (lf 1876163) (lf 1876163)) (node (lf 8658067521) (lf 11140382756) (lf 8658067521) (lf 8658067521))) (node (node (lf 51129237020685) (lf 102265521045562) (lf 51129237020685) (lf 51129237020685)) (node (lf 14295801989) (lf 85769423945756) (lf 14295801989) (lf 14295801989)) (node (lf 15906726059) (lf 1004403883113906214) (lf 15906726059) (lf 15906726059)) (node (lf 3326251) (lf 134151828045866) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221666949) (lf 3178861) (lf 13221666949) (lf 13221666949)) (node (lf 7046750245) (lf 1116976278524854288) (lf 7046750245) (lf 7046750245)) (node (lf 121510599237843) (lf 9150449851752004452406) (lf 121510599237843) (lf 121510599237843)) (node (lf 16712114389) (lf 972888576562495562) (lf 16712114389) (lf 16712114389))) (node (node (lf 5301723143) (lf 10939662352) (lf 5301723143) (lf 5301723143)) (node (lf 1466517) (lf 7895909108658213191704) (lf 1466517) (lf 1466517)) (node (lf 104576584825608357357895706) (lf 117661972168790) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 9395535884) (lf 16846119099) (lf 16846119099))) (node (node (lf 1253401) (lf 107213927219244) (lf 1253401) (lf 1253401)) (node (lf 12550774941) (lf 9298140881439586730008) (lf 12550774941) (lf 12550774941)) (node (lf 7047258149) (lf 1099000914021089292) (lf 7047258149) (lf 7047258149)) (node (lf 3260675) (lf 15570108452) (lf 3260675) (lf 3260675))) (node (node (lf 270363) (lf 981891934036115520) (lf 270363) (lf 270363)) (node (lf 1630345) (lf 9150404810258172526636) (lf 1630345) (lf 1630345)) (node (lf 16980484325) (lf 12819300408) (lf 16980484325) (lf 16980484325)) (node (lf 3522875) (lf 107764488110136) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7305658333200028598407) (lf 3309941) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 32438747488267) (lf 94565516541968) (lf 32438747488267) (lf 32438747488267)) (node (lf 8117540287063797563540) (lf 864793390553235514) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712130743) (lf 1062970465587028060) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 878307490654584856) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 7084333434206809341976) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853205) (lf 1117010363385905238) (lf 14832853205) (lf 14832853205)) (node (lf 141304224719085) (lf 129751768203276) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 119309428007063) (lf 116559910821934) (lf 119309428007063) (lf 119309428007063)) (node (lf 516151) (lf 774704905331245084) (lf 516151) (lf 516151)) (node (lf 7986815079) (lf 990873288258060308) (lf 7986815079) (lf 7986815079)) (node (lf 3522833) (lf 1098986069003108388) (lf 3522833) (lf 3522833))) (node (node (lf 1564827) (lf 10939662414) (lf 1564827) (lf 1564827)) (node (lf 58829979639883) (lf 116559776055340) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407344877742) (lf 15570108511) (lf 131407344877742) (lf 131407344877742)) (node (lf 3211591) (lf 118760812511306) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 8707746009480191049784) (lf 1335429)) (node (lf 12953329817) (lf 117660831318102) (lf 12953329817) (lf 12953329817)) (node (lf 1810573) (lf 954868685796278318) (lf 1810573) (lf 1810573)) (node (lf 16846332147) (lf 1004421476508172344) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476770955) (lf 107212584542232) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125901) (lf 105560632983568) (lf 130303739125901) (lf 130303739125901)) (node (lf 9076798002144061472918) (lf 963875879816708160) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775456473) (lf 972852292208590856) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 117108525670547) (lf 878304192388087836) (lf 117108525670547) (lf 117108525670547)) (node (lf 11511308769138242404376) (lf 864774696573861912) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 12987084341976450695200) (lf 9127583752) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105535) (lf 97866467393556) (lf 2105535) (lf 2105535))) (node (node (lf 6107389979) (lf 107214598438966) (lf 6107389979) (lf 6107389979)) (node (lf 1663171) (lf 85768350056476) (lf 1663171) (lf 1663171)) (node (lf 13282196226605860044900) (lf 122609640030244) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3473695) (lf 8707691956389057855526) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630585349) (lf 3375457) (lf 8117540278809540624454) (lf 4630585349)) (node (lf 3691307015) (lf 136352529055856) (lf 3691307015) (lf 3691307015)) (node (lf 120410953392339) (lf 9150548926545760272430) (lf 120410953392339) (lf 120410953392339)) (node (lf 1675407239156768868) (lf 1062972120760156228) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 10537246859) (lf 107215269134352) (lf 10537246859) (lf 10537246859)) (node (lf 32439284424723) (lf 119853210615824) (lf 32439284424723) (lf 32439284424723)) (node (lf 136903762043033) (lf 14227865678) (lf 136903762043033) (lf 136903762043033)) (node (lf 9445854497302006923448) (lf 129751499767816) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 5838659603) (lf 783720904101576748) (lf 5838659603) (lf 5838659603)) (node (lf 16845856947) (lf 116558433878040) (lf 16845856947) (lf 16845856947)) (node (lf 1892547) (lf 1062924286098661384) (lf 1892547) (lf 1892547)) (node (lf 8657969249) (lf 828755793682972708) (lf 8657969249) (lf 8657969249))) (node (node (lf 10478164982626875817996) (lf 105558351282211) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12027736550504854511682) (lf 1134992876326748188) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15772246187) (lf 1004418176765280294) (lf 15772246187) (lf 15772246187)) (node (lf 3162419) (lf 8707691958588081111082) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2617319431) (lf 3211631) (lf 2617319431) (lf 2617319431)) (node (lf 3825508361) (lf 864776894657298448) (lf 3825508361) (lf 3825508361)) (node (lf 134705007206611) (lf 963870382258569270) (lf 134705007206611) (lf 134705007206611)) (node (lf 16443547861) (lf 1062960569982378058) (lf 16443547861) (lf 16443547861))) (node (node (lf 9346855575561) (lf 136352529055760) (lf 9346855575561) (lf 9346855575561)) (node (lf 2007225) (lf 9150287705672744402968) (lf 2007225) (lf 2007225)) (node (lf 8191345281055680184474) (lf 119860995424346) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732019293) (lf 972854491231846412) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 48929945329673) (lf 107213927350316) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581213) (lf 1116976278525575192) (lf 1581213) (lf 1581213)) (node (lf 7852564549) (lf 14966489108) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 882803388063301668) (lf 3326211) (lf 3326211))) (node (node (lf 221199) (lf 105564055928896) (lf 221199) (lf 221199)) (node (lf 1777861) (lf 954868685662060588) (lf 1777861) (lf 1777861)) (node (lf 1957999) (lf 14966882372) (lf 1957999) (lf 1957999)) (node (lf 3440961) (lf 118759604551736) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1140924421) (lf 3449251) (lf 1140924421) (lf 1140924421)) (node (lf 102816082665643) (lf 116559909863440) (lf 102816082665643) (lf 102816082665643)) (node (lf 9003002018649834291348) (lf 963872581281824826) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577781943) (lf 630578717038575624) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 963877532842246168) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 783709904489005080) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853149) (lf 119854284406874) (lf 14832853149) (lf 14832853149)) (node (lf 16980549869) (lf 7748434228663000907788) (lf 16980549869) (lf 16980549869))) (node (node (lf 101715094446217) (lf 981880387217866798) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564855) (lf 954858788983521308) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 1099000914557960212) (lf 6912794663) (lf 6912794663)) (node (lf 3277077) (lf 1044953867785797668) (lf 3277077) (lf 3277077))) (node (node (lf 1826967) (lf 138551552344142) (lf 1826967) (lf 1826967)) (node (lf 12175256455500754599946) (lf 963864884700430380) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13577380161132323242088) (lf 16376127604) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342663) (lf 129756465823826) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335431) (lf 3277145) (lf 8560262128882793775160) (lf 1335431)) (node (lf 319523) (lf 119859854442586) (lf 319523) (lf 319523)) (node (lf 61028197556295) (lf 116559910125614) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880243) (lf 1062972119954849848) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624500363) (lf 89620666875920) (lf 13624500363) (lf 13624500363)) (node (lf 61026049777679) (lf 6443089936) (lf 61026049777679) (lf 61026049777679)) (node (lf 53332287348761) (lf 981890278326222912) (lf 53332287348761) (lf 53332287348761)) (node (lf 141303956283577) (lf 8707610875103090622472) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 117108525703317) (lf 107212853329948) (lf 117108525703317) (lf 117108525703317)) (node (lf 106115288719513) (lf 864774697781821464) (lf 106115288719513) (lf 106115288719513)) (node (lf 942181) (lf 860288693024784392) (lf 942181) (lf 942181)) (node (lf 2023663) (lf 120956211920916) (lf 2023663) (lf 2023663))) (node (node (lf 14698127515) (lf 878307492936286266) (lf 14698127515) (lf 14698127515)) (node (lf 178125514752004) (lf 981901277469032476) (lf 178125514752004) (lf 178125514752004)) (node (lf 1925227) (lf 122610311200804) (lf 1925227) (lf 1925227)) (node (lf 3227941) (lf 101166478721066) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3490145) (lf 8560280160873489334360) (lf 2483200005)) (node (lf 127005875364007) (lf 702645106632753168) (lf 127005875364007) (lf 127005875364007)) (node (lf 133605361377491) (lf 1135002771931267118) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664576213) (lf 1004418178912763974) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 774704907278172292) (lf 14228676624) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12282388627) (lf 138546787385360) (lf 12282388627) (lf 12282388627)) (node (lf 16711884953) (lf 117654187327566) (lf 16711884953) (lf 16711884953)) (node (lf 8389615675) (lf 8707745983091911983112) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268893319) (lf 864785697394393132) (lf 10268893319) (lf 10268893319)) (node (lf 9224227823600260169882) (lf 8043744270026546003992) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 9396019212) (lf 1925283) (lf 1925283)) (node (lf 17249050817) (lf 11945787428) (lf 17249050817) (lf 17249050817))) (node (node (lf 88521223348365) (lf 116561117970467) (lf 88521223348365) (lf 88521223348365)) (node (lf 15503909063) (lf 783720899605282860) (lf 15503909063) (lf 15503909063)) (node (lf 68727060930661) (lf 1099000915765919782) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359031) (lf 101167015591986) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4765048839) (lf 3441009) (lf 4765048839) (lf 4765048839)) (node (lf 1333122668064718884) (lf 1116978477548142608) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 134705007239381) (lf 100063075106870) (lf 134705007239381) (lf 134705007239381)) (node (lf 8121147479) (lf 1099000918718709842) (lf 8121147479) (lf 8121147479))) (node (node (lf 1224996691971768328) (lf 774708756306296856) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1499191) (lf 7084324427007554584600) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 136353669906528) (lf 1810525) (lf 1810525)) (node (lf 14020102025499227619436) (lf 6789167508031340363788) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 84628054144109948558278664) (lf 1116999921515298860) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 16980123805) (lf 6715389547731715719196) (lf 16980123805) (lf 16980123805)) (node (lf 16443580645) (lf 828743701672427540) (lf 16443580645) (lf 16443580645)) (node (lf 3178765) (lf 882806686598234148) (lf 3178765) (lf 3178765))) (node (node (lf 86441664369572614215221262) (lf 1116999922857476160) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14564237449) (lf 864785693971841068) (lf 14564237449) (lf 14564237449)) (node (lf 7584210991) (lf 13556768842) (lf 7584210991) (lf 7584210991)) (node (lf 3547567) (lf 134152767569976) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10268778631) (lf 3219847) (lf 10268778631) (lf 10268778631)) (node (lf 6862972516324592599178) (lf 1135002771930857488) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48934106587159) (lf 981890277923471424) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528440295513) (lf 7231754255613330292744) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 7748434236364146507923) (lf 83570400190488) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 6863008534118911098904) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053717661) (lf 136347495825504) (lf 139103053717661) (lf 139103053717661)) (node (lf 1056891) (lf 8707691942095406694412) (lf 1056891) (lf 1056891))) (node (node (lf 119309428007049) (lf 95668451278894) (lf 119309428007049) (lf 119309428007049)) (node (lf 1441222253865320504) (lf 7084369465202851627036) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 15638257831) (lf 1564708) (lf 15638257831) (lf 15638257831)) (node (lf 3408153) (lf 93469628776486) (lf 3408153) (lf 3408153))) (node (node (lf 2214830105) (lf 14227865635) (lf 2214830105) (lf 2214830105)) (node (lf 14698504331) (lf 981879284283686956) (lf 14698504331) (lf 14698504331)) (node (lf 1657395039200706664) (lf 1004410480989077554) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3293515) (lf 134154915053656) (lf 3293515) (lf 3293515)))))))
set_option maxRecDepth 524288 in
private def p30828 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdd419f4247844a091a121c225048509261128248850b089c142504b8136412a226c3990899111e1cc84468483089412044998a1e126224bc50f092d1256287849485ef0ddc17b42fb86ee0bea163c229058d0a1e113828687870e541e1444b8732112a248c50f0921124e287849289bb143426e44d98a1a136226bc50d09ad136e28684daa2cb0e548b25161864645828aec4b522b9449e1cc9126a237089c88d50898a1e42223fcc3770ff141c61129070a30321a4319517f90761e0643b8780856309041238583056145f682882470afe0faa3cac79503bd45ee02083a2a2f3043c8bbd101074545d607291368ef320d43bc810c8f4f21dc3d35145828645140c14819908220623e0c8770f8145ce83782b8a2e301ec756516f8c660e8c8b6c7e910dd45ae0719136a2d3441c437516780d2034c12246b980ca1ae2155c727055607ea8b2c06d0b120f0a069c0d501a600b21d1c38b0745458e29b8021048945861bb866f02820bea8afc5050e761452224c399089145760a19146a2b7080c8acc18f0369455e1028843036a1e463ef8790a28708448a145198a0a14628aac37702820bda8a9c83b10eb21dc43a4b01862a0c2c1888b00a2a315fc2ce514f80ca011c041514d8f6e1f828a5c7110e321bf289bc38b0082043488083a2889318942244c4f989e44da8a4c399072611ca8a3c50f0cea0efc24b51458a1e41448948675092d112607e8448a287141439d851521723eb28a0c3970b6e151289fc1e103d6060289ec065010544ee2d280890a4e09c442587af8fa21eba627c30f0612313a89cc1e903ee060289bcb0b06062c8a89ac0f3089544ce00c8021010544c68929128a25f011c095912d803a020a895c50f098144a60328246a24f14342878444a24b161c2c187268573088c15c512384260602890c39901e6112288fc3990891419e112857f04851ec683387b0a23b031c152511b8b6e027c14242b386f20aca88cc2af222f17b42f58544a22b11ec2544bad87860faa55ccc01175a02ac55c4efd95ae3b3652780ab15d53b2e766815b02ae3b2a766cefd02aa3b327dacf191d5a055c7eb4f159d4a3c540ab8fb4a2271c6438786b6a2231cac370510f828612521d0c03d074144360f081eb03051fa641a87e8a21707840f58188a213420c0865107906a1de2882c38b035e0e94881d0af22031fac3bdc7d10ef543fe295852d0da141462c49050a1fb15742bf86c4a1f7177c1b880c705452176441888510b90e0e396836b04220e0a87cc5df0b8617ea87bc72f070143d628287370a2d43ce1c583a18aa60e82878c5550b4a0884044908f04e243be3d4879ca1db1824071810d057243ae3db8770a1d31b1439e8726a1cf0e5428783c2a1cb1a643548726a1c7055c08650e1812209c23dbc87d0f6d437e78d81571fc1437686e85590aaa40ca86ecf6d0aa23dba0c5cf43049a3e120c3c18703c6062a86dc0fd08990ba61b782e8a1b300dc1d0807d0eb61f8a821c36b2085435e01b83a0a1ab127c59e50d38fa6434644687b0a19f3c1c1268f10a19b20e43c4c8850f11432e0a18188a1931cdc28285dd0852431e2fe86c7a0ce200a362c6c70d8a1512122c225048941461129050870f0dcc3a08321070d43161b98386a187157c351859ca183064426750bf8bbe17f285ec5df04620a9285dc5050422410c28b90b98fb620fe420883ea16f0dbc11885df054a076417550b5809603b401650b38282085c18f8188a16312e42cc86aea143149c85085c8a15f038c08750ad8aee017c1de475b90fe1d6a35cc06d07d51ad635c87110d6942ae428879ea153204c446877ca14f1b742e450a58e8e1f82851c5272143213c43e8844a13f1b7431a508f843a00ec847509d8b46171a84dc5a5051e171a84cc213030906e605f81b9037e07ea84bc3a10b9242563f2885190e22142849c1bb017d42460e080be8ea31d444368634a11f0a4411647f98cf2053417d41718ff221f43f0416782e2059c0fd43a58aae01041d2508d81ca043a845c5590459422633c814d0929421e10281df0a2a1e4c4468836a10b0e4430380e50865420e3d0877790b21dda840c1df104e22143ca507f816641f63fc887d0ebd41ee349869d0e4d41e60f281e305661c7c17e50778b5e15140138284a0eb0dbc099866105d61a443df888d10e541ce36484d88d4f025c05f46978d2e1a9c39350718afe0bbc0358246a0d7168c2e440ef82b61a1c5274007800e001483540ed81de03b40fd506f8f6e21f4434506d86f20ac2835c60905711fd641a87f4a0d31c342fe888b20cf223442d47ed90fa1fe23a3c7470fd91ea643e87a8a0cb1fbc3fd50618b4a41823e2c14303f51d663ac87c4901f1d44407484d8ae20eea3a5c74b10991ee63a887b88fdf1d2c3f750638d063bc2830c84f0b91417e3aa87aca0bb17243fc887d109d1ffe39585fc855b0de415647558eaa1ffa82dc0df20b320f43b5c8630ed5415e0a3814b005905160a481450059415609f813d0059414e06380dca0a301b4123504f8f8e22344404fad86d60e0a76ecedd05223eb2826cecf1ea20a3c79a504b844a0a9c13f504985223bc2552caad155212745525047842605040c4504580d201ac0fd439f87160e7a763d045208e00c401a8ec6a08f4114742803b1ce941160198039007e39da821c2110701) (ReplayFast.packedGroup 6 0x1f6a92dc0c901b51d3e91183a28263204c41b8518825f04c409782b90f721d3a92cc7b10bf506660cc819b00591e5e3b58796a2ff216c2fd41658a3245fc0b2524f8bbe031c41b883d21a21dac43090fb249e036a92bc76510a949563388726a4a7179c213461f8c3e1c9a928c5e70545493e14785faa49b1f6c925c83f0a311d563aa8798a49310dc26c87190929491e3978faca48b031c06d524389ce49063968516a47f20f4430876b106e434406385df247b42fc449825501b948ee0c786bf066548e62d782808f8b143c3e252379f5a1b8c91ac86d0fa948ce08d8113005948c68df85faa45f16ec20e522d8a3245fc0b1522b817204940e6519f8e6e467c8c252298156487a904c7392411489e15682b30bd60a12912c7810ed1488e3d287eaa443416428c521f818e099c06d90fb243b43443b3521b83e6060290cd1bd02c5485e0688428a42b139c8e852138d9e13728e8c205015646148e8883d03ae1dac06d46658d7e063c1b684e70e5a0814282883710721f1c3c4886d06660cc40da81b70dc61b8486b80890b4a182407185c7109e1ea43db884504e20ae433285e5108d48460a082faa39717748e5520f818e48367d691d901b5482e2ef9209a3be481e8e185faa40b1e444445203832e1b0c1995201874e11b28ffc197099d47f6132829aa3f707940f98182a3f3050417e51f780ca09128fac28d1efd47ce8cf8516a3e315fc12251ef833e136a8f6c5dd084d47ae0c884e523d31af426751e78dee11da855c5550522423c85585c8a3a308148e851e58426047c0e651b98d7e41dc2ef826710b643443e391b90545478e43285fc8e03069436784da8bff1c7c24b45f98bfe1c042fc51e1840a145a8efc20323bb1ce47d651db81ba47663b687daa3af1cec7d651d58b9e194437e51d3835e3c828e8d185239f43340db51cd8e763eb485c8516a397032421351c990c217f2821c73b2085471e8b68636a38b1b2426d51c38fba219a8e0c7890efd46fe8d98518a37b1e143ed51bb9d721b7475b51b983ae0cca821c30f208546de2ee85fca36b145c8d9c83f10c946c64018766a35f179c15251ad81ba46ae8a285fca353203c3f351a78d7a13328d2c0c90ead468e42e86e2a34314548cfc6e3233b21b441c519ba30a466682c80dca32f09547a751958fd21e628c9c7af0f3546463ab8836a31f01ec05580dea31b0854862406180c2018c0fd518b8ea61e628c4c55d0b39461e10b90c4a0b7416c8c2517d83be212a8b3c0db0bf645163b78866a277006c04151318aae45ba88ec07b1d1d44662ae9150a20b02dc016487d8d7a21f287ec0c901b943e67a185571ea543de39690f189ce1452876ce791d6e0a3c75050e39dda401c1478faaa1c304d484350d990c217ea86bc6e10aa21b8a155c379055506e602581b8a183088489d50878a0a421a84bc38b212d0ac611282b0a17708948be50b1844a4512857c3792231429e1129130a13f088c876509187164362845c22522cd41e601990e2a0ef1cac87c5075861a41d2829c22720ed313e2a8909e96031544853489586d642ea449c371223922465808c4e911f089487e488d86d643da445c29121e122161c590d691070104882487f8b4e438243ec507218121de0f39078909b0e344264871807e422a431c0452121210602090ae906b19ac85842a386e20a8a139c22104e509d6110827484e30884138482b841a414a28bc5050a2d0ede1c683b6877b0e341de42eb86de0baa152c37105490a861b882a087f30e3c1fc422d843a08b215dc22305750e061b5838086ff0dac1bf437d86d60df23efc041073d0e761c5839c88630e4421843b9871a0ee21ddc38d077510be1c8842e886b0e4421a44cf8a0e133a213c50b084d1e4e3ef87928fbb1f7c3ee47cf8fbe1f3a3dac7df0f691dbe3ef876e83bf21040ef478f90821e3a403c841100d1f46420882a8edb21043b6478590821e12007c7d1001d1e963e887a48ecb1f443b2475d8fa21d723dec7d10f791d4e41a8752904320d44104763906a1d8a430c86310c120164318804902f21dc40b486d910a220a413c885104d1f2644287c8908f22344234757911a1d5a412c88d1049204e44688129007223440147c7911a1f1a3dfc88d0f7d216642c886c90672164419481f90b2207a418c87110611ff643887fc8ec321c43b045e990fe17a240ec87f1039211643e88448e8b21f43a2480b90fa202a386c8950e19215e447870c9097224c386484991221c32423c88b0e1917a642b85e88a4f211c2934845908a149a3cdc84b0a4d1e66424852683bf1e640ef47978f2e077a3c9c79b03bd1d5e3c981de801f1d5c00747538ea6003a3a7c74f001d1d363a6800e8e931d2400747458e8a003a198c36d06610cce1b68332899b141c26644898a121222245c50909151236284848c884b142c21244238a16108a214c50b08510fde1c783f687f70e3c1fd43f5871e0fd2219c3910865145628285148a23141428845138a0a144a8afc21122bd41ce2869072a2530894894510f8a1e443a8a0c227228144d61cc9134a30b083c87a51838e76410a86dc62521b50e961c583a4a11f155484750ad871a42b2157c379055d09fe113827e8507089c1414281844e0a0226ac50d09a910061cb840085f30ddc17c42fd86ee0bf217fc37705fd11161cc8444867f)) (q (ReplayFast.packedGroup 6 0x1dec087537d8732436a372c72d0dc94de65d38b9f89c22e7a003c55710d221bc3db87e9000e0e8a91bc72f0d7a48da308c6110d7e0aea96ac21706564312568cad125aa2b4a875c0e30c12043487582baa6bb4d7455a534d8d9213529a4c6830b2d4d0604591a8a5af15c402c83baa353168c1fc510985da091a70dc77b021937f6884908e9abb19e496b4d59a3520e8a11cc73b0a2d08de6bf937d1a7a35fc6e9823704720b5c6ac84771b52093c1268ded26fe34526acc29906ea0dcc9a642399be608e42ad80430e9e4de411642379ba635fc9c082371a79311e3ab87d284db080c92f4237846e08e46e0426b8ab6010c9a4423985264d0211bcdcb1aaa08dc6ac8df6846f038c2ad8043071636a410f837506f218243a788710512311c11b82390462304c135826d231535666fe8d590ab6010c9a48da9188e0b8416b8d5c9bfb156c0218da906ea0dcc9cc8dfd01c64e7462382e105ae386c37b9384988f0dd41bb8379188e30441338bc6a73b0a646f94dfd9b520b5c1258dfca72f03ac9cb539b8ab6010c1165399851a4d529cbc61308654e569ad884aa727156c02183a2a6930a249a453918b4a17229c7c7dd10f54e3642c8852a717147c1d153898e6a0e029c2d38506d1016e10f808d00b6003a9c3c53b0cb14cd615c93350f754e160d49178a7034e046bf53838c6645a408745c78b4a171a9c0c2c926f94dfe1bb837302fe1ab4196537d9b52092c6e7537b858e4dde300863296031694580536d811613141fd4da9a6da35fc6d4825b26ed4de61468dc0a6ef4c9468a537582b2043292bc08b07f141ae059925720d54db69b68deca6e7186488f537181ca04329b7c6dd212d4db61bb8da906f2419a9b5c7f50f314d5e1ba837706f20a049ab827ea6d34c843d88892a6cf0c0c62953658fce182442c8632a6c71864079845d223d4d8604480aea497492c3e1535f81c64d2c8b49078a697152c9a5535d8942128c5584ab5956a293c24f8abca6b7142c06881de8e931fbc3a44a4394860c1c52253598c9e1aba9a5c60926954d5e299801b04914d562ad804326914d4e2b883b6a6a302442d383faa69f022c059534d8df6072c1b4534b8d0618ca9a4c74f045941d63949074a68f03f431282c6a68b028c8fe5337a66e02ba9a1ccad061a31329a0c37506f24cca91cc37506f248e299fc60901c64cfc15c87bb0f6e441c434810d062618ca99fc307060a4cea99ed16902194cee08691690c654ce604480b2a66f1d843cf53358fd20e8a999c09704fd4cc62b8932f80b20ef2996c61301d610c2065c0cb05494cae116863310b21e82994c6090c654c9e194812303094c961bb83792647019412053218bbe17ea97ec4a125f94c7e1b686bf108d4c7639c931b841a483298cc227044a0aba311c4430931187e311861ea62f1afc3715279805a034c93c52818b1a4a041f5525381a2494a267c1430305073e41f87d10a2e073c267529d841e032494e8518a62b04d4399931384164c460b0878110761462987c1a50d9e1362986c73d0c8e1aca94bc72d252d4c2e8ec8380a613063c35f8330a60f1cb42708516a60b083c92d5303874e11d2980c66702760baa97fc4e7036d4bf609a865f09154bee12b8f4ea5f3156c1d152f7864e1d0486252f59ea2096480352f39d5a3f6c12d8f40a5e320ec41e887510c21a4438385f4a5df128c24f8cf4a5db051401682bf05f542d604b822721694bae75e81571e514ba62728ce0a5cf08140c884e3239f473c28a40fb861a03ea972c30d0266198417552e39dda0a447a752e19dc60a447a052df89423332601d2df1806138c5b952df89c2139c5b551b78b2a46da96ecf4b1ffa0a4477452db8bba211a96ccf4b04b23fea96bc14d093148b6105922ca5ab138456c52d38d7a47ca968c20b02c54b3e32f868e81f704cc96440f781f603dc0fd52cd886e1242965d21102820b3c0c252c98e66082c251922ca58f067c1fe84daa58b2d6c2708b4ca587084c88284bb023e060a960c7370b861af427086e2a57f0a2c6bf528d82764a328ebc2670d86065c8eb92bd86664aee3e487d4a57316bc14152b7a1a60a8a95ac21123ad47fe36191fea56702ac767517f908e45fa958c0c904024abe92192ada0b2036a955c0d5047a0aca3cbc79701b54aa6107850501ba1d9c3b58757107a054c28c52a7808a02fa952c43709294646282849f026a464428c52a3855a07cc17f52a18b6a0a1294fc6bd0dc549fe93f81b4a53b109c402c80510794a6e0a68496a533050c24b52978a2a46768ce86e0984b03240638c24a3e71cb48f9529581a60aca945d28b086e1c6426c529387320e5c26b5291833e13f408b843d039a102426b522b84ce43ea882c4fd03d604fc09e91e524564412947c1d901b94a3633382e8a51710dc26b849507fe415a944c8370a2d4a1e1ff81a309b54a1639582010b864a0e0559166a50301c406e51b1a362037293fc78f0f9943662e1872d230a467c41e870521b149f612e85fca4f7012c05f527984f241b293bc4bb030d1d5621484270ae21d541fd5275886e4222939c0af24e31d943f5526f8fd60e8a3d6c7530f59486690c8380a4db0184041526ba33a145223fc7d103221af40ef847f099949a60a08184a4cf08448e65265902e20ea931c8271071498603d80dca4bf3eb40db925d8f1e) (ReplayFast.packedGroup 6 0x369c01e85a5051e02242a4850d212e0e8c3f087eb10161d9416980b31b0a1394273939719aa11746cb462f8dba18ba3cfc38b160242541d0479d9b4a10366f8840d0f3a35d43cf8d3984b634e23cfc259049e387c9fa8dbc8f3b355c3cf85a5059616dc206879d007637c42a78dc71bc64f249c08e0b1bae11746f5936f1bf5371e10e854f0076143c6e38ddb22ca093c6d54dc7872216942b88403080a375c6f5909707461b743f08dfb108a0b4c3098dcc99f733ec2718d008f3f0b2c2db8dc28f3b0a441458dc6881b0b2c2db840d0516370a206c03b1be2153c3ce87eb074610323cecdf10f4a4fb2206c2cb081a375a165c2cb1aae360c20a803b1be2153c10e8de11bea0a4484785a30116382c3cf846908d61e7272cc6830a9645ba726d3e90fc51e761c7879d0f461fa41d18e2b1c722d2430388448f3f14343d1879f0ec6214405985c91c9706a436985009c7b0724286846b278938861b78661108d38462d782849c1711649c04db58ae615c46cacd7922ca364255cc2110e760e0485c915e8597355c9f98deb05962ae41eb87150e421abc1d3871d0e2a143466c8cdf09c2339c20886fc957337ac9f982cb15724f241eb83a70a1e14346ca8e731cd536566f8871d0e2a14343418e5b098a104437e93cf1cd134b669686850d06385a696ce6b0d12388255ccdf11cb234b455c86850d063844728817b08c644aa696c7150e420f5c3574ab995720f5c7284ab9a792393428783c51c7a11ec1d38cd0859737ac9f98df115724f646eb838b0a9a00f41658d2d1c9a396430383a30fc236d4422821d1b2936d628785730ae236d48b28e3c9a5b37c42a693d927cd2d2e0b883a285972ae416593d91bc50b2e6f882cb169634b412d8d9496970f9455c42cba7e62ae46f882cb1b4e096c1f28d3a8597148c6f58ab91bae00f46f8854d07461f8440584c5085e1f9c42c82cb07ca18cc3428b4b02f6096c6904b4b8d0a126c2868b4b0b2a33da5a5c50d262a16545a54d8b8192083c62ed22101b90b2e6f58dd70a4600f46f8854d07461f84405916f1be21a149f58d850596362a5a4c50f0ae615c46d891651c492ae66f593f31be21c5439086af157238a471c8e2f0d062d247258db1230236c471781f70a1e1c842868cd919d633e4512846d093e436c5a68dff05fe05dc62e82e11c1546062b9821f0d06152c1c784c51c564e049bb93bd0c024602725ce391c5e1a0c2a5838f0a1e14348b28e250ae2392c2628e2b0732436c9c093771bfe4ef43008223230321148c04e4b83ee143c390850d19b233ac67c8a2508da127c86d9377169a14d40bb82fb2251391626484c722f92d266f8850f1a4a09546d8916507d52ae639093f30e2a1abc6f58df116922ae434286831c2e39141278d9a9c8b143c6dc916527ed2ae67228ab89b7f143c6dc91651c812d266f88b490ae615c46e44b499be239ac01e854d07461f843f68e5926da1d1c1c587210e2a1abc287850d15721a24710939d1c960e6486d83b11c12088c4228b491b7e4fde1f593f582ee453a5a4c3b10a1a42b49ee849d09420fbc5a4817707d5392e6f88dc91c960f3c12a8d3aa73b39ac287850d08da39ce72f84c519aa12746654e458a9a14842b985711b9200f48b74dc98a1e36fc8b28e4a957300f42a6838b0146143c0f8850d1c8a396473583a30fc21fb49b6939d0732436c9c08e09044621142d185a71ce637249de8ceb19f2127c5a691e5052a2ae29dec50f07de331c66084e3093e2e6c08f93bca73b14342368e5f098a33629bbc50f0a1a4e729b6c50f0a1a148c300936d273a397a722c03d0a9a14341d187e710b239142368cd919be138431b4e458a9a143c28680f326ee11326ddc50f0ae615c46dd91651c894fce16d8d56a4df00f4059876524dd4fc62d785d4a7df028c91753ed8a9e00ec11653eb898a4e5a9f4c74b0b2d4f9e01e83a30fc21fb49b68de2a7cb16bc2b193e38dee0a542ea537f873e4dfc3f553e18d1621d442453c1901e4f029efd3df0a1e334424f8cdea7bf143c96fc4a325bd4f7602f857707754f6e2518cc0a1cf111c893801d0a6a439a416c20b0e661454414d1530d211846303913080b718243bd85570716210407186350c6607fc0c8861105760ae427284cd026620a441687c10f9e1e4c972805b24754f662299380a7af182431a53d582e243ca9e9c553073941fe83f83faa7a31dec08453cf8dba336a9e6c7510fcd4f2e071810ca793116c9c04b01851e2c0270dce1b07452e9e2868ba719b6138c67053c78aa6425a2dbc50d013f027c2db8400a78b1be428053c38eee4f063f3839ea77f0b5c0c240cf803602fa066c0cd019e1d129decb2b093a2cba9ddd2350dbd4ede28693b6a773143c286937ca58b04348b4d1690c6948362868b4d09c60d9456b4b4f8a1a2b440f481f109c24b145988b3d0e66049c0e680a306ae2944592820f01924832568cad127722d242738b4ea773138c2728b54a76f2cd459b84e315994ed62ab9136a7671f7c70dce1b0fd549460689250a76308149d7c7610a2d4eb625393ab903a1f8a95bc0d10bce4ada9d4c0e50c0e462a9d3c7390bba08349d2d1c907014e8e39b91850ec346cc2fe474d8ec21d329d0c73906fd47268e487d8a73f48d4370539d81e611329c0c50f0a1a4e029c2c619224d4e060798446a6ff))) (q (q (ReplayFast.packedGroup 6 0x12c095547987320e54248547784520e643128544a8eb12e435b46578cae2b8a46fc8df11c215124a7c94d129e1512a39c307016951c61609210a8df1b0c0cb84cc887310e4887546d833e0732a35c20514ad51a627a84daa8cf050c25892a4a893125ca248490a8cb026c14154638d7a06443709205a40a06d2a30c7c90f29517e189888ca4d749ac98b540986265022a2ec07124591d360cf84f709b513e627c91ee81671d3405951c1a3820572a2dc7330a3151660a682fe8dcb49ac3725457864a461aa2ac13b0915514e03d80faa8a31c4c38f83270d61455e8ab8516a89f433428a544d86260c14632544b89ce2ae22fac7310be951260a3844aa88f136c26a81a1223d492e399924aa88b197c246524b8416492aa21c7370a31510639b8510a4974b94251924aa87f127c667543d8cc20c34348465789462fca1d6c657075950ee36a8846a873053417e4bf797ee5032a1bc203111950d641387d4a86713f48f25431a5aa2dc2a17c33505b950b60719078a85733fc5ab849f19e550a618a8b208ad301ac12343ad875a15a2849c0952125509e10592d2a84b13d437e5423a832338aa10c1a5067d507e0368244a83b0e049c78690a837323c9268cdc98b304d40998c58a8332ce42518cdca81707b4a0582aca82f13bc21b846ca82b128c60254138cc204cc8be541180ca018c17f540f8e66082c2518518819f00440674ae595ce12745724bf7894612845fb540d95d6301c24f8bfaa78f00dc9e3524d8422493299ac0331d2921ce30480e326690746439887b0f7e1f7417581d10701502e19c809d244d502610484a3249b1cec9269182a80f008c05f540589f61bf2414c8290a3102d63308690816302d400180b0a2a7454c28c45f58bea1a4443a885ea8070104a00c60922614ffe3db82baa7fb182407182baa7f7043c00680b2a7f3038c71f53f385520a026fec03b1bf949e698c927882cb082c0b25191841646428c7c201231d430614790c0a7bf19c49ef462f8aa218ba969c4e125a54da62ef9368a64b4b8c80352ff840a4bfa965c31b259544160f19104a4171ce4905520f841a483a853d325214d4ef62bc93bc91ef081447b5385841e4e1286dc4e321b504c624e8130a2f715348bd5327897a4c9a9adc37126b54ba627192e8a3ab13ec8ea51cd841e473285ec371217909c614782708c4719c431152c789ee4b1a923c203248d490e102924287430e2c1d0487f844221fa85bc30b0cc242da9f4c54d110909c604485a504e14f9e2ab83a2a7bf150c2a09057005a0f0424b529b8cf24a6a9ecc5790af61c9a81ec4f320794f3e04b809320d940fe28b8805085140f621b93cea07740ec81f84c520794f3e0cf84d8a78b1b2c9e253c983d6078c0e653c5833e10fc27b84d8a77b16a42ae8544a5f7097497d539d863a090a9cbcda9049a345247bc4e30a2923d647a88f70a89416e101820d041228fa517c49d20b5286650c849f145d4e1606392ad2309497e102873b24bd225639d8894a703170c39585faa6f303242ee8428a6eb186c32c536f812e0a129b6c7130e361bf298ac73d0d5d4b563a092d4a59f01ec533520d8972460632786b4a2e717749d1516f8652061286dc19121b543be10281b4a1cf083c98350db840a06da84bc307060a2d4a82dc733259d38fe30482b882631ccc105813125f9387e40584309c1f11ec9964df5838a025c149927a9b8f03940718e029b7f0c7c0c246198c3211325a7c3b1169d36ee9bc8ba09b3f0b5c6cf4db58e664b9a6cfcdd104b2360a438c0e30c1245cc9a5421d843a21c4877887e9b2b1c54287872122721ac42604b4f8b1a0faa5a6c50f0a1a439a5a4c50f1b2915ce2878ddb22ca36aa2b7c0e526e911461d3847282a315c42b98b491b7e37d45a785710ae62d246df8db5060215bc28d85210a1e2d346e486a508a245941e98dc702a20b346d64451969e010428d8db50ae215cc5a48dbf169a372435283a30fc21edc180856f0a4215ac6d98d9f2252371c0a882cd1c01054602083a30fc2202c3db8dbf0a1e038c89b82b9029e054417584c10f86114440c8e0f091a10c26cfc2df05da380407182b8969b2d3c0208b4c976f01041d187e10f6e038c15c92e5226d2d3628d852116992d3e2b88573169236fc6da851b0a42355c6cf8bb7008637245a6c59122dd2d262b885731c7e37245a68b4920b6367a5a6ce1f0ae215cc71f8dc90d06126c390858d0e2a1abc6da8b4f1aae367c5a6817704b6371a5a6cb3b08d22d325a7ce1f0ae215cc71f8dc90d06126c390858d0e2a1abc6da856b0202425c86d8b4d08aa2cea5a6c50d169a2d4c6dd920d169d436e0fb81e903060c6c1e491291b65425e70f85710ae638fc6e486830a361484319886f220e383c6cf80e51ce5387e2b985710e42126c2c687151c7e1abc9ef8dc91b3e387c82dc6830a3614846de4e73807e043271fc2d71b69387e1d38b489c1f143c6db91651c7d37d61eb8b489b8f143c69491651a2536d62b985711b6a09646cf4dbd808645ba6dac50f1c1e45946d74d9f8a1e36d26bdc41b1b1935d604b8282976f1a945db4cfb84b634625dbc17b08ca44aa580c45d27010266286809908011e7e107905a881b33ec5db42cb8596101c2068d568f3b115c9c2440d8f3a103416585b71be235ec2028d9f0f3e100c6c6479f8f3e) (ReplayFast.packedGroup 6 0x1c9a08dd10d0399044e08d811306f2034c0fd819b2465558e98c802d01a601941595561841a5492aafc3970726107230cc4770c3211baaaec20d1f59556e98580daa10705040c04107a106041a9c3c563270e1752aacc5290a661752aabc5ab0ba9555619491f8aaa704048ad5551a4a2494c40387b2a40f367c6f841118e72481c1bf410b82220014085554f8aba14cc2d590e50b394ec639b93b0a3a7474c776553d872a54f2aa6c2a92a21552e39b872d195d55265c68cab09ca327aaa3ceed2a8b0a2c7d5554380660e8a8ebc21123ad3de62ad8f78a9df16eca7754b58e6252d290bc5e7242d4fce2d993f2aa8300dc9f354718ce651c227cc6c909f110e63388438a87319e4a1c541f8b12507a311c1470c454b1e36692c69c8b141c722447f8a0e11fa945d293251504be099812e975b53645d654b9a972510aa9fcf8d04963d3a80fc4fb0caa3e5609184769ec3407c7b0824f1f293e6e37b82dc9e633e6c12c82531e613e6e7bb824b1f3550361878ed786222cea5fbc2591dad2b96a068bf715c954f62c08544a4473f747e78ee31e82154ca9e9223211d3cde1488f36aa7b0e8c9c9803d1da54136399851499a33f6c7a0824f1f052866a7286870d124022508ccd119bd241e5088a19120d284682688fb09422842826c4a3093a23d276ed04d2a523b741458eeeaa77093c7c7553995c62fbc24f8bea9293151446f894f093e2522a9bc7a70fad54d60b681faaa6708248da5193a3263372a60d08905825302a98cf4b1ff6093c7c4552f991a2e1c2718c8aaa230194a88552d83d61362418c8310fc954ae2ab839ca317155c020918aa9cf00f4a0054bb9dda093c76d543f86222d4a2fac6610b2a17d28e1c2031e6546d68e194e8a32750fc59c4fb78b4e464c43f4f97a97632a27b1c737236a17ea799d4e729d13a7e09480509d333a7c7b18f331d313a7e7cb8f3304963a7a7cbcebd049a3e5a799c25704a23cca77fcf631dfe0a2c7db5529a09a0a3476e5527a00e537e75b825b1ea137f60718dfca387470ca6f5525a3ba539e8e194e6aa4700f489851c79d9e3c1c0d78f4c9f33095c1268f98a317471c1d1405f80be462a7bdc5571ef524064808a15093e28a2a90c31106162f1274ec2571d39547e1468f9caa3b00dca00551ba6aa3aba3d5c8590f5554662ac900aaa2f09447975515803a091a7bcc5530a9a3de2a89c54f0aaa156c81755118b060912a87c0432801543601b9130a1f343e42ac855b1fd1542e1468f12aa133e9c1468ffcaa07465c75a95031d1d465ea8491971e5d542612d824d1f19541e75a82591d1d54160ab8f1eaa07096c1278e9caa03181c31a43f982e20fe2750ceb71d1e0a3475054ff9d623e241268f4aa9fb3f949aa8f4ea9f73ac47a5825b1ff54ebe39b93aea9f30cb41649458a9ef192498a54a78552529a787cf0f02aa3d82a7ac041226153ce31294c09d1700fc74554f18df20b72a77c55321b93a96752828d1d25501632a9404a9af3d3c7d5828d200d53467d0828d1e853e8e7a2828d1f45425ea6b9096a9731cdc3b051c98e7247248ef54af831e09b2563cac729a1526e648949b1631425ea5894ae81ef03dc2234ac786262b1a630d09718c20c4c5835495a92a52e2a76c19109c643baa75c65508d953a639c8380a977325c2508b1ea92b52ec1899494a9cf1ce42fd51b3a36617e2a72cfd71ff61a147ff54e381e204aa918c73724615386108873b0a3242e495a54df8e7217daa6ec6490d613346668849f1675536e32486b2a96f1ce42fb91c323b9528ea5b8626a5bf4b7ca518b368913197c24454d9872a0e4c1f554d7a96208241018ad281fb03f423954d58d7e063c90254d38d7a064427284cca40b481437154d197060c1456b4c61a12e3182a5cd4b9121117be2c085eea2a71ccc24e9153145d533e0f581f301424152a66d23b0f9a20fc92154cb8cca490a8c8c191232143c639484a321e145f6284865f22f95326250810102c1413e827923aa98f451c2a254c589c22e2aa61c2110a3120a6399865f093a20a2a60c0fd0895507608e9122950f1984183941c94872a1c5218313061a2a02543ca99149e0c1454354bf8b5217baa5ec4ef089a11ca61bc49f186d30ce25184a118654d760a7935c81e703cc2364ac795920c1c56354bba92a0c1c47354b993be0c144cc526b89ce49aaa5bc0f3025550aea1594b9296e2d42a5cc4a3094233b2a5bc49d168552d63998735194d52ce2718ca2a83b1cd4a0e544d96120c1c5905343a89a4d0aa58c211040a082c5644b939726138c65254af963e07fc5c654ad844e0a6aa55c65126d952a604a809303f5013602680bea94f16cc1415441a3665102a52c4b52531528e24e8b32a9430e641c9846ca93f008c095549d83da0cfaa4dc4a31919526627784d4a09f413c98b544f89c6064484352ff89de4c3a913c4e7289e4bfa06ac01b01aa489a43bc2a910ed525e24e8b04a92b23bc186898ca547089c11282292545524e0918182a92312d48875471863651c2a47c20f0a3142a685492fc82930bec17c81490489195e32b8beea91b193c3595277824649da839c1eb20e5522e1d38476a91316a42ea5487844a08a417c5485a63e1afc44086e0a90715e42ce5481a612063c93f547f8a6a14ec2f74439896210e2a3ec399072a252c6ae893ca8f7)) (q (ReplayFast.packedGroup 6 0xd542ea5643872e0e6494984d503da1c6c836564189c6289ab1fc9ed09c627a2b1ec39707324d32b1dc5dd24613e767ce8ee105163cfab1cd63909ca139c50f56399256138449356379246139c50256358286124ab19c4b32c6319b4a3c498d872a0e64330865f131a35744e3562f824e11d2b15d625139d58a61ca8399245f050c25a8492a18326f44ed88b72c5e278cb159629116e58bc4f189db137a032414e8393072a274c10790c1139e4c1c2709633107a45cc3b59280a183083c2ee8393072e4304b12891b2562139c051922f1ec543061cc83972426267c35f820f0e561774285838909be13dc28b8f6322e6246c41b88390b7e163c95894cd263e21b48608603222158beb1789db116e26f41c983952c6258a44e9963307d61634ae5917309be52844e156338976270ab18c9db137a17740649630ac5f276c45b89bd0bba0324038962f13c658c64e9820f0e6e03743b5876d107a2194ab791850bfa126c26f85951386277ca50c647294156861cb83990d925682b17c07113b626f4b15d62b13a558b64cf86bd2426273ab15c0c9041e03743b5883d230a439c92184df139e589448d5629916e01ec477562784ce587ab12c19f2525588e2ee89e4ac430844969561fa60a4874928561d81922792b0dd5b5117d586608083150e664c42b0ac4a3093e5854505866d13f1585e1ca8399026604d4b0856158936127ca3c89f8ac27473445f5611931e35744fc560f817a251ab06c32324d151b6109946ca2df050c25b916eac1713ec23a56098ac657eab03c64d0d69581630e844a863f0c7c8aa5603840a58062719156a21f12c488751f389ce08148f9528b89de4a2a2d5c5a90b561c9aaffc4a302660c3496855fd8ba217342a252cb86364b2c10b8711218957ee88b85450b5e41b2a89c66f26193de639684e7209d3db638f87130d6d1916a898f791eda15247b546398c7219142a255f9822a0612aebc7412bad5056a0a8ae88227084c0898184a4e70e8401e9272abef13ec23b44958cda1252afac5af2be9110e2ab916a828f0e541df8147092a110c2a254bda97a11da58cc04101c605649d94a47948e2c62aface110502026c1595165a0a21fe48b25179808245e2965c217259557ce0a1866d096e1252931c19124c5516e10284e30a2d0a5e2d7829726dd2176107945a8bef21742fb55f1828215a2a2cd177021510b633c9458872301641c887470e8a10b499855c7ab8e4592af7c2472bdb419c034906caaab19bcaaa51d9a3b20362af5c18f036d498e10284e321ea498c266533b85164d523a7c03d0aa61d3c847423b8f6e087c30480e3108a1d1411d8e3ea4ab143c92a52ff886e4bfa30fc61f058d074e30380e52675037e9a18b5681b303640e980deaacf1cc43eb87d910ea2184ab38690abd30dbc0998792abcf079c0fa8182abcb032498e51b1819246c49bc55e38ce60b0417f52bda3be063c95e4a479672291c1aa8ae306ae2b3459b921506b22cf2af0c25104aa1a42aefd559231157761f38f4ea36746cc8c255db8622460aa1cc31928713e0e125824d1d593a7674e8f82abb3192435a55d7864219bc35b55d58e6e1d84ab755d38e6e493cab75229840248a2a79d4f31ab957462ca8260a083154c2a6855720813dee2a68f7aa8530c44a1455cf96ae0c3c65655cd8a6614ac2ce55cb8a6e14bc2ce55c98a7214c42ce55c7a1124142ae2d29b283e50e2ae1c66f05f55706104820d1495569e32495a6ab7f08c47c155bd844202243a2405f843e017a1fcc3f927251b9639686e4ab77191c98a55b98c0e10ca784c04300823c22adbc4e7040a4a5aadad56f217253a2ad9c1e32189209e3368490902b209c40a464b8c9618ec2a253bf85b64efa8e7c205239d56c616887f8834713d494341a183460682ad7c1432b5b084c0c155ab85b64f22a60d4c10ff148d6370923527114e3e9c7868c8343068401655a98652061aad3c73d2b4b0ca4359549987fa5262ad1d25d0701484e0d29212ab4313d426a527f84ce49fa365c6cb0d9a1512acfc017005204aaa4fc013293d000e2858507000556762d585ad09a92d2e01e8b4b2b21566e40e886aab33142c28385051985563eac9958f09d1565e28585090a0a32fa001c7f10e8e1ff43f083f700060e8aac8c50b0a0e5642acac459226913a628385050dba13a2ac9c50b0a0e168c1fa53538a1614249a9559181160fdaac7c7ed105d531e1c983a9298d56363a39330832701641dc408f8f52023c13981930e89562e2d183faab1312dc9195265a8864994246558789ce47327dbc2211f6d56161bb866f0e4d41168228248ab0719d424b52a186764a82995c559265549fe0c7927f24751876310861d0e4d560633887270c42126230bc57f048d185630b86150e4d55fe10080ab036d4a0e1009282a35f12f49864e1781a246ba70ace171c2a07eaabec5e70462224aabdc7db107e523aabcc66b0cd215128dec30f237946363a08327231955de2ee85faa61708349855575841a032439c85dd235955ce32f84a10d2155c6106807b26174c2c06e51bd80f64b448de9182a88b04d42509444aadb1664ab6556f8e6e523aab6c59b0d8955ae39e86fcaad31cc4a47883b107a21d4430868b2acf1c1c2fe55658626460aa9fc23105d548ce336849699a333442c2d53f04b2094c797419b8b0a) (ReplayFast.packedGroup 6 0x283a174c203032206d2139c6bd0e5e1b82124c08b0516169c139402b9e120ba41678fcd1e120ba40e48611049200ac29e8537024614bc2a088f51dea0b3c1c98fc10aae3cf43038633226221a40028e1e9deb128c509424985d23c240e4802b0936137c09182d5059e0404b18824912622374251892a8493126cb188395073235747df80210a6e52541bd834106b21e341248ef50d0e3d741258f929deb242451e89b103fe5202308c2cf05aa40441ca8f3d08f63d64806901500861a1c308402b893600ac00c8395073204ac49182cf128e27e480888bf1dea11ec7ad8f711ded3bd67ac8f711de940461c983950732404c23d9010928f0e541cc963485d33c2424d9149128e0ba416e528da5764c22174c49b05d2497e7fa88f285d30c041ca8399064a0ca418d847f1416263c39a866106fe1f5c3e082e9251a04b424989f8928f126c8a48ff511e6251c164854100560e5c1cc925f058e484c1a5850084db02ac136525f89be126c0a08185042e22fc50291cd08fd251e26f836306b20d941a6894708fe248c4d2818f117e2814055925e9feb58545024f0985b63c227b9c159226d3dc605593549e130b5c16883931f823cf47848f1701ca3dc47aa93c30add3dc62ad913702b23efa79ec3991f85276e79e8f4a902354247a544338866274c144852f0a7a20442ea89da9e7b3e9c1458ee893b7274c20b92dc90231be4219480d83e21c9a219c9cf13a60a24013853d072e0e644ed8f711ee63dd40758613098a10cc408880d0f7a1ff415d9351065e0a1479e49db9ff2276c1cc8ff51ab3010c2ad8d589ed30e4c020803f1ed135666ac93eaa67f3d2c1258f88a55b270c7a5825907ce3fea837d06f0c65496e33782f8a1c31e344b8508180724cfa7f7d3cd0739278e091847293bf58fcab749db872e3fba21ac5090a0e10d24e9c9cf26aa3d2a4e7c3931fc1271eac687e093870e4c1ca83eb1d623d2c1c98fe1006e008429b8257049a3f5c7c489c322123f124e1c3991fea184c1c98fe10a6e572c861867b22623ffa4dec2571e95267e2ee89f2931b42941d149698e321c3c35949618e7a536a4a0c91f248e27da3b0c7372ade17743b0491b898a4d4245bc99b1aba2872243c0a3090b16eca94447f93a611fc4f184872c7a273c24280a30f1a276c4b488b7018e083c9c280db09c61d9c48d90d1017a43ec4a0826712c112164e98487090925861a9899e890b22dc107878d12d2276c2ef847f13c60e4c1cc955f0b7648c424d8485138611b432389de890f11fc4f184fb138511fe24389d308fe246c26f84e12c55121e4e1847f123613f424385bb13a61cb43c689692abe028c45b80c711df083c9568516890f276c4e988ef09be121a477c9d308fe246cb1289cf09c2121e3c689690bbe258445b447f93a6121c23f89df0e5226343c6896906e20e5c1cc8505040a139c2428515106e20fc425931f2c59121e3c6963912d1121624e84a3138e58a4477447fa9b21e344b4837113a61414396820509ce270c92d89c721c2273c0c886bd090e11fc4de85e7109611f424290810999121e0c8925b138e0814282878d12d20dc428a944f106e20942668487108e58e62ef89daa9b31e344b480c7116d43864e1925b138e274c273872d0f1a25a41b88393072e0e6490984ef133e4a4c0c781e103d626f4068864f264e11b4477849b21c146b6b1c9641126543061039260a0771cc4487c0c90bba16548d6478da1820d643c648e186ae24523c6d0c111c21e3481d84df29b2247c499892f0bba591c1aa890eac8f4e04432883f230a24aaa6cc35721813bbe178824692c3083c7b148e1a1821e34a6c835511c1255e282850b13d9251638f82ae91c340ec777896109be1504297853d0a6e253c4a280c904020e4c1ca9243107a1dac06e807b11c2255c8b98595250212fc4af522d826a127c9164eefa07602ac0d48027003202fc10084df0a5e14f42ea96471dde170c4fb80c901b61dac41e91851469591e05589f114764ac451554d986b243029f0c395073204cc09a899325833574509503b9196234c1ab88a1040a137c39b8517107221b41aa88a527c222bc1cc83972426231c960903aa7c31cdc26f8e632077236c27d88be9cc7170c98b478d8f1a398cb2688be9cc7572c46b88d30b2a235c45f88d30e6222ec2ee850b07260e541cc88cb2c9211b4a6c862900e2398c4618d5d2c5222ac07d889c9cc70e5c1cc849d0cbe40ec73193e12c8e231ab24c4bb095a2274461820b062a20a23c6d0c106ae1e32b22d64514621cdc51b56458e621ccc515563fa0b24c1292dc4af2c61268e1c98399024e11ba3c6d0c1004e0064b2280a3017e0d0cb2489a324b61e341ae8a0ca4b74304b228027003202fc4d196490402028c92d964f2c7e0324b2880db0ed620f4b2986552c83590451a565387260e64236849b2ade0d7451a56519456138c511564fa18259140518027003202fcb2489a324b659341ae95cb147628f42ca9000ac9b12e4b21c3930732193c236525b86861e36b1c878c93470a4cb21478d84021e34af589ad2562268a3c6c2010f1a1e243b588392486496c4f65649ac925912b25c9151aba2492b24c0a3123e24bc2ee8393072a24ac39b93050ed61db441e88652ade17f424d858d0b2a0fac49892d52265591e35d84d4ac8b0d64aaf852f0a7a)))) (q (q (q (ReplayFast.packedGroup 6 0x21e4a07883b10ea25044cc487992da28f4399890b041618a4015852f004e14f4499887909be117c28a89d310760a2443a899906261e3414185d512f921e6399820b0a0a00ac1ca839912ea1e344c48371134e21e44cc830d1336357450e8135281e20dc4fb944f018e236a4fbc371144e4a4c0c689e991b6031c3ab49a7907e503a4ccc73300560e541cc899892eb1ccc105802b072a0e64189897513331a3c5178661116d25d643d87dd070125b6314802b0e5a25b44cc89750f1a269c4f488dd13e20c4c3478879107e530a4f4c02b072e0e64a2584e709960c4c35d86bd09aa23e24d3c397073224c427384cb0d761af426a8a2492eb25b44cc862900560e5c1cc89e909aa46b44d3847f2962457c41c884310da1f744ba888d04e60c4c47c49a78c52269a4f4c6290d7627a494991ad099527c61ca83990cbe1984b2549e98d761c643968505072a0e640c681eb093227a427388dd1262244c492891f04160dc409a865f13c527a635d86290995278e2f39394934f0e5c1cc84cb0d761afc35e84d5133f0d044d449998c5200ac26f914309be11fc27784cb068203424bec02b1022274a4b6c62909fa58944b684e1144a23e4a0488f292db1cb4015896d0a2a083c105889c92db58943968839108621b43ee896d041623cca2f897584e628924b6d62511f21af43704941862623ce1ab847e90cf00ac22f846b08660b4479344cb805656dc94b820b11b900ae1c98399093600ac26589471282219c479494180560e641c9849b0996251c47e8ff510cf11b416d846e8997126c265886713c6250450248678996219c015849b07260e644a7494192da132c015849b07260e6424e8941129e282a4a0c9410996126c4ba89e3124525d64ba802b07320e4c24d899908da18a42378101133e138c0c890ef0f1220e44be820521ea28ea4cfc4e3040a1cb4a31499992ea138c4be8205141a1cb4504961328b622fc3c6923f12e125f64b684cb0056126c1ca839912fa0ca44b083590cde11fc4c78303203a11ec80d497d8056126ca50497592ea132c015849b07260e5c1cc846d13fa1354194896892eb132c015849b13c627f494981e103d64efa4b6c4cb0056126c1c9839913f2253e091846e9283132c1b2894100562814b1289fd141a138435e8a09129e467c45f494f87260e5c2dd85c32c1e1072433c9f910ce28124a5c5dd2a492506015849b07260e6408f846e8997132c509802b0936252cb218f92899700ac24d84cb129e590c4a0494f8056126c26585410a5e14f429b88f50946590c50d494b91fa12845184941893a127c484402b882e00aa497c1eb030923ceb0a88f290cf127450544cb9f2627e2174c3e70d690a1e9d5839e81a31afc35e89a880570ba4143802b09360e4c1ca83eb00e2232c4f680d1146a13ec50240d181a2132c49584fd1409132e064820109961e348ed92468997080439580c9117614242a0852f0a7a14dc4be928501ba253c3b3876b10061f6490b9247090211fc98f8343135907261b583710f1a25f2015c0d100560ad426f849b07260e541f580710392083c8c2883d10861dac3ee80dd0192031cb0e896d09f613f44a0878c85d30344284802b056a28ac24e849f141228dc48284fb09fa13bc8b08a3b125e288c4cb819106de04ec102924311a627c48d28836850f1634174894b10ce1f7414387392aba232a143c2e90996105423f85410a5e009c29e8537050e253c1418edc850f009c29e829b06860a1a4a5c8bb11ce11fc2fe872b06b228d2473c7390bf9132e17480d111961e3439c836b13da22ec2c6850909360e5c1cc820d274e03242fe957506020f9c432885b02b6201c47e937923da442c240848320d21d5c35d84cb09ba287a45dc5dd13d90ba62c680d100560ad426f81c922e60ba448f84fd13c90ba626f93b105d2279427789e885d3177c26f849b2c4613ec4fb896d1e121e320e4c49f093a142444e88d7117e458427d84fd09de22ac46d88a1118e0dbc33386bd11761cdc2ee894a81a3126c0e49631128e034417488e711ba13f447948e789463fd427e892a85d328c44848ef7126103461ca849b28f20e5c1cc849303d61c6426e88e706de196c4a396311dea0ba4b2280d11462289451e8a37133e141435e894b9eb6212a068c1ff06de128c1868a1f13da28ac51a85070322177435e9413108e03443e9899912f90ba647e890911f223c44ab890b0e661af4a2d890525b620da0e4c9f909be126c2a0852f0a7a14dc27d8a1d05d2286c3948a13094623d44a58925039213cc8a48a0f0c521af41ab847f04220c4491a494b89de284c26f8f5c85d3284c24d84df0a8214bc29e83930a6e0e644a5847f0c9e3dc423989250202048c17488f50f121f54821494b89f6287426f85410a5e14f429b92d511ea082c1bd878d12ea0e4c1cc8341231a193c1aa89a7124a11cc4a5810124fd3ee627e84fb12653e4e502849f11e53dc6093864f2291278e1c983990c9e278a7aeca0f0e660e4c1cc89e3143a1af431486e1110e3d6e41f945a9eb31e344ba4f3d8322580a784c73b040a06448ab8517020220e48a4886d0c5209ca780c75725113bd627d8ef49def13f4b0a4999a7121e32473c49b072a0e644a396311aba239c4cc84a313253bd624d894724bd18467b28fb905163c02174c3970732456c17489a72426) (ReplayFast.packedGroup 6 0x1afc1b6802b0bce212c41f851514091266ad0849889ff07240688395073214f224cc0d1141203444fe80d1140a591424c84fe8a7b197c330961089ff034445f44998d86141c1b681c901a200acab7883709fe197c24c44ff805655bc41b8507039203441ca839913f235744c786610933588c42343938cc64cc20e4ca0b01a3072451881c907261e344c288d7005603444af868f146d0346068839306ba11fa1c9c1c913e6072446b80c914620dac1bd81c9109224240688879144a00ac1ca83990e764934a4a8d5d09fe286c8c88930839300ac3ba81c90726126425d89c3118601c4107885d107a210c3b587dd01ba576c0638f588a5f202c99643938a5e034425684fb073203441c994ea8a5f07243ba80d10a8214bc29e853711ea285c1058733281e20f43b5886107260e5c27d88c313ce032406d93ef2aed219e2a6917b0ae246520e4c77501a2284c24c88fd072a0e646ae8993061a04cc43c8a1f0056232c10381c90efa058c03884ad1385072646581390a0e07243ab88a1032e0d4c4d647758eea212625d80d107260e6427d894e8eeb0344433877511fa00ac43c88f911ba204c41c8789040a138c0c8865507260e6444e8849112e06ca424c5410a5e14f41c98537072e028c05588df09f62122409c73311ed1dd643380d110f200ac1c98399026a19543ba892703fe204c3be883710fa11d4080893290fb21e401584df209a287a409c0d110f2219c3ba892710264bf443c8a1f0da600ac18a873303fe04d498891531052040cadc854b101621a4a80477581a204d44338509005621f444d8775114a0c4c0b188a10ef922961ac847e914324ac0e488cb032204e43ab489b90fa01ec46548978202582a43ec86701a2082c39981350a12225c080940f10fa0644b0048978caa0e4c1cc960a90fb20dc450887d112e1d5c064891e912f065c1a6891690fb0dac1b8878d122521e6278963c90cf034427fc4ff07260e6432a962e9093174c20e477583fe081c45046e59f3e3d041468fdc8d1f083cae9465d938e4fa2265cf9f1e820a2c7714433841e4662137c72d2af65572068c26f01a21264091802b004e0e4c00c8399086628f450e87330cbe12ec4e9846f08e60a2426f862911b6083c28a883b1f7221d40d480ab13321a2c05f8bf688670344091814f00560e4c1cc8433097611bc23988671ed2042c3bb87e7073e273a219c26f01a2048c25d84e7040a00ac013853d07260e5c1cc89d308e60a2431492970dca1af42dd897d050a0a0c909878d144a0c44a25426f81a2048c1c9839904de132c239802b0866274c144892b004e006446580bf01560b4477c44cb8976034224cc4b1128d09be06884fd0976268a068c0d104de24ac27e80d104de24ac0938a2b117628d45188729039223f401583930732268cb128475095a287c3148a1307e61af432f884910ea250434743f38a12141c507426f81a228d406888fd1462232c09c826f117628aa1c4c313286d09be39481ff27c207241ca8397073209bc50f84ef252613540c681eb0e321aec24c917d142509be39481ff27c207241ca83990a0e1af40c881df2826212c4c9865f258104e606489ec81a304e445b83f310f219743ba878d08fe00ac273872d040a145441b87c7035214141c4887d113625e41b88897020a0d0406889a9261248ec0c784cb0c1209bc0978757018e231a44cd2e52bfe0954a1e48978056139c39682050a2a20e43c49159133d21f601584e70e5a081428a88390f120e4c1cc84ef08ea4a4c080818d03691dd601584e70e5a081428a88390f120e4c1cb839928960c4c512921309de26c4aa984748cbb00ac273872d040a145442187dd0cba491c23f465d832200ac273872d040a145441c878906f61e341a083550eea55fc32e4775914a139c396802b040a145441c886d0d7a1b8c0c89227106e1f1c147923b115d197601582050a2a210c282893b06e2031c84395e9026a51f209cc02b116e0fcc273872d040a145441c878910f2242432e88f90272227232ec393072e0e6490984ef11d211d42f0c18f020206d209cc02b09ce1cb4102851510721e2441b88250d7a064443e957f099a178405480a529da225c01584e70e5a081428a883910da06a41c480e5021a132c37190d70ee21dd431585a3101621143a288510862197409c83b524ca42722f0c02b0e5a4b9a1f9c87907260e641f9897511b90fce43c839307320fcc4ba893087e70fcc3c0883b281d0fce45b887907260e541cc88e11aba0c544ba83f2832b06548d343f384161cb4015838907260e6444c89f1124a04d49688161020200cc23a84df0a2a20ec41b881710ea200ca2292fd12da1a3c348857100b20394316908d0ee21d1c40588450e8a2134adc83f3019a178421348e192160c3447094949217082c396802b07260e644c4847509be145441d8875121657fc27e8914931300ac080812702c204cc48a490b8e5a00ac3e08989121650f24c4c393073224544bac12709fa11d24b6c60b0c561a3a485c25525c922de4b68fb9072e0e6445b8191031e289c90989b4916f00ac485820b147a1ccc4b684df0a2a210c3ee8837121622dc51e820b0a0a25d44c495650f1925d61b889e892db242c45b8a3d041621e401583930732586423a4933862a058245bc395073204d409988b690f318a44b6890b147a)) (q (ReplayFast.packedGroup 6 0x19fe1148227067e22b41b58737256a1f6c3e987d9100e218421385fd07da19fca3488c48d8720c41ce467f8b1a14143618847117a196c33f95bb11a90b8e35f821106de14140c7924309ce20dc44a87c70eae0b8c198488d8baa3b72444c73b06d6460c44a924d0fb6137c24d88070852109c1d883ed092e136c50a8a210cce04ec7224887845208941139319055a1c6ca4e89ae91032744476849f138921f6064930a90930cacae447cf89ce499a3c6c2111ec51df6500892109c627ea3bac209061e0082386c3110b2a008218fc20d129506de1879570834b0c7c48881a5126e06dc4b3897f114e25ac05595e4863f0d9418f896e8dbf0474a36431f930e0c7c4bb813912ca1afc0db81a50f1a13dc0cf89670e5e1dd47d687d510da1f5c40b877d126e479409388e3074e1c3431486df12fd1c3623b8475095a12e4215897325fa260a18fc987063e261c0db89670eea069449b870d246d1e4627e812729151e360d28937036e259c48889870e5e0da409c89770322139413688a68eff089c76e477d834a005c01280bf06ca06dc4b388a70146261c397955d0fb61db44bd930512d51dd60db877512cd0c7e270897a85f316eca5641a586c6261c1b0891105f206dc4b38203111a1f740d242f985f206dc4b38229044a0c0416e877d11c60c4c182831f13051df6091896e834b06944bd42f985f20d844884775841a229a18fd25b12c50be61b189870c5206dc4b3831f12ee0be4139431f836e259c4bf8363130e18a439c813912ca1afc3be86e105f322243ee924684e7139413941b7863e238c17c896302661dfc1a08965044a0c240db878d06b246344c3891110921e443e78f9902021df43ba48498efe3d943c8c64f12dd1e3619381b7836e0b5c3c641b7863e238c1ac8357130e06dc48842f9863208a411282f905ee1c44ad9431f845208943c8831f12c51b7e39585c30dbd1e4696a835513060c944bf87310efe0d044b28359130e1afc49b85c30dbe22043e385310a7e17541ab8fdd06822594112891126120b847c7478d844a5724668415d840e01ec0ae477f8efe0d5c488477f8efe0d644c3477f868225943bf879111c607fc424810106aa24dc3be91590f1e221c3c6897e90f302ac03d8e7c909318a419387cf84520b723c8d2d50efd1e363958e628f07048c16e477f8c5208a44b781b711c6048c19282dc836f06dc3bec4e712f51c362e1897e836f07fc4c18729068225941148225062a0d5449b81b70e1a258c216831912e60b7409a94c88e1b0d044b289830e5207fc1aa8937036e1c343c141b78d7e063c3be877f0f8e1e24436923b036e0a3c3714783abfe25ea3bac1ff23824562386c07b114d069610284e71086490209cc1a50271198e2ca8576816b1ccc05a462d8afe44a2003c609000e18ca2c5c0190972191c38c956d262915de10885418bba008229ec4af246514de2ad854d1e9d11fe38f87130d5d0fce335858a86ff1cbc9cf837e80bf15dc02f41c9840a080c1008a94827308a411386cf067d03460aa81591d6100ae82d837c80431ce49d240198a6e00ac09c847f042200844e980d10972006209cc37b005600844e980d1097212fc5239617117e01ec09c40218392034425c88bf0392034425c83f30f1a008401585370d1e25c229bc1c901a212e450243f38392034425f83f30a8223f21f9c0d1039212e41048a050033008400c802b2c350726068802b138600647eb8329226504e601080190056081c0b187830f021dac41d80dd288604e2010c8d30042072429b824707e644cc06884bf07ce00aca9843f38c5a034401589c3097e0fcc29e8019142e28ac4828667027646f4968878d0efa26043df953e8c5b07244cb453d81a200ac03889c3097e14f22a0c0190056493229ec90500f6234a0e4c0d1063a072227fc07b09fd126614992a0839328ac0e48499120a082400c802b0e76234ca4790b907010726068847f0e821e348b195b3039113fe7528ebc893303441918019005612fc7eb4019803200ac06884bf2559006600c802b11fa2274482956f041e1cdc41e886111e2009c2ee927c87e758cc06843998e7a537200cc01906aa0c3c23f40278192317200cc14f060203440138019061e0c24899878d08fe458c3a090c503c608540e480bf1156245449e92b3072f3e0c74e43959056487444941c98cde0bf2068c1c9072e0e540688353134907261cb95a107320724068802b13fa248c4098a0487330e5c0e480d110861f741cc8a05068e576c23f4399872a03444d2439781a227940688a05005607245068399072e0e544d2921313fa13841f985070e5220dc35e84ff0932211c2ee8a0889330dac1b890e087e71ccc2884395872a14f40688922872b034450283f32c4a12640e480d1005627f42708395131e150447943f389be072424c87290d7e0db4068802b09ee0e5427f8a05131e14141f94541860e2ae21f9c9e50c5a1f6c42585e712e215043c643958392126439486bf06da03440158395073235741f984ff140a279431687db1096179c4b895db0f1918b641f8510893312640688a0c8a830c1c8c1453d81a2126450681a901a258dc068853d040a281229ec95701a2279427f81c90e5214f44b8878d0a8217740688a088a831ca435f818f06da1c34a4287910fba1f3c31681b722b250dc84093088a7b) (ReplayFast.packedGroup 6 0x219483b49338a8a060a21ec55d0ba9045e21e811708dd24c696f8a109257166c2cc84d0924f1cdc8f0492581564c6a491c1990399248616982fa923f0c6c9344919886e4a942789072922b245498649178322469ca1a9436922b56ec32390e511e64db2489c20f23352446000800b02191e5e9b583ba83a31cd43cb83070cc20742487c4b12195160622c9120833715fc112855f0d3a41ec30a85b509a1044e2c0819a80330064089490b803257ea484c0192c1118e600c8638920f0064afe490580324a52325c0190c951b2e00c86ca834300640d048fd8032558a0ccc019033123e600c956c91ef0064abc48f58032533a479c019277923c600c927891db006497648e780324b0a470c0192169223e00c911690e3006488248678032422a3fac019215d1ee600c888e8d8b0064874462180321b120a2c0190289151600c90548a4f006482b402d803200b2268c0190a890f4e31084d1089909a6134822519a20f4c16a88e087a7089466882d51e2109a647682252a06007c114821b044e1fd4a9883d307be149c1188f2f1f1a3e047bf8f911f0e3e14304838d26aa09a44334527844a1fd4a98950307be23b411488710a4e3d3c79f8f530f723d0a438c229044a3e347c08f911f0a1ee69fc914d22f5149e47388ed044a1fd4a98950307be43e41e9801f0452086c11a824f1f9240247f58fe50c124fe41c693550f7209a429347f591da0894a81801f045223c41188871007e093c4798fc920124fe42ac87bb0fea1fa485683a31fd60f247f2487184523d3c79f88711ea523ce01f824f1f924024304909f27f21564250906e91e3007c1148225044e3cbc7c68f811efe3e4401f860901c64d2c34188dd10d2099c9ff48ed844a23a616b8cd091cf089411388e39f56093c7bf48e19e0e093c79048df807e2376304932a91b70d5445947b18f6242fa25bc66d22de12dc16d86b291af12bc35948d58b2a559a469c32d1122132a238c4b908e120360f7880c9137081444d48cb8e5e5572331c3110cc5231e2ef88e6918700f41cf48bf842256d245dc73b298522de9cb8d7e915f1b24a3448ab8ab63dea454c2112b81229e10694e8914b1cecaa54499812e1262069c019053a007c069405b8a0e016a450c36f28252276102915691371cb4935412f844604ba44bc301143122261bd8ac6910f07fc87847978e6a51ca3bfc3971e5e3d041288e8e8ec30c04114822506120c544c5925b13b917de33694f6890f4ad486982a48657177c39b925921f50be60cf84f323c90b8e39582e2834b08a411281a485c717dc94f41a58642496a00fc01f034a2744012801705f20b8c44442f9803e089c0d289d10a6214fc171894d1dba0d642ea42e3803e06941aa89d0834b069400f89eb044e0b8c98c88c90bae28a410695e5090e5492171c01f13d62534464820d14521774af29525004f028c17c401f85c61dfc00f80270b1a538417188b313721d844eb4027844a540c171877f003e089403883e51e62493445989b9041e009c39b89d6803f007c11280170f2e020c1f283e706563cc47b047978f2e0f8c7588f4b044a09347c4477f85c60894ae4879707ca54c23bec20f00f6009a35dc0c9036d14e62a182290a6214fc1128539085a0b9418d831d120d0b961148225085a150c298853f0a72455492d890685c7141411282e30efe083c17289b90192275c39b85dd0efa221c3cb8071079e243c87e89dd0ece1dacaaa8849100620f44c589c523da46141b7813b0cce0fb426f8757108e39140c686bb09b6272a443c9d70bba1cdc064820f0a0a08942c695c9079a22348b985fd2aaa028c26f885b13160dbc42489c5027627043ab818d035a479448c4849828656223cbc2252a051df62ee87370192126c00f8017010623b486087670eda27044018865074e4de45a785fc85cb1df43bf820f0a0a0d540d289ef01924c64443871f254626541ab836d12a608a40128225002e02fc49680ab031e1e5c76d82e51dc11df60d2877f041e126c014801f044a089c00b8737112e212405184170832104c20488a1114a226c98c82ad0e3e175c38d80c103da036c26d876b0eda20f443291850bfa1df42c6950301060f3c0bb92990c31212644b877f0e6e0694107884906ba229444e4849912e1dfc39b81a5041e089411388a1114a0d6ca569319055a16ec20a84070bae1c6c06081ed1ec617ec26d88650eda430406e8ad11092465a452c019034a250c24d85430a6214fc1128539044e0ab40f988a52b920f3419592331291229600f8225002e540c8cb8083121e0cac4ad48a1834a2276112822726320ab438981e52189225e298853f05120d642ea8025044e005c4448edc911b1cdc2ee91ab26091dfe17188b3119e0d5445185310a7e089c44b888d05c622cc1aa88a3112e1dfc39b81a5117217742dd85fb10ca20fc2038355044a0d7c375889f28b62314a059468912f0b8c4598355004a005c444c357017d19fe2c685fc85c71cec10881a5044a089c98c82ad0e3e175c38d80c103da07cc95192b50fb61f643b6886105c60374038867f13de265418188888cff08942fe858d2a050b8e0d293190e3e4a8c1138225055a07b4060871b0bae126c45c88cf115208a4113833f115a084433f88d905c6227c44b889b1146170ca92489b817a52b244bc5bb082a101c96984db1189))) (q (q (ReplayFast.packedGroup 6 0x34ea04cc0990352043c02084451c710266287850d01c203942238e5e80bf23041648099118a0c6c2d38dfb11b2137c0f881e91172073401280b9016e24cc1a588ad03ee233c02f80ff0c5f01fc01645a79172355a04cc8b91aae1c5439086af0cf606a446488d90132369c01f810f0eee1f9c22292f91c71111626f81f103d222e420981cc8133236426f81f103d222e40e681a9119e02640879079008200fc68883e11b1902663bb91070fce21bc1d286330c5e15646bd8da480bf0a24287850d088a111c5a685350a760074123809926de376c6f08dc31b0636ac1c685a70122156401f805e91b3143c28680e1088e371a467c6010c0e18248938e02919339ac6cd8e050ab200fc07186092705231646082c906ae22e40d4850f126239ac6b68d9b1c0a00fc071810f0ee21edc19682df1c7d23060f488b903ee1c542878721030a230245cc7150a1e1c8408081c505aa047416d88b907c6230635989311bd122f6359893091731c54287872105961ac4498912b1a9122b628688ad06c22fb2456c8ad06ca0d845fa48b3893a339a456c4e106c22fba451ce0308f6380244fd37d1bc5213e6cd8e2f1c0a396c6ac8e50905f04d498947b5842254923b7c47726ee11b236bccfb1b051b0630386090d1f38ac9dc8dfe8c9b13ec323914a8b930b5cad844c98cce5152263c5cb0b9e23da262c01300360274041817d2a69121e022926c8907048cad444818c9a18f4268435fa83e4a6a1a9c351165e12745944351893e4f6a195c4fb12610b9e2ab86dd279a43ca172c11d030d09a605592ae84cf1b24a12421b8cda1aca0d6c0bd286504e610780da811f1cdc2fe402789ca245a012c01f119e177c0138025018e04e41a8808e8273083c06387370bbe202440187b50ede216c91e408f919e04e40128267004e083c00f87370a0a177c8e59379035a09a40478f632462131c26482e6811f007c19583ef07e20e3c063821b05ca4614489938522e620dc01880590a9215c441285c92142213c360808f07221332172c4c70992083c00f80c70e6e0b9491f944285cb0ec439b8505003e177c1b88229044a126c49485fd20d2219442d865b09024d6c868812d05ca0a92195c3f1041e031c39b85df21f6587c3d990d1107e1db442d945b01ba4c842fe80310a9241aa134c4c307da009c012820f119e1cdc282801f0a8600a4113868f249e145c26f84c70992131413480a305ce0a442dd828f1e76252422542e789360ec400f85df06e208a411293690bf645fc432865b09024d6c09682e585ce0bfc24b899084d324a444641ad804a233c09c8027035a007c2ef87371259099e00f89f513720d741af83471286247491489a0835b083c00f80c70eda036c0d689f513720d741af8943015624720d6c20f018e1db406d80dd0e6e20fc28b956f0a0a0dc48e593790116099c24181df035a13b441787ed2b164d441954267818e177c133885b21a243ec152935120ca42b2133c5df264217f4ac590652661009609c88d9004a0d6445941a5886e124a012c13911b222e4013801f119e177c93392b5042254943ed87d30fb2201c868886124a6494446383ed0a920d4c44f802509c622b49a882670fda418209cc8cf004e1cdc282801f0bbe0dc40d288b90272499ca7092b50422549427086d709361f6c3e988bd118a211c403865b242e0ec424092cd118104e600f88b30272227c921883d10c241dc46d88a2834b233c0138737003e177c063820f090e23242fd923110ca216c3b690d105ca430413490bd2b92069496a88e485cb007c4dc82e52afa262a464c8c9003e083c480c737247e490a464c5c3003e177c063873711922404496d1e31253163413449018b7a170c107883f0eda201c98380dd01b600c48e5808b20fd232648e89b906b6250a243c01f119e177c01380c706a34ad424387db0fb21db4430882b04aa231a013c01f119e177c46480c706a2009c4e88a332ac24c742dd85c3014652b44a6402786a2009c467801f146624a41ad8345127625321a8c02706a20d7c49443519192233c013801f018e177c11389d11252558498e83670b76028c76e894c8273007c1ad8345127a228a013c8c90272233c1008351004e02ac49b4027804e25321a8c8cf0272009c1a88201003e031c48080db0ece434487d8359127e099c4ce4901815625321a8c01f018e1ce4492894c804f0d544e888cf003e031c2ef9561004e4c7209cc349129a233c09c8025003e031c055931d069a0d044f040258352007c0128227002e23641a88347017e228c4598485241504e609c88cf125a0d24480492d803e233c2ef80c7250a0d244a649018e56007c46288a30d7a13942e191a320ed220632386fc89f31e24abf4353803e0d4c1b384f9115a228c8eb88c485cb0894114842d138a0b94440849d06462772467c8cf128224b4480835713ad240651489ef128e28e4396801f29c24ad4933920f0fb6137c27080a3100e281c5109253033e0fb426b9433086e24024a3c01f06be0d4c1b389d7135e254c95a8267256d250600f88cf018e28a44f789411472251c4eb873b256a499c492920f0fb6137c4a980a3100e174c503925312970fb44a4c3a70839251e00f835d068e254c4d780ab2c4d250695884e70156499c4a9835513ad24f68dc88ac927746e44d54937803e491490f876d1366) (ReplayFast.packedGroup 6 0x1ed40028deb05c20f7c6d38d511b1a1e7416685c59b8e365c1ee81f1226e1dc42a687470b8a37c23dac0051bd6382c16c8e5f1b4e11ec3da452f919e143c2978b4102ae0b5446dc2d71aed14be25183a7000a37ac16a82e107be369c3ce82cd1b2e07c46c2852f0ee10f7e16b8e391aee11cc2ad913727720f7a467c1f703d2524a427cdd105aa233c314844503ee143c0f48183109d23666c28d511b1a055c22148cf888a233c0028deb1c16143c0fb81e9030624c422a88d902ae355a46ccd570886375a467d3b91b992326296859c9183096c6f844458e2a1c8418e84450c5223043578601088e18243038599049a23241648e029193143c28693b9089a54546d644458cf623243518da707b21112464c7150e4237c46cf86ae918319ec38a87210c521abc1ec86292a1a3634222c0350a1e14346fd88c10c12181c22248bd800a37ac38a850f0e421e7422a88bc918b0f8c6f848c19bae44c46fd48a387160e34712484f88a224c2407c005081e37aa3dacd3b0d0309346e440e9874e24c2073cd050c0e00142818b4907ba016488a84310772129c03e868101ce03a4064820f1e0117163da85c48edf292c524849d149d0f766cb847b16910f0e35c8246800b00146f88d8304b22312170c2e1008200dc68542e19ac600cc692400587c600120fcc28d272107c66cb93711aa100161e6800480bf049c93d400583e2017c1d384df0a1e14341ee8005118a23040fb872105f6364412582571b6618b469441f1800a231402f83a709be143c286861901c200740868e251ace203c720410d8a1e0f0a002c8c500be0e9c46084df03ee143c0f487210a1a00149dc82fb0ede061430c801d021a07c46b18dff02b207e417086171b6107c6086850f00be0e9c26f850d0ede186407088c503e2203c6a841f98a1e2c1c0fc94971615203e0ac839f80824eca0f8c10d0a1e017c1d384df0a1a1dbc30c80e103ee2304390800527720bec462855b0496095c7b98d530c5a342a086c50f00be0e9c26f850d0ede186407088c103ee1c8400293b905f623147178d6d00820e7c3f5877b021a07c4316933e8edf00149bb85350e42230438a8b010d661dbc2ce45b78d0e44c2002c8c500be0e9c3b788c109be07dc390850d08da00144078d9b1b7238bc112857f109e16dc26884010c36006c17d82468b6f16dc6e285ad273239a2427c05f09be11b423782d3109d203e02f84df074e11bc23688c103ee1c84490805f09be0e9c237846d118a001440782d30c5a228c6cb8d8d1b0a344470780372781228e45182571a61228e45182571a49228e9c987e11016383c12b8d1c901f017c1d38db71af236c416993931b5a1f844058e0e800b017c1d38005101e1ed4464480f8496366a002c05f09be11b423787470fc2001471793931b3500163a387e10fe6203c16983b1119e228c6ff8e03073a0e7c28f80050861233e3f9880f1c1e23261258d96918b23046e843dda6fa0b4c23643c38afa0f0a0fcc8c100be1c54390948c83e307e40fb81e903e20f723b7c55f00be137c29685610edd230636b805f09be0b5c16a948a917305449a446d787ca0f8c36b8df0915b0e740209102913f0104a2c485380824dfa3dac47b21591dde2d793e2807700ec995471d8ab24f5a350c1190059111e3038609088e365a2e2c3cd1b21169e287850d1c0e4df472e4447a7723612222c89f1b990f7e0718e0880bf0f7c02f920687bb385469981551ad909be188936680bf0f9c1ee822f07be09bc0fb8721088e0bf432482db06b2017c89c88911a410f761f383dd1a260f7c2af844522a10f761ef826f0c92111c1ef855f22a236bc12b8d7880bf0f7c0fc81f70a1e07a40f8913907ba017c4988d6d02aa3852223c2d707bd017e02f93b6888b0f7c324826e87bf1c5438e84df04de0f7c37e426f80be09bc5d343df8b76017c286826f174e0f7c5d08b95174617743da83592a5d0f7e02f85bb0a1a0f7c2718205196a335c2ee95252a5e1cdc286850f19961114432883f0a32127c24e8b3525aa3362222c50d196a177439b85fa87bf017c1378ba70b76337465b85dd06b24824646426f80be14341378b9f174109be28684e709ca33520cbc5dd0e6e472c36385fa827703242ee85c322cd017e02f81f703d20f7c9df83570a1e14340cb813b19aa332c6458b35154e127c137419780be07dc0f483df277e0d5c1b2850f19c2324c66990d529c104ee02f81f703d20f7c9df82d70e420b4417d834b06ae143c28184e1155232346398cb7199a314459b820706d61cbcaae8197019204ec62343df9172017c16b920707bb07dc0f486a122560fa40c040998aae36f202fc8b91aae017c04c8041006600fc1ee84451a490f761ef8d108133026402f84df03e207a445c81cd0352111c2d3841b07be0f746f885c5220e21bc6ca82c9119e313c69c8da48b8b1c5428787210216043c0a788d909820b2435844478e2a143c390850d074a155c3f594590ef6053c087908d0982038446c844705921ac470983e902aa34c22d3c1a90a1e14342d38777021e423407084471c55169e2228d250132017c1ab836509be07c40f488b9039a028c3f98853081210641f183cb1c5238dc6f88e250b46152436e92d7155e324caf285c4888b0f9402f409980be02643bb87e70b4e11141cf8e388b4f01040198e3907be)) (q (ReplayFast.packedGroup 6 0x187e32189088c3b02740f446158d7e56da2e2cf532012096c75c45ab8aba1ee4aab45a7879e0f9424b45738ae6169c0ad81571e15169e74981591d0915ce7878e968adf0324107876b10c24a040474005800a49b2243c005090d066e002819a8227001408944c5800a1312297c0051229143e00285aa8a1b0014b024019800a0062281c0050d2d11a6002861e81ef001407b4467800a560222ac0052951111e002861c888b001430a4421800a411220fc0052a9d0f7e002958482cf00140b343bd800a4f621d9c00511c1018600280608557001415541b9800a06e21c4c00522490d4600290a68657001487242cb800a1b120fdc00520f503b600280ec83e3001439341e9800a07ea0b1d2fb2a0d054610195a322b5043610993c90309039e00282250dce1bbc2e5912509a1016e93883a4800b054407386d707ce37c402d8e5b000a481c0868e6a800b00146f582cb082e3522086c10d0a9a45ec3f587e70ef621640f8405b81ce054436b83e71be2341c0868071000a37ac287850d08561e7470593b91cd635b4702804122f607a430487e10fd61f9ca7a87b70ef62164342805b27f2210407d813303fe33a4854816283e304340208101073600146f5850d08564234a8084731c9507a608680051bd61e749dc8e6b088638120a8c0e707ce00146f5841703d2054423d80051bd607c46ab82cb1c16351a0f8c10d03d2054423d92071be245ec3f3885903e20cac6d3868308a90cae086917b0fd61e948478dfb021a07a48bd87e710b2054423d80051bd64d2c20a85a683e300146f58d470f3a4ee46a7934b1a8107a60f880e7079e37c42b9824f1b2105460f4815107be37820fbc06523e107a624d80050e2a143c3908cbf03d232cc32786b306020c9c44a8c7c83d3143c65f849b000a07dc0f48cc106a21ccc6598a9d0246083c0c28517064a210c63e81538fba576a0a8c0051bd6143c281850d0842107c1d9815112620cac27e8153088a1cb42238389248620dc42187c708ce2d1459f86bd077a07dc287872105f60ad415e93091621119e10281f70a1e140c390850d094633ac0c895e918b60bec15a82bd261231e2223cbab09462b3a222ccf509462d1a1c4c3010a1e140c286872d248620dc42187dd286e0e245a28b3f16361af418c83bd9c422c121c4c2050a1e140c28684a319d6326c0c883192bd2316a0a9c00503ee143c28187210a1a33bc5a08ce919e22ea435e8729032207fc4508c5702a60bec1808319192e0dac1c492350fa619f4423415383fe143c2868ce90322001428182b5057a31dc1b694812612054ca304151829e04341d8849b0736039c1f38df102a215341ce87e10fd61f9c3a3877b103e42b41de84a91b3e36ac4888d2d0d064fdc6bb43b38936111c1d9849b01ce1c542878721088a2ccc666820b08ce143c66680050c52192466993070e5a1af48ce444581ce1c543908444888f126c07387150a1e1c842868ccb088b193c23343b3800a37ac0fb81e90e42143499395a70652140408e818486a3143c2238cbe821b203c08686d71c5d0b8699b93ec821b0b8471c86c101ce0d441d9814f00fe1114712810d1be2152c34186332b3612aa222c3b3029e0d44170849b1c721b0438a872108d212ac411881d0ef621ac31895a5029e111424d800503ee143c0f4850d19de33e4091847b1ac6061418083250216245c654446985c238e4073868307ce37c21d9c35105c2126c71c86c101ce01c438a850f0e420ecc65f8b2b0942331c35986af063a0c9c180858d07aa33143168c811c4a36c439c820907024f743eb87f30f4e216413185590c650ece1a882e1093638e436080e7000a37ac38a87210a1a0f9c1e78df10d5e38942a58683145a0ecc67c83ef080a38a21d9c38d0c6621a4437884510420ecc252435185c2126c07387150e420d44233c3e70d5d0d4607383e706a1111e287835286a30b8471c86c10a1e37c42a586830c6621ac3a588b9088e119c1a88b2e88cf0b8471c8df10d06143c55a80e700e200141ee444785c238e42a5868302a21b04319886f220e21a43a384450936039c0028deb03ee07a4286814f024611cc6b18185085624441808325079e1a3c4518e25080a088c44a8845109a38a41f78ca2888b0b8424d8e390d82039c03880050e2a143c39081f11be21abc2a586830c66337c65d886b0e962a9445c83dd8192244a170c0e707ce481a0f8c3e701cf34641708257000a37ac0738d511c7a039c6a884451a22366c170830103ee07a40c480051bd61c5428787210d66369c49884470d0e11a4a868d8c81cf11146888d9b000a37ac08080e703e21e749dc88d91b4d07c668882e1088a366c0ad80e71b1a00cc0808d9703e203948ba82510ee2147c1ee8e1e81cf344401984451b360b840ad830103ee07a40c480051bd6143c45e8d970ade1dc43b9874710161d6c40e825101ce0f746d384671665115622394f4888b2314688825d05c3360c1708d1907c623021efc005080a37aa170cde91a32374422282e103ee143c0f4893105aa060a170cdd1109e14bc17082d91bf50b8622288cf0a1e0b843408b4485c300146f5845505c20f7c6d38d511b1a1e7416681570b890f7e1ef868182ae236a22ac00508aa37aa297cdd1109e00146f5852f0f6a115622a84671cbe369c23d86808f6b3744427852f0942) (q (ReplayFast.packedGroup 6 0x13ce020867c83f315540fc411789e6045a482d31912091fd601287f493f727ec6e749818e622602366c20521ed1a5e36686968d8305043604761861e1d8219cc2950671289e012802c871308bc1c445258e624bc21c8c52507211e362ee878c944b1cc48db4a23871e3eda08dc2130235107e2d4841e91db521c4764a219f9e4d547a04763943e3d0c77287630459287e9aa885301c63cfa087c8d305da043c0718f9c943b07b40f281cd1361286e16f8369057a4fe47ce4a199e0e3c4c1458ec891c752ec14588e2942f276c4f94a15802644ea507c123139509f6507947104f9284e7a18fe705223b92508cf071e460a447644a0f863623b2506c2dd268e11ca505cf8504963d0a137c26f18920c2c6484a09863647e2503c47308ee13cc2264a05a97a24c246fcfe91f823d0c46f8f1a828f32ac6548729028d280617d94870289051e84b8b1f192e30646548c6d19022e34655865f026a0dc40a349fd86220c3c57d49ab93560c3c18a8ca88b0313742c08714918b318446246398c721aca07cc0f903d127ee6d4824b1afd27e6187830316051b465c8830b16fd051e35f86d0805300a40a343d387a611da4a9c95303e127de1cb8f4092ef545c74748f791ee25dc37381f093eb3c1c1278f10833b067c0ce49f39e964d547f049f189ce303a4f7c30f06062b724f6c203070127a608e95a893c70c3c926480da49a301a368c18f13c507be09a9218833b07bc406819d0da1279e8688e1693cb4eec7d649e1865a4a6c57249cb97e6272c5f749dd8242045401649d79b52275c128824b1a192156a908be106062f3a3dec7bd10a9275e6d48d1f049a361a4e9c9d317c20c3c57549d386220c5456f49d1845e090c1c4cda90711272e24e8bea86bf0d7c21640a183d602840a246958d2a272a4e7c72d2341272e2878480938f08c470b49c586d2256e15e895a867f058c979433786d20cdc19f4445888a1962233c4672b0613424e1cef305163ec24e0cfb31df60a2c7af49b991563fba4dad4bb1d9d062e0c58eae93673b947a1828b1f4125c60e2897093630da419fc2bd067d26be8fa8f2e92e30b3c4b840e9a53603a24d6c5290a6a19624cbc9971ff120b6251882c91070da416486ce81db151401680ed03090176441805c935750fc58f49a99a7a37cc1488d7e934f0dd419a81fb06560b724d2ceff134a0a3c79b49a59da60a3476f49a3a9a23f9a1e9c3d308e5268614492391b824afc69e499f8a9a15247f3499d80823c1a4cdcee105223f2a4ccc5552a31265ea828eb2932b081c52d4993869a4dba4c8c1ff29a9263e1a08e109277245c908492d927624b24c3c0452276261a4c5d071030526261e6929a930f218c2434421879a125a0fac3e3030d079e89f9083084106060f381f503011ee63dc95de8c474f7c0a386228f731ee48c44985877a430a4c1caf7186630f2348c7310d21260639987291a0125fe2ab855b29de3df2210c57f084125f6222844708e51dde2d793f10eee23dc37986b292f70af41b449798e3e1c4c359497791ee1aba4bac4e7298925ce28785d48d9f1b3ca1046d18a1e1b42243c0452126121a29fc5cf0b96245a298c53f0a6217524b8c33f06d125be3a083de8deb0aec12046ed8dda1bd24b6d35703ca51942998420866f1c6419b82fa855f0de4157906d00d2255a4b5c069048d259e14e801f25ee0794156906d0b0617ac240945092cb025c9534963896a56ba43bc741070e0c8443b83de85fb0bf416482fe81ab019406a43998cde0c741cc495f8e7a0f7a4adc31b2421255e1c48246929b25346554953a4aa19d4268494f85b6528a4a6cb25093e32724a3ca471912127c646494394b22a3c554944b155d231662588c51951250620a8476927f2a9c2708aae927b082c52241bf837e3a340ac8ec292773b2c73a81591d0109f613e84d08deb1bd40f8493789f61072496cecb1cf924a60e586a69243084c0e6491d99be339c2738ba4922f19dc33984d08edf4d743b749158d96068426d4911853a007c2f685eb0c9611fa485c41708ed24262e783b291cb57d415748e187ca522a46dc29d003e0de42d782a9076523665428a4d24962aea19cc339013a3842467c6eb0de607c2355c69b0d5607c2462c30d163d23068b4810e917b05ac0ba81e89173025405f48a38b0e3bba1d9c8a30ba906fe0ad81551e5901ae04b806b24f506e61978e1080d7025c0dc81bf00d60eca3e2c2130f89228e47b82ca909f05f40b6845490834ae4262c09b0989208e0cc81e885870dd41618455005920862a29098901f3d4c824900a86770dd41a6833b0e860ef23b1c7630f4513660d084d88f731bac1de47b58d9613523b1c039220e1d8c9fd40dfa686513406f479d9f463fb23cacf4d1f520a348014773a5c23f7204fc2891dba027c88d4771903e12923adc7230e2e1aca393cff90dba3ffa04fd30f013d1c8632682ca8e2b1b2c26d46e38b460e3c2a886072146427236bc1e524351b1608a812101a51b0618d941c8d2f10dca4c468f8aca242a15dc06b00d207a215cc03f27ce1f9c42c87e10f6e038c30486810e3a41d415c405d8aae00f4304838d01c60e94221867d0fc21f9c0ff913103561edc42c93f9057618d409986bf0e521b8c827886d2b7a01743ca46818ab645aa33ec84122024f9a293c4b908ed049629381252791) (ReplayFast.packedGroup 6 0x50ac4d58cd104b20d4c8a78ecf1e863c1c0648159113e06bc48943dd890225e21e9c9ef178a0c2456f438592f60b7213fc8df26aa0e8c7a993651e7d012600280490cf60b5c1ed90f905920b5413f88df26aa3b3c7a88f531e7e4d941d0427fa1f228444078a13074a1f9c42c932913363cfa124c7190e1e1aba0d3d53b1ea103561d3953880b716545f9404987b60f9416b805b068201241aa8a1504fe1c540028edd06324c8c4f983e707921a0c1e9405b865a0ddc02482c9000a03a41f383e507920d7c0d34049942a092418c838506aa0d0406a8083005e01241f383e5000a136c1e482d505920b5c038805b07ba4a841a883d289b74b744f943dd89b61a0c40743d385ae43e430f405b853a3b74441888b00b60ce41e984db09be2fa41ee8c0687934c94a7e424981d20de416a82c905ae0cb416f83cf0b1200bc02490f907ce0f9494d83c9034f0b5416482d7065a0b7c0d390f9000a50ac49882490b2a11dca5e84fb0c3e18043398743007607c4aa68edc8b1303a450a808311fa1c7ca0842e98a6a2322170c43b0f690b064fc8c490612291a02dd4fd00b63b947d0808905c1016e9aa8ecf1ea63cd4783803d00b64d82002c3e500090aaea71894e800b104400282e90c7a009433588730b1200141608f6d05d218f4012866b05122884a7e890707e6453c20a825905a20aaa2c4c00505d218f401282c10cd6241c2c48cd085d3001416082e891a71cf447b42c187ce0b0433546198c0200ea160c41105120b2416a8619058121ce2cc8906807700ec7678f532a463d0a01dd3551dca00ec7f4469f97422e7424f8acc8cd70f9c33546959f1640041278f4c8cd700141f2866b1eda1ad488996070c924fc4aac841519a201948a782452252259c50e906c8cd700141f28411004a1a7c324873d29ee11fc43987230cd61a542d789088d3f0094002831d07ca104433d955922521a542d793f10902151c30f46958cf628a46bf8f430d2a14dc30f46958d3e1a52451c52d0ba921ce18e806511460d4489494f70a52555a30fd531028a0b2430f839d0fce2164439824f1ea64ca479f48739f224d2c7c04145828a3f9230fcf4f1fca4024a878fc88b5340a49aa8f748a73225ca728fdb0d063f7a002c00506aa001429c85a906b2187caac95df07ca10441e78873142e24c42c2929b225116a650a85a88e2b3d4c7d78ef126763fa230fc0050a720d64aac95df19a20f3c20383e5082a0e9c0748025229e01948948245108211bc94d85630c86187c22681ed0e29220e7768f4f2a8a53f2439c4cb1441210620a88e08f7711342364763911e0aca30cc6190c4f3b9401c8f1a8c334d542e442c1a9fa10541604539800a28542d485388b9300f476745a986aa263a29cc00506b200141aa83190b76577caac912908220f3c16b82c905aa28aa26dc595067110b695588f087a70b04a7e42e19dca3c6c7a1803905c10b0615593550a9e3b9478d8fe3035e1d8a155cecf1e0e3d0c7a681af143d05167c2824f1e85043e21684c0800b0f941f38004808f08fc268400588220014087804725b23f5a087ca1511223f3c7a093550512234c66893e51c22453ca174047942a0094002810f008e453c167814505ed043e0028cd101d200940028071021e158c16885c90dee24c43b7942b0c861054203861905561c6433b84db23ee07b430f42ab8e8608bc1bb82fb0a1e4f2426885d5212e08fc14494fd0b2a309406e87670ed643443ec91dd1836385c642410f81d20b7416082f305ea169c502400587ce0012074c015225900160028289065a0b2407485cd0ba2043a0d3d0f907a5043e01289172822020c02489f281d300141a4836305aa0d8416482d7065a14e419685d10b9a245ca08874305120b7c50a8219010603a400a802f021e069ca7c942b140a180487c83c90b2a237c9aa91311ea5069e38d85d10b9a245c17783892a220aac48381a70c4e10ec21f8930821f0cb448b837703e209240a689170b4d0016002832d05be0b5c16482d5021d0f4e7a58fff1f8a3c747f0803f10e5043e7a58fff1f8a3c742ac803f27f21eeca9887e900ca0e8c04180491fc1001619680e905be0b5c16482d521f2043c00289e10cae019ca45808309be00bc19c83c90b2a2f849338c06879340247f28f2110e63f2219cd4151815043e16a82d7065a14e41bb83010b7614fc37d8365119e522c84b85d728463ccca4d400585aa0b5c19680e9142a0ddc3a1810f27e2210495083391c2214b41a58219000a00545028679029a0aaca7c410f85aa0b5c19680e921f20b2450a8a1907a626cc38f85a9291201041d194110a5a1f843f580830f521edc3bd8015021e2812074c3c901d10f4e16a8a1905920b5c19690f913660e7402087e10fd61ea43db877b07a60bc4471896d1ea6182479f43d3943226cc0208743142a0cb41bb941103e2143c0418015021e09261e98930821f0cb4a7c810f03520da44418a1b065e10047a98ff31f5e09247784a318e5e21f2517cf7726aa40aa516c54d145921fe43f905f26a128b672683a2945728a47678d811e8635f479f8f451e0e01747a9488b9e963e9c774888b1ff928a64718fe5049e3e12471c8e326a925b64d988e305ae3d4c72c8f4e80d74d5c035468f804a1a3a073c5cf01cd20be24f882e896f0ca425b4929852624a233ec2a712d9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd941a68359135614c42c2c15d0ae60a44146892d26de3c52298d49f050a1b921b9c027037e13fc1a68359079a14c494d8a0d06e615fc94d84930ad211648a584968a6326ac8b8876e89ff0d642b0915106e726ac4fb41bf804e275c031415d837e4baa013c027067d04aea4f812b003a16141234027804e057459b41b58402292a0aec15d004e2d545a8861f15a61cac52580ab040204ec5954027804e05744eb859b0b3206d4187815b02b20c24298837309fe3a2416987f90b0e318c4848c5e89ff19b44b489790d66217c3a08ca71896170c3fc82cf037d0dce184830f06e606fc16d896912f213fa298d557291207ec27f866d0d661d0464644ff928e1d041ef8c50836b3ed416d81b51f690dce8c985c319c106d60da802702ba0f641b9847919ba19ec67084a50b86207c3f3897a86e719ec8c9821d0b863af48109017059e5434304900e836b166c0ae89d72aae52240fd81b482bb25840ae87190c920dccab584fb166d0dce0ae88fb12c219a42e5892a836b3ed40ae8027036a3372171c41b099506d621e88a30b7616340da866d0d661d0465b8c8d0bba54ca0dac1010b5a16ec89081e9043a06d4963959d24261a7c26f899118e506d610e81e919aa1af40da918d0d3e07fc9748191240906d64a3820906e6177465b415d804e2584337815d061231420aec02712c219b48c987190c9216340ae956b09be0d941a68359212e251c39c94e90fae1e9c0da810102ae4bac13182910d3e52bc63941b58d3e0544639415d92c219a40138fb50b960d94acf892a815b170c75b40278c9e25e44b480ad05c6009c1878309194e25bc62f40278c3e2ebc1d38d010c9e1d6c4bc863102ba1c5c23984ef085633dc0138ca70e821acc4be866d0319057630f8baf03fe193c4bc8969020204a427f84df09de33dc0c881b50f161e243c087d5248e329c3a086b307be19b462c815d157513fe5d784ff081214c227fc9490d4e13fc55d46318c3e2ebc20c853190f22aea056c2e30159147e31b851f0c610b8e4b086690c9a0d6449582250ec227da056c59b0c9e163433d83a70c3e02b423c866d282e1294359881f103a1d043f3886b0a620c3c6558c81171a327c2e185dd09ca0b8a298c3a70a6225ec9f883a70832261e4e0952b0c2125ee75e90212a82405a298c5c30b8218dc1ce9018815b193c4bc8969015a170c298830f0612217e655896f18c514c605685c31f6a187c5d9810119e204d455f807b01560364912815c815b187c327897912d202b4187815b061214c45c6896f170114c618483a70c9e19ec29881bf1d7e3b142ab8007059e3aea298c309061e163421e85f910ca1db48c78a9515061d042c440ad8c3e193c05685311d7a01ec52d4531874e1634451818d02022ea409a85f910be1e040ae8a5a815b0e9c327867b015a3af4810901702ae54347948609059e403a056c3a70b32166c32789690b1a19ec29888a3087a4fc42d6818d020202b467881350bf2217c3c0815d157d0636a5e80f105b902b62c6811903fe17e4432885b0f1e1db43e3918f082a04041d3846d089a1604380818d0362028c05689c10c2244c4304930915151b1eabb86c726f11a8609486a092db13849838913106e075c41291a692cf45444fb48ed91da46224abc9bd1d61253e30d888e9213170c74c48f7857647c2326c5cb0c99161e82885692465124e84490510922124c2c3856891db15fc4fb48e3ab8a0904a0f82430296560a470c5c31fb9237e10885dd296d2376a748381296a33fa451c53b11452326259929a9117127c5ec4883896648ca3dccbd7112a2fba1d9c55d0b320eca26ec5df0bba2dd21b9d193236a251a10ecce121aa334a0f4c7370e5633820e1d031204e3ef410e8f2a837b2c6c24e8b2281f3070c0de81e881d324c44f9408391be09fc9aa899c80cf068426e400587ce0012032c9af1f1d018eae6855d0f721bcc2ea400587ca220c16a8005082e03a41ed806501f20014022808300ce018c91982890e2e27cca7e837323251c5e32784768d5f07040dd81e881d30f94074461f8c9e1e42074c0f919a2019407487230e2e0b5c35740f9800a011489e406587b6019207ac0f501f10dce16b90f90b2a187a032c06506aa01941b980e9930e0012032c005008a020c03282d501d2220e0028045010601960328cd081d3220c14483e5000a01140418067065a4a6c03180652bc603a44f982d71409220e002832d06ee261a439c7230e2e1ada3dac5630a1e1b9c2ea46e9866a3b7233bc73910f90b1616282fe8c4f189c020803d1d9119ce1278f908cd71ba4124464587be255a2ffc8dd1f0103f658b849f18f903c607880fc8b931e040ae458986ee19bc287427fa1f209fa233c5ff08cd011e13d80468b0b19bc47643c9808617221a9c67723ed00161f283db00090126a1495ce800b0f9c0248353000a0f243a095d722260d442c2922287930f2400284da87930d4c002804924460f241aa864519a21a24032914f010600bc33583a30fd61dec12c8ecf1e0e0564766810a86a70f3c1f38049000a191491183c909b60d4c90686b50c7a1624002804924460a241b0912f05a219ac9aa8f0716323cfa335c2591e85162626d83c9244619140748589223e251ca9c8cd104b23d241878a13229e45d47834589a5360b021a9c3cf07ce01c4448929b0ede) (ReplayFast.packedGroup 6 0x36a4a9c81bf038225e451080ef12be1e44142815b055f546c747428b80c60a1e88c877e850b2b9c5768ac509ce0a2a031c3d900c6001c4f940d19fae034478e406387b20a1415780072a721dfc3278979044a275c2cd85990cf6163430f872114420adc1e98385023204a4031803b0c0224ac143894909be0a2c187888b17b9018e03180bf279e47c2157c2850b320f34171877e850b5734003865715ca1dfc0dd857f22a2238c2af83cd253642ec2b4801b092e1c4438c871f055e0a14a1781272536124c21b84008577116420e42b78c9e25e44b48741231a0f7c15b8ac515ce1c8414584e715d90ade1848bcb093e2f22145cae715d22b848b98a40850f14ec20283fd0f7507060df8979044e16bc1d941bb8ac24542003c0070293255c7eb412b89fa049c23b40ef8afe57ba053c47308ee13bc9be40638f22033a005d05107d5001e19f800b014e001c2af91510291001e00381490015009e1858b08800f009c0058007014e018c8a885610a8e5734077837b06820d5c143936f05be268c750888502b6095c3f58f530eb21a1c18b40ef804e002c00380a700c645442b080ef038a072c0c684771dae526a077c00b014e22440248027000e018c8a885612b9257342c689d703760cec09583851d42175c9b6825709be3d4c9d180ee83770b3c02587f9126204640dd871f0e360bec50081eb012e26c420b94aa837715fc43381bb012e35d4955802c837741b406791f082570b7444882f5070a1bb423b940d2935018e8a885610a8e3b744078a1304ca1a1c02982cf0dd228440c68b152316227c0318b56814f001c005802713ae0524112857f014e0b6c168864f0c9212040c684ff1d42459412b82e31ea2464c2e190d5168d029e00580a7029225a44bc812b0e8246341ef8286825725e400580a7029215fc112800713ae04ac16e828b038206ec15d88f7048e4f3c15f80b900590a2e4bc896905160da41c28373285e57b2145c95f05160b02095c969029215fc02581c502560464433828b009601ac8498970851713ecab54287819e185a13ac2870951088659c85c3167906360ad81591d11029e05382270016275c0a4857f031a065e27f8480831b002c0538007004e0f6487c880f0cf6284c1e483a30fce21643198601029215fc2cd805322820b3c20e83cd1422137c17180d124ce06345234149872e25da053c0071db901f60a4906680df3adc74782911cf1018e2e18f7880a7203c50983c92262182479f82571d55001e20c800b004e0f64029800713ae018c0df858d0b76105423b82f280a70f34013800b07b2001c2dd858d05e6002c4eb80630aba0fe40df896912f20f6420a80250766172c29d859f080e0b3c01380070b3219ec2dd8129024e0464236828b014e13c44d988c30fce207c2548479089a130c2c086cf122a07ac0f6836900a6570c037837b00fa0a7483340a79d2a39dc74d94e71d2101f627880310442230c3f087eb0fda1d7403e80a701560fec565819715a9088679c8f671eae0884044838f07f620043d78759001e09d415b831689e33b6476a951d1da10a2e12b84f105163a9c754950f1d4513c673f8e832a1e39ea003c9d700c615741fc815b02b2001c4968e87051615ca003c9d70aba018c0df830902b60fe433d82cf1d5e43e438a80071d550bce5238b3911be2c9a115c5cb09a106fe2af86930d3a19244b9400b867e06fc27889d70b0a002c24c8097067619ec4fb8ead1e323d04a5380330456066c4d382dd1fbe4ccc82581d31faa4d1c4af887705e61abc1c2433bab9a4dbc1a0942f067618462af859c8017002c37243738c8a0dcc30b458580161dca298c92b09ff16cc2da81fa801715744eb806307f206fc27880270016132a1fcc2270eed002e4fb855d13ae018c20d80a30cf615fc7e78ead1e323d0401b868104564e4c7df889f226e45d43f587e705a200340058fd50eba21647ef807d28ee147c958859f0b5a0fe47e942e39192161a0dfc33f037e23b4171804b038a1a9c37242e3837e23b43b941bf8cf60b6c16781bf1f9e3f7c7a0950f1f7d06fe20987730aba19ec16d82cf09fe4fc417181be89ff10641a685990aba25843349053099513c619f84f11f6903d607a82c689e30b6c01383d909460b3c7e78ead1fbe3efc03c940086e71d041c241bf883218444c389c10aae1f9c42c932913863d520aec4fb0caa11da0a8c07b040e40ea013c027067d02b63f386830ee1009e0df8027015a157c8a88e9902a205741b9831519fe170c6814373804e02b42af896682bb2d442e18b5482a3009c056855f0b3a15f42bd82e913ae195449894490d921bc41de40ad837e009c0568b5116a605445aa85c302ba1a1c76282571ef905760df80ad16a205444708b5482a302b459b802702a20d644d54151804e06fc27f80ad02a211e4253881f0fce25eca77839d1f9d05460ae812715a604045a88b530e620d341ac8b1f212e237492e815082bb11cc16e847709e24df20a8cb13031e05440d884df0146269488d8948815b06fc0138373015a508c67085c31fba0c5466f40ad86e606fc013815d062a056c67f80ad1a0505761b983d9037e009cae6815d024e0b3c29887f9282e27dc200c4930c2e116400d80cf080225220aec15d0ae61614146942f1e2914c6a1588e10943340c2508cf086e70dcc01381bf2b9a)) (q (ReplayFast.packedGroup 6 0x540a272d423293613942ee876f964e32dca048cba8a4b31ec647963b1919111e7f18f1f09e63f1a17fc2ff088e070439985190a4a2b54b1d8aca8a4b1ccc18a852514ba1df45cc46f194822b8457486f115cd0bfe5d882ff14bd1d8600283e32a051d761f2872e8eb74d540a34759800a1cbe1f1833e8b3f3c947e680e31e4a214c7f441bf8b3e06fc27384e319f91c865b88be9180e29c460586f1840258ea141c28305f51bb656f924d15cd1b465338be517ae0c7c5f846b39922493466f46af8d0a462a353cecf04b639e20e0c20b03811a76447906c8ccb33fc9268cac8c5f02043174651800a0cfa31bc33f22a21dfa318c20f28d517be2f784908b931ce41c081b70fae07642e445858b5613742c246198c0e18247e145f5878a0f5c94d459f94be2e445da831f17350a9e8318eec80531044014427f854e0902014c02907ce09fa2bec59f11563dbc2a58f6a84ff00a41f282d70afa10641448295059209fa2bec0290ad305dc002450f9fca3c8480484431f9109fe4f986270e2a09fc34194fc89cb508c272949a8a1b3c1c9aa8f1a847b437c7574029883200a202ec98300ba08f457d405d930630cc61b402980ba19ec01486a30b9a009414486191255017616b805c85670acc36291fa80bb00a48c4857d22320a242dd805d031503ce079847689cb22a4799402986aa00a223ac4b907d5111e5698a5b175e05445cb42ff841e2e6cb1d8bb4855b12b493a41bf837e340a11fc8d90a4a08fc1028518847f2a7c2ee85f4847b12742518af480bb0b54164802b26aa3b3c6be8d811e7e3c1c02e8f4483d34d547f241c3806e01047424029852a00a20a3cf431fca096c75740a1920e120430c402b9ea64d547f4402988320b5c1b18361005200ac16a82c909360a24180941b128607a476385bb2a0608bc9b484070e2a09fc2ca8f4f03863c8415c8fc880570b5c11e85cd0ba20d8c01484b909760b54763834905920d84012828904fe00ac1968917080e0282015c301045e12ec84b84ad0972126c2dd841508ea0b14acb842b047e051c31b802b0fae205c97e8ab119da0c7c65f423f85fe493427384e50262327211ec5d106c200a425d836309720b5402882c9093608f4156832c847b014420a840708ea0b141bc85d1212e1d0c01285bb06020cb411f823d120e245422385d70ad22b4426e843f00f6295c3188a5c887f3a247578eab09e63ae2156c945055900a61b0802884fb161421f827d191a044466e44e596622944592831f16b109f6a13827c887f32d45538c8b063e335a13eca472c422cd2014c0290017002ca814029aa06193432885d306020cb4178874309ca17441178da90a1e00942dd823f047a241c1f58bad082a571c21f80290a1a175c13e465185aa0b5c4a0400b863a002a326c31b0b5f002ca81427d858a161413e84dd0b5d1916069906c89cb507c1f542c59e9a400412d8eb2855b1fd415681f3058a034a26ec4e709ca33dc64f8cc3063e2ada17fd24d171e137491840a181420bfa31bcb5516a62bdc5a8872926d2292a318d05b1e6517d654185f51579187654791c3155516be5d18b87041a3cca1dec3bd231116ae5d18b8714b20c7c5ca459f915615642a790308b0b324c6728cbd063e2aba2b4c569195648c46574569a49a15a227fc71109fd16062ca90be8ae7067c26b45699e663402087c10f0659151e546807b162d07462ca81d08a4b165429244ff8e321c7c4a944f1841e48fa239cb871746296433b8b9488b30ca40024401923a324466f8ce30f1a32ea1fdccd3116633821e9cba101562aa21d9c6d106220c0c5c143979536139c52b4269841e09a21b9d2c7278a134219dc5452245026e04d861c862f0054a0343138b4642aa17ac0b9016e15120b5c16b05e7115493d42e398a60c1464842cb861a0c4c62442bf8e5e2792050c1f31d3e028215bc88916fe2b241868b908517298c9268a6c850b1fb448d428383e6028213ec93f155107061078205147d06fe2728cf883771bec8f34197968e2d5424e8b5a831b18fc32884d0831302ec02840d19f6a0634068412185b61ad2036c123030d01ae0a1929b2b06091a029c227032d001e19f8149000e061c0df89d70efe15fcaf88189042601b42cd805300d619bc0dd88cf138901ae2bf822520ce048446d80ee80a706fc00389d70efe15fc03695f100a6061c03581bba2c20b4c4bc406b8cde166c0c482130afe089416589c480a706fc003805307b201aa090c9790c7a223a035c1871442048c5e3830317ad014e3bf9067000e275c2bf806d00d657c433d81890426033c00d81870ee63b7495082a903f60f64029406d800e1dfc2bf95f10312084c03580cf00da006c0c395cd2232048411e929b05063b7450741218efe01ac0dd857f0b3a157c0df8007223257c40c48213019e061c0e08855144101ae003877f0afe57c40c481e5044a061c30b91f100d645842cd8121129e25e2090c66f0afe0894836812104f901ae3bf91f10c2e001c2bf95f1031207940c3806b20da1c7c167921080d71dfc2bf859d0abe06ec00391190c2e57c40c481e5030e01ac0e083cd2536283a0e0c773101e1a1c029c2cf00a506fe19f8007042e062409f90b30c2e1dfa003c007067d018e33286cc800f018c00383d913e5018e145859900c6163400383d9079a1dfc11785ab05c6) (ReplayFast.packedGroup 6 0xe9c00e452f96da16c45b78b7116ce175c48684b914a616245b483a70a5e17b42f589110c9616344bc9417274600742a3452f96de2dc45b384b914a616245b487250e361c7c486947f0b0a461426f852f18061a5c21b85ee8b0b082c2c245b196da2dbc2518a532ade20f45b2876b0b564c122d7c737237e28922c4c49f0b1116ae10780a3019216bc25185ab158916be10785ad21fa03242eb885d106e200c21483b10b5e01ec56245af80e22d9c42e883d10c21ccc25d85d7074e0fac33f8b6e8b571ccc38d87130bae1c7c486849d16d22d9c88794a5087210dc1d88429207e200c601885b074e47542d585b12a7916b606485d70e3e1d9c3b58803107a10a442e940f0762127456294a516d116ae2eb89370b7617ec5b74589841655bc2c2c83d0ed6153e03d90fd16c9151e38d871309be300c4408b668a7f4a3492345378e7a131c2e586388a4b0fb48e5447388e63ad2275cfc91d56139612d8f3e85e33c1c790825b1d11090e178824289bb3b3c73c825b1dd91346208801c88e7055c7904467901a2f82226c6dd2a01111e4e58bd715722fba1a9c13d2bf10bde17b8353242110fe26f87b880af015c848408b8116562a21ed4f30ff1107e4bf90dc881b2fbca708bd687e741041f990310aa240ba1f9c5490a9640ca1bbc4b1028606121bad2992c6a11748a54351a5ea3f7217fc55727990bf638c870f0f690b1e2a7854b0a923df214cc9991ea215247a74287a9662e4213ec5f1287502464548090840f22a413e820715290a0e7f3900b1f9613cc79141b583fe06d213ec8a901222c7a11fc72d0a3108ae5498a9509c22a6a10fc975172507f618f8cba822314dc7a1854f1fc90286aa38f4e8123083c49e401d8142116416a80a1003a1a8c34c86a90122087c0fe802511f21b4c2cc855d0cf616ec1808111083e07c426884190bae180431383650b5600ec30e80ab1dca44c4778421f85aa028400e86a30d5a25020fec327014102462ae867b005210f4451897327e216b42c483751b52374c10f838b1bee34546e08ddd0aae015caa0803701221f843f3874510b2038416393291b9500760508329003904466e98df72316355200ec0a1003a0c7400285ae803b028400e8327000a16ec180849b09721a6c1b29097283622dc46785d70222149200ec0a1000a00a418e95590eee001400e8da91a2a09546f6401d814212e42598029082a101c45183270b760c0400e85d70e36511c13e401d8052028420c9559000a0c7435582d500a2540c9ce824700360074950864483ef4d549378ece837f29ac53684e114e50676547924d1551044e2239004814307dc37b80a103ee044c0ce855d23120f9ca41857b05aa579c467419d8142044c0fb84151f2a0c6c0ce8029060216ec01281bf00e205f40b6817700fe02041e784190b96173c49184730de61bac36883510efa119ca9889b501562a920dfc113063602842d7411383ee06740508025000a0cb41bb81bf0ac61b9c3778641077a0fac089822a837f06741968377000a07dc05083010b761bcc16a86fb0dd611dc1de81be83ef0b5c050819d0052106420a81f7080e577caac85bb004a07f40be817700fe0204420892306d20c6c38083c30b0a1a520fec0292bbe02840ce84150c9a07de01495df05ae001418085bb05aa522c0dfc4e529f50676192802906b20c6400280a12bbe16ba050c4190141043e7a3825b1fe102861f283e309360c04050819d082a043c0a784bb02f61bdc0fb410f8b9e172c01486d3004a0cb41bb853f021e1bcc375834d119e540c0a393f307121c5426886010c45043e19683770caa0b3432080e7021d06761ac80a187ca0f8c24d8301005216ec4518407082a02840fe82d7065a067416a871f0bae1c6c0df91ef03520d2c9e4827d05fa12b498193f3089a038411f8853028d08fe50c850c83fb00a424d8301029e12ec0bd938703ef15f4359941b0b2a0b140a38f2123a6227a0cec0a10052105420383e507c6126c2dd82d7065a15f416a82c9037e06a41a5859f087e111c0d483e51d8e0ddc3a18029082a228c1f1849b060216eca81814705e20e8c0f88973033a1f9c87f81cd1066130c0fb81fd09da13ac21586db249a14642928547107612b4b1d881719322c8497e8664837f0da438082ff058a06fc26e91d30b2a1032050c029082a0f941f1849b0b76028418082d506820c6419283572a060bfc1628147045e4fcc8e9823f143206bc353423f85fe1c849aa86f11302447411f40a1814200a4aac83e505aa0d0418c805111ca091c00d801d1c221912050c3e507c600a4aac83190486540a014c28307ce0a0c014859907b20a6433d8289004a17340504029850600a414342838ba600a42e8878d000a12fc040807f05320a5401283cf0b9a101c7b688730d6a12041f988f505a24efc14181e5056117461b0878d000a01fc1f2802919a227ec1aa83db01020a6414a85bb004a17342e88407082a23d43cb876326ea26b449d91288f2f048c7ca818505a2079449d82b08f1b00a419f478b80fe24ca141c66f050503fe07f81e103091d8e29c840083ef105420384d6830307dc0c0413b8e5604ea30fc4b90c3d09fe012876280d301a413f477d934226a233ec1ed0cf915be2ee856e8c4718a44dc42c38a5a188a0f3c38d0f2d06060c081e6845308a416147778786))) (q (q (ReplayFast.packedGroup 6 0xb8c59d41df9b5235fc1278ded03be0f8445b41df899e08dc0518dd31afe1df49aa407d8afe01f20d5c73913d9033603d828a80ab1544304803305fe0e94a7a86d90daa1f843f587e30ef60152043c0410716182407185cd07424ed48bc86d90daa1f843f381ff03561edc42c93f927fa4ca4099923b0cc21f2c3e687c90f82077c42b82eb010e168411d408d80820bfa02ac4f3088607fc3db93fd031e4fe430480e3044601041c59079019a0ccc2d2884500aa17bc2b688a080ab01540468744819b19841b7813301c6088c020838b0f961f343e487c110ea077c42b8bb7287a03342b685f10b420a7c2f445fb82ae00cc29445efabd221eca1e45d796722c9c5238577166d174633b8cba8b9f080c9c442ff85fe4f9a2e6c5510c6a45b41d042ef85de1bd207dd40f107621d4251873324961984af080fa8b6343443df90b6854b177c15245ad9d5a3f3c7e8865d1fb5151e29a9471048d14a6071860925890b0e29d82c282d7133c0b542078412151a048c091040d06d610281b48483091c29a82250a521a741204543842218c2161c54305850bce26782f2808f089c02344cd899a205497e45ab8c8e55aa2c4c5cf0c42254a2b7c16117ea139c5f745658426248a29ec0dd228a023a06dc20f2442036a017c02f017e3b1a006c03907461fac3bd926f001a0422158c2dd285e4d1a157c5030656001a142c6bd09c2273a0f9c1ed03ca0732087c1f305f625aa02fc2b108ca118c1f1857d099e017c04a8093117a025c20484b907ca1184229849b0832043c4e986ed051601ec157410f8f2a3a844d194d7073a096c08787e11e6a0a147a442b180be133c04983e30036025c1f2872f06320ac4a8144ff816e00b2267c8b70ad227ea20dc41b00390fe67a68eeb0522400a0fbc329010904fe1098025010201fc0b680f9124502161b084bf030e084c0c2813f07b600940408545010a07cc26788731eda58340d4814f022214f4991912905624f3c29483f909fe07dc7e78f430a9f09647f2453d899e334227fca11113e284a267c4bf07ce27a208fc4bf023d13265549267151d047e012811e80a30eac02844b7ab5a124601282f483a7055c0e94471843e552222dc2470a6a03d2121c7190e220e2412144398c0e18ca200c4ff092105d60f281f30309047e08f88712b5905ae0ba816a87bf213c50a437987ca4b2a1bac3e3000d0b8635f91f285034764453423f8936530449840db81b604e410341fd91520e020e7c831074504ae2b2801d0b9e073c095841503fa16ec2b185650aba1ad411f80070aca1574294800528ae4b2c1a087130786239211fc007000a3e5420041fd8ac6157429c41cf8aba14a400391f719a1069616a81cc8257159400e83570aca158c2ae85bb0d6a14e40958aad192207f4671418385023b720b0cb6702c206945b18b6f0e72294c0c1887d16c905860d28b63039e0584562830106062d7c11f831116e108fe3379513138906960b08ac5034a50c20f8c1230e2d06960c18a5316de2db4107903b16c9060e5b68161158a2d9c0e7807105c2060c5b481a52b522dc20e7c16109762b120d2c49d03e1060e5b7823f16e2294c5b2818307624de4401885b1449060e5b3823f16e2060c391867916be0de40b08ac5096201c42678439121e2d942ee850b02860bcc1b7865b0e620694b1a8b6b2b2a116c00e8b6d06ea10745b98c0307da1af40e7884a86f3058456284b114a6085c5b18b6d060e229c3ed87d9100e2d94529937907620e9c2b7418396ce058456284b1028601c4529929916ca0ec49bc88090fba0b840c18187042e0c044538b6285c32d9c0b08123158908fe5b38161158a12c40a18a530a7a08fc33683b116e64a945b28b6b16de4de4401883721ce2db211fc161158a19b4ad341f196de07c45b88a53041e16bc5b241f194a6083ca2188430fba1cdc0f8955d16c507c61ac8a53041e510c41b88430fba07c45af8b7306822d8435f8161158a1d0410b836f0e6e141425b8b690cce211c2ee8b6483e30584562823f25aa07c211fc66f02c22b1419191af16cd07c65b18a5311962dca0b0cb6d041605845b9872d03e22d8c2a387db0eda153c52941f183e22dc4529807b16ca2db45b7816116e61cb410580c90bba362c87e89130936127c3b38c0316d22d9c40184370cda10a41d8849083e32db40f88b5f28a6294a0f8c14f000a05845b98b6f0b2a2db4251831516ce1cb40f8883b10ea55cc5b484ad0632001a0f8c16116e62db4105823e82c305845b8831516da1ccc1bc820b0a3220ec43a8b6f0b2a1a4438394b882c30de45b38b6d05c2243439e86470b1612e41ef8de516be07c409983090cb619b45b481610f860bac117847106562dbc003873728b911c61bc953082c304cc105883f10321e1426481610856040423884df0a250de65b38b6d05c22434251849f16e22da439e858b0cda0f7c0f88b5f06f236a41188b5c8b0b182407188c08a8f0c3c1c0452f800a001a213c3212b890b865b682e116ca294c064820f0b5a16ac06d42e196e22d9c5b2852f158a294c0648b6d16de1cdc2eb890d0b0a137c2a385890b1a15e42cd85fd111a21940518807084e0fb417088f312911626389871f065251d22c2c52f158a12fc5b6873714a6083c2eb90f5274648fc2c6891116b9151e2978ac516da1c7c2a38c03235e) (ReplayFast.packedGroup 6 0x16842ab84008b4300f42af83ac8aaf141428595970a0e330c1ff89eb07821a82274d07d269d100e69f85730806388c1ec83db1c8e349c252c25b1b1d10d60c983e71a45100e6ea840307b20f6c21a87f10ffa56446ef4435a6a6064c69a40eb8c2603ac21a40ad8a9a0e8a01ec0ad007a07742528d4d1bf2103c2018d4b2b1e3512252c4130159073eac98e26815b129427480ad006e17342ab85e903ba102412b81cf1cde168472941cf9bf207740e782d51c39155e25284e9015a00dc2e68df90aae16942e885ef08120f2c2d345ef83ba37e472181cf1c9117a60ee8df91b3a073c6d1455783ba37e46b781cf1ae513a6252803d03ba13a46fc40ad894a00f40ee8df9015a13a66a18e351c62563c2048e26815b17bc25281dd015a39bc6ce80430b4217a2056c0ad09d236641f28d0e89d307746fc8043039e34dc1f28e66815b07746fc84e91a6e368c02180ad07ce39c2274cdf90aae13a22f7cdf90aae129401e81dd1a9a352c274c6c309d117a62048e52839f155c0e745d1832642941d245cd9bf2155c01e81dd1a9a352c0e7c1cf09d1171e01b80411a11169e0ee8e671ad6393c02085a08b4b1424282954102ae4eb22d0d3d52b25129601e84171a7d0f1628585050b4e565a01ec03d078a0f5c6ea43c5807a07741e28e3507b20f6c7388d3704b6368a1e2c03d0a16142425283c51baa0f641ed8e471a6a01641dc87f10ffa4d042018e54878b0f141e68e32894b00f42528573878a3752252cdf9007a379c341850b0a1214142b98e23094a206c3f69341080638ea2b9cde70d06142428293530ee21fca01ec5a10ae637e401e81dd0b8e169472445c78aae2d2c01e90f30fc21f9c3a3883326a638ec20284e91c8516862b9803d03ba16841f183e51c8e39c469a90f3214a064a2d0c39b0a16141c2828cc30b42565a2b9cdf90aae2d2c01e81dd079a0f2c9f385730fce39c472a883309d2101473645739bf2155c5a5803d03ba4f9c05687e71cce393c41984e9080a39820eec0290b761c24285850703ba1c0c2828407082a330c6629597153e2f9c9418b970ae6169e21b8cb6815b142428280ac8b4b4f9c8529352815b02b49f345a1a82e32da0c9c50b0a12064a2c4c6dd0e3915b6008801b0f15041e01f810704591566106955a8a07050c2d390ca855f30ac1578503182d14c621594d2855f30ac60f873b14ee0abc35d8af2855f14c419482ae899f0f3405742af985a14c496a8c170e7212fc15780af0d6a08bca0f88e3099e0c0c60882d122c1133e6148a770a624b5460b820d07023f447eb87d708f61f047ea93010892133a157ca770a624b5460b820d055e00a461684bf0b1a0f9c1e683d90ab24e9c0108ead1fba3f447e785db00e601dc1dd8553131915662988303182219bc8b0904712b6569c15a8b77182614fc61844cfa2c23042157cc2b0a621564618873d010a30b425f8a77003e307c26782af0e32274405744cf8e7a16341f3859911f245cc0768007099e137ca5f936c8ab330b439b8a770a0a14c40428c1106de2ef490a85c316ee0d2c60986bf183e1774363917f0762196c33394a5185114c66168531182e29dc2ac8c2f0b2a4e9c60f45598a62305c1888c2e8a6330ac281c35918620d546168a77177a0d5c90a8b76801b163400644d9805a110426c44f38b863d8a198c18f0661077e0ef858887bf077c1ef42ef83be0bba07ac1df01e9116e0ef845a827f077c09f440183be10021dec1df0779133e0ef898480a7077c02940f983be03e2262c1df12e50bf60ef82fc890f077c467446983be234a222c1df088911560ef84868887077c3e243dd83be140a1c5c1df08d103de0ef80f6867b077c22a416783be059a030c1df00c10cae0ef832a83f7077c0fd4333a54a10dca96430787b60f5c00342a98c7a089a0cdc1df0552066a113c1df044e14c2171cdbb25d2336c2738cd48597139c1029243219a57aa157c649097e4c52073c1df01cd021696a8084853f12fc0c34085a2c20b3c33782d1064612fc04295a707090a5e2f583dc81db077c157409b83be026c076429583be084c411423b89ce22520dcc7ab2651069e257866d254905169a2923a815f06e400683331e9e535c11d93550289003611d9503000a3344038814f02fe54c414f81b9052a26d40a28111003a00e41d187e510a21f9c40f87eb0eca1f843d4829701123b740d3800d04e2171c05780c70b2a244c25542979efe093c79a429583be540c0028cd107be0a7c0a78413028a044489b889f01c606a4953828926aa08a61648f3e8373077c14f9503000a33440a784c511d20b2c14a81b90a960a4c95381a9113e104c0a241b983be0a7c7a7803f11d20b2c2ac9503052a01140028cd1098a05b40be814f0372401c16489291f921a5436e85288373077c022829703720cf40308228852b077ca81800519a20a7c47482cb098a053c4da803905c60c1c16481b99f920a540dc90ea860f0b8c7a789b52a06001414f814f200e0e2c18342e3853e26d401c9503000a33440bf953111d20b2c0a786830a960ccc0d3838b05c63cfc99480e326790e2e1648cd08667134466843079bfa3f22171c24f052217fa165cf530ce6402214fd50319a215a44fa8f2084770f6ca81400d835e003211bcaad19c617446484223895e209a0ffc1ff05962c0c1838a4683ff)) (q (ReplayFast.packedGroup 6 0x5a6336864f0e820c9c46b40b582c202d414186490e7a30145f8816904362ffc18084e3112902d66028c0b016a05845f88295179a0ab442187dd2aca0a0a156c4a310260ab45ff4295895a0c3448c8bff09c62254141c35917bd02d60b0814f0cb619e43368bcd181604cc186835917be173c3eb87810f8221d41758c05067257fc12a80b4849f0c840f24237856a0af49848bd080c725544a88063044f0d045e841ed84ba095417541cd8622165438683810e0e4e3a0b9c1270976000a0b4c4af044d044e21b95f2820f131c8a540f582e605a417940b7820e07dc65480f506ca02dc1f18cab17ba329c20c85950b86401a05bc3651956041c5ee81f7195203d408e8213004a329c20c85950b8602dc05c900707ce24ca083c0bd01eb323427e80f50976084c08e81cd03da04fc08d40f5823a13f425d810c805b0d941a58175042615b40c2891f03ee00b416e80f508b60ba4057402d83ee26b4af88611015d000e01282130ada01442b282f5005a000c0128051042615b42b2836506ae06a40c2830106520b242c0841b07b618a4038814f07ce08dc14181130a1e165436e8ce4805b000c10981a9005a041c1278185059240241f0859e849f0094109856d00a20bd42b24107804a0144109856d020e1592016c02500a2084c2b68565005a041e17a93be805b0d840128051042615b42b2891f1e4a02dc2a2802d10420a54070841b020e19f47c8824f1ea5041e16381a9029e3d4c21a81068007009402882130ada000c2b240518102014404084b68adb00942b6458185ae1e422b9c19f09fd14ee108820f153114d666e8cb7274e323227cc03700863a3a21ac4351ea50826187820882cb16540b241f7823a07da279c7310b010bbe0f582ee858719c41614035808600d2241c4bd0905081e39c82068573055c86741df8572500a0e9c5cb03bd00ce01981d284fb17cc13e420984121722195c20f12d90bde0a082f6844b089429a82470a76186c49d426984d2490c0eb84f910710a9e10284e70b8613cc38291f2844f19b448c41ff8c52196c34640e9854e3ba2026c097009900460948010809f16cc2da832a802f18ec113401180960a240278017002a004c00889dd05aa0b3c16d8355144203a433d82c10ff200ec01586010c0e182488f8fc281d3288407487f903fd03a626080e88aaf162c27d85aa843712bc10d454d88b24602030c0391d9d006e00d801110c6424c030453d881e0faa28ec7350e622f7a234c02908d2175228dc12306ed142e02190f28a1311e422443af8a8607245c64189875e0622283c01f20d9070e02181c28a0b010401f933489ff050c25892488007047400144d7841e14f226ad2d500091206a5e911e87bb0474ad642318462224c38382ea83cb079419392d5000a001c96a876083cb4b54002832703ca419c19f41e5a5aa0014193800725ee0794240906d067e185c1ee801b2541120696a8005064e001c3a082250e3e160c2f5848107c61ac2253c1e1125d129610b81411b7d11ae1d3938688cb1c4c38f948c88bb51040474435a0160a347d7442f8f42148c3a84403882e284201ac0351d15100602f81d5862e51ea0b2c20f0e6601ec251831529724b240b2870b03b2075495441f9a12a07e2122c38904890fde82c956e803f0a7400f888e87eb1b9c37783bc819b033437641bd881216e202acf97037a127c2518c9a8003000402a40878002021a13ec00104f90f1600090688773000498f43b780021d5a16cc0010f250b4e000884a83bb000442341cf87da028c4a44193832626747a14193808600fc78d415b82ce0012075c62d131500f601284fe8013107488d8edc80070bd4ad64001801200040018e47094a00f2001c03d00060f2c732825b1b3100f60018de700020f941e58d2680130f34075400381d60f346f78009000600f40ab8d16807b000c01e80410a1214149d680ac81d700046ec403d8002100c2b9803c8007100c001840108b900f62098e22800756641e28001000635941e780030002359401e83cd1ae100f60018d090b8e35a40c9803d02b6357a01ec03d27d21f8440580eb059a356a001c003039e07740ad800105a60f3470642d385b200f2001c1cf03ba056c001803d05b238620eec0030002077416983cf1c8d0b4e1f381dd8006000469a83cd1a4d073e0e785090a0a4eb49c941938a1214140c984a6839f000c0008da1079a363a0c9c5070a12206c40f880b0fce4e2c21740038006002600083cf1bb1000e01e80031a5e343c9c987e1101603ac1698d1a800715342848505006e0e8c3f3881f094e056c12d803d05b23622000c0011bde4d4c235800108ca38cc26a93528003119400081cf0ff61fbc21a4001880610240ee80010e8e1f8400487f10ffa142c28380030a3a0fd2004d3d31cad000620184090a16141c284819307720edc00480010a360e8c3f087ed07ee0f9c69544d58fe21ff40e7c403083210240e78e3488d71fc43a387fd0fc24e4c0ee8da32b264e4c6c98409080511962098402886b4d4c21a8e3288bb104c6b044038a0e14142858cc30a16141420184ef196d100eacb840108060e6c2858505078a32dc256846e88031004282850b196d1006acc8401007a11ac22e846509aa135c38c81eb254a565a200c5050a1632dc203803d08ba1194acb850b0a0e141466189eb0d2e) (ReplayFast.packedGroup 6 0x2ac5ca413580e212cc00341078e6e0b0c083866d0936258435b856f0b1a45cc5f240d3817602d439b92d506aa034ca9c82c3020f362c5f240d3817602d439b837b25aa291c8c680d30d3e01ec6c58b9481a702ec1bd92d5148e02d41ac9215043a0fdc8c740bb81760d5453340bba31a29645548359155e0a9c05ac0bb19ca09b41aa8153174602ec6728cdd09ce041c67180b50616225464740b5817633940f0810719c602ec672872902a62e8c64780d3016a52bc63a834904d902d605d8ce501a6054c5d18c8f020e338c1888729155608040558bf1016a0d2463a40b5a48e1f5443687d30f8e1f6c3c786bf0a7e02d491d9159262e435c9fc87bd2135034e0a98ba309ce337205dc10704720d646478ce302a62e8c18885cf0fb6201c555802519ba08dca70889519ae126c24e84df0d92333c0a19287026a32e406980c903a602ec1e084d884732ce41758359191d041e0838c8f051e041c64781e199ba2aac0a98ba304720d545f8410799ba054c5d181070f9e3392083c2eb1672192401281e1097e041cad3428f86b23392136c1531746018c555823919b908de66e883f02a608dc5d1415385da2aac17b8b3919ba083c13684df0e5a145c41b8839107a1f1c436876b02a6323c1ad806309ee335c1a28c75262e480c14782de82a70bdc59c815303ee338a0a9caab05ee2ce466e820f04da137c396851702a6210a17bc35705d6323a17ac0c724c109b61368357191d09b666e873b023a2aac1b2826d19ae32e4a3680c901464c6a136cce51556083c98388430fba0e0a0f0c36517462aac1ac8c8f19ba1cec26f84f519ae0644136836317e102ee0f08aab01020f745d184e7124a33945f885d301761072069caab197203248ae814307da109492983b1055e212424b871101a602041ee82f481a758d422084d30286125c38c871110920ffc8ae802509b2034c03f844305eb0fac5d184070c22139c1338ce4826b45740a1802507560ea41b986cb17464a1c26c84e7026a0f0467283fd03a5078639d8cdc83a713d48ae88af03d6078436484970e221c7c0e993bf0df90bce268829a85d72aac03d830f041a33748c187db0eda0baa176c36519c90bae55590fd19710b7e9828cb8858f1bfc38285fc85874b3c57142bd8512020a156c1930afa0b7c2e280af028e0bb41d184eb0fc21edc9fc82f08383461441e876b041e43f412e9172836b06d40e089948237047408d4295845e0032141c4bf06520d8c003426989a20a5413490c50e820d64014955905064b2c8c49129015d0a560148006850700a429742698052085c297410b8ef6042a127c0c90bba135a086c11d021908e62738268803b191c39e84b90aae20d41d3801d0a6d08de10184e30471089e08e80028437177439b929c83db0f7c95341a78fd602ac9e8416985ee4c8a09ac3ab0586531a076d1771ce502d635f837e80c72fc40768c0d180a05a439980b517f2197c0318ae9093e082c4a881a717be04d426f84fd09de41340b08bff107620dc35e8191099a205c412944523d60d045e8861511360ee42ba86e2826b069c5ef80ed181a02d45fc81690cbe30140318ae9026a086c1138319179a08dc0b0888709ce20ec41687810f8207b4aff4237834e0d5c5ef42278436069c5ef822706ae0582113c0ed181a30142738fd8843705a4031831515d1069e602816900c65024574416982d23034076c35901d905a6605816902c203b405a8bf900c62ba4602849f04161cb436684e7106e20e43e3878910da089c35f93090c2a226caf5923b21ae1824319938d213505a68c680ed816a2fe40318ae9180a127c4f18bde80c72fc40768217064a018c60584bd010a1d041a084650c9e0d4c1c5878280c703b46028359181a02d45fc849d06ae018c0b040ed980a2f7c07684df24cd03b660280ed024602d45fc8169181612f4ad4871707c246020b4c49d09760e9c4f940ed97be4ad43eb87c114de083c05a8bf906020c6c1948bcd18164c0424e822f001a2a1a05acbf1074e30145f880ed06ca03b427d816102d202d457484b101da069c5ff821b221e10ac11b95f7020253b43c38789104a1f54a3792b517a20d1c5ef42378caa03b210dc0ed004a1c4438c871f0cea074ca0241a7816a2ba4258802528ce10dc33a934d08da0ff40c64169816a2ba425880ed004a0d940b084e317fe519c34b94170cea0632076c0b515d2303407684df09ce13840b08bf10ae62ffa076cbf101da499c5ef40ed816a2ba410b851b016a0c9457440b594de02d46058c050416503c41e876b062a01ec94792c8816b19b460280b502d203b426a8169016a301433684b301da093c00340ed829e03b42cd8bdf061e22545ef830f029e29bc03d800506ca3ab460684c50d4646ea076c70f0e260014076416997e219b425993590cda12ccadd8c0d180a02d43878741207a2f7c5ff84e1112a0c0490640b582c202d4606816917be069c5e68305047630120d3c0b5181a05840b48bdf248e1f6c3e8814d046e302c5f884af034e086a11bc0b5181a05840b48bdf248e1f6c41f88871809086e844853117fd05a605a8c0d02c2053c602872d17e205a46058339110e20ec3c087c110ea086c18c8236843702d46068c0502c22fc40b48c0b110e20dc3e3883b10ea1f043c0814f06721cb410d823791322f3210dc2370ff1)))) (q (q (q (ReplayFast.packedGroup 6 0x1202122c17f07d20d4211bc56708890896324956b027a19aa102cbdd14da2f9c604807b1461080606381b6819b274c003849b019a3ab2062c0c501b903ae07580be835f06bc36e8584831319240c441fb8fb61f4c40390d1242e42b470b41f381ce1b7c04841d188120c120e1c1c502d506ee0dd8fce80671b7401941bb87b63ab20c6c3292419046e0a2811a83130064ab583d30cd5060e424915d0b0e133a0b9d15d02e5043605e894881f3047408681f301f2046a0b9c18d282d04be2739185107221b43c488370f8e210c396836d262e4c240c795eb0d7e533405286e10c1204bc0e183b7018a0afa09ec13d06b212fc1b284b909360f8c1cc82c1033a024405a80d32886538441e8b87148e1dac8c7413d86c60d6425c849b081903fe09e80fe82df047420340f5823a03d209fc1e305dd021e2a8808681f305dc09f40f78a5a0892075c11d067501a677085891dd500ce2aa908f085e42aa001c0510602084c08e832912c601a400183dd06c247ec24884df00321e4427b80f7088e0a6496e9325101e2844037868304b600cc7a44069897605bc24d811d12c60ca418d805106020d841b2817301d6137c07c844704e601a405741738936072c075c019016a02bc2e29527058a08bc36e8ce718aa0744649405186520f8c07582d706020f9c08e95cd05d20f6400184df00a20064109836112c60fd40118a07088e0d2c0e5818281d70c6c109811d07c603ac0b983e10ac2520c1594173823a0f8c00184df06ca1634180801907ce13f420b836112c602d426484db139614d486c83fa828b12441ee4135840a0804536412987ee04e2088c1290311039e0e48543028a0eba05dc0bb17ad0286219956e8033039c01484d100320bac09a920d037600640148415083211ac2b193f101ce0bac09a811103f605cc4d980a105a20b6c50c8259238e22b479f4173805200642b193f108d607ec20a80e705d604d417e84d102e60ae4134417390aa274c25d812302e6129c4d841fb89a216ec16f8a208377006432a80e6826b0bf41e082f703f608da00cc02901ce134400c813509720b0a00cc01901ce134419f80af0ca20f9403f812302ea151c37986eb03760e2434782448033039c26880292ab20b642978007015e09a4af8807f23ee091c00c812307090b6626880e7057312ec32840e781ce13443ae412b8e7e461a073c2b90052039c20c84d1000e0f9c35a8539155a2e945f980ab25663b8c12c8eec81cf00a409584d105fa0b649c386ef0a5e001c1de807f015e089407342d98052104409584d10a5e001c04283e71eda109429983c3015d0ae60148419082a1344086852e804b17b40124297857253fa0e1c371018e0b62004c289001105161068a5a806b070c01a8144804b009414b4437804a18ba0c2c0250309019e0128066803b009400e4425804a11a204dc02501350cee012833a88370094350418d804a0632203c0251041049601281248803009449543f5804a24ca00cc02500310f7e012864a834300940d04199804a06621e9c02511f10f0601288f28773009447343ab804a4a2a04ec4d11ea202747f343a99e263c1c791828d0a190e464f88c06871b3f3c1c5cf4304ae3aba1c1cf5304ae3ae20efc14f000a0b9c3048eab09d6055c1f18fc4813b0b5c9c987eb0ef6134480582c91f96038c739814f000a3adca6f824d02ae077a021c0430dba0272087c6850dba462a083c07d0afe043a03ec10700f90dfe41b892686f70c3c8b8437389de13fa1b5d00720121b7480043398c16183c0ee41f9835e499a02cc0590ebd02760fc90f2812b025404e829a830b084c08e8185005b047401642c380521574161859c830b21c40c2431f89a23e6a186c329097e0c341ec84bf02410c361ed81868027008c0098904860b105c38042f783f61842176c1572a864eac25442eb8c7e228a16fc4cb08323f720cdc0fd1901065e0cb92ef0941065639c851d17c101662d18571071a15244228059071a1fb43a28391032a562a087c6930c7a066c0878506845b155411642c38af615e4243955882d705ac20042bf81121eb4138428fa39620148c240678a021014033427389a23b72136c2770d9d08e601a822c83471b240d1423787ea556210ec5df018e135a101c20d042229b20f0d50b1e0d074e508806f02ae4b720dac20d040629720d8c0c902a7177486391ec828b141478640db8192036a083c66f20cd034e083836501a5041e67080bb01a6323455480b506c2041a069c145016a2aa405d8c8d01a631cc0a981b51742477c3e987c719c248ec98487db0d7e1f5443688070e7208341b589ff140606c43148273057e16fc2de8cb70bba579406491c903ba02243068754836b2e848ef820d036906c68ef87d30f8e4c2415a82dc828b02ec069815306d200a45d08aa90176323405a80d318e6477c3ed878f031e083408081b10fa61f1c0a9814519c106d63ed876d06522cdc03d90fd196d054e05d8c8d016a2aa41b18bef07a6579465b410797de170c18f8cb681a70d2c5d080b50176323439c8aa906922fbc49280c9196d02ee06980bb06aa2fba05dd18d01a60f4c05d837b25aa291c0da80b506b2338409d8cb681a70c9c3a080d30cda0d54083849b0d6e04d61f38006820f4b5419380d3016a1d048c680bb06aa04d408387372ade20f43b58d8b01b2) (ReplayFast.packedGroup 6 0x26e0748a13079200fc40792dd00d64b8c34180ad0fce216404d80df00d600fc407855103a60184144932903861ba40c28368813701ac96e80e914264b8c01f880f0d060a241e480ad015e1ae43f388590aa23b740e9821701be001c994808103861ba4825809b0282116a074c3d900d2037e03592e303a6053c01f880f25ba0b541648a1103864d2c07180e910de00e43bc4061807e1b4c00c806b25ba203c2a880ed142606740308683264a0f8403781c7038617ec06f41c785920672030c19d006a0064035803f101e15440a786d3038e284428f82c910de070c88380e30a5239cc03041c785aa067600c819d01db0064035803f101e154436983c907461f9c42c851f003201ac01f880f25ba1a1c97083c90aa20e8c3f388590da64f5c0e3403f85ae0b6c139823f0032284403582d10386038c0c3814f007e3b3c01c829107c2284c2a98e1a807f09cc11f8019142201ac16881c301c6061c148803f00d6155411f814f07c203b4509429184e6006403592e30a920b44508877304b23cfc0718f73033b06745094273a5ba4f944ed40998b76068c0218ef11d9208fc7748ee504e6113c77380e50c0e3b3c2a9823f0b760e9404c93b522f21f843f3880b10b20014842950100de36d42e1807b157509ce2dd8035016a08842e18aaf000a01ec0374043847e3ba42dd81a31dca0b6c7788ecf000a010a04fc09f083909a643787e927a5027e2dd823f25ba16ec080803505b6203c1fc809f00121b742298341016a2abc1108209192508fe24d801903a5089627e846e84332b642e18ad483bf006403541d594a2170c52641d383a60a2429741d3800a068c509806b05ae203c03782d5142200040e3c2c903873cfc1488ee083470f5c0ce83db00d600d41d382d503a6088206fc2d5142100d606f82d7006a0676144830681bf00d406f80190826203c1ec822500324c940ce803506ca0a241ed83d70385067601a82d5038d00d606f80190432001401a86530c92057616b8636806b0d9414480df00320d340d1849926de2594ab580352b9a171201ac01906ca0a2406f834d03464dbc29584992ad62594035815d03aa02d42e083590da609cc01a82dd0602067430484eb1f823f1c78b858d03be175a0cec03505fe3c6c7e08eaf0a5217ec03d819c8347037c00c828906ca05740ea8317034601ac0c994d10f2a10d417386010c0e447c14641a381be0a241b2815d03aa0c5c00c806b08f209a40c994d10f2a10d487982e70fc2148430086070e8e0a3411f844b03464a9a134c0df05120d940ae81d5062e006403586d3032653443ca8435075243cc17387e70c02181c42c851f051a112c24781a310224a9c1348ea0851b3d241468fa484d31a1c0ab86830bad08fe750932f0f3908661a680088387137496e81d30d063bf20aec35906ca0a2410c823f08aa070c11f82890826001c16a815c83870a2411f834d0caa1b4c09e81c3074e0f94134936f0a560f8c046c5c505e2051c046860909d609ce164863684d30a2411f801907ca19541d381c300d609a4164843529a20ea4750800104d7547c79f4269847e006406f83e50caa0e9c1f182691d723f7c12e900884d30a240e186e507c601aca6883a90f2a043ca6b423f8032037c1a68289047e25241f283e3223643b4871827304ba132a11fc289047e0b54297423f81be1954a4540df89f6103c27a801906ca105c1ac84df00d61be4134823f07ca0f2c1f184c101be0b541648a13101e01bc99284030002139206fc479087a16b406f88c5056e4744521423f84d213d400c841706b209ac96e8773047e09ba135c2690df2103c1b28019082e0d6484b86d306020b542018a13101e4b748c5941929361a0c2a0876e84d31be42078289082e0064369867b027a14bc16a84031426462c4074149955e02d464993a7197903be27e810c80bf0dac02f40339d663a3c0198e7880a73ae474483a51d5d0096180800706aa01b419f81490afe419c1378025061a0e3407784f904f6014c20083830c0216da12bc3010efd07c61d381f0848f10ac91740e989ba0f6c77880e91dca500c1648ee0848b3b942078eea838f0f64034405f9e9e104c776900900d2134403581c70066017a0e3c3131fe101a61ed833e80bf102c80040438086017c0e3826b02d5017e035874f00d639e49aa825705aa4b82021c4f900d6154402183a326aa10743f382890522121442c911b066a01a2021c4f900be01ac021824526aa37d43ca42458a160b9c36e93550fce18041448833226a05ac26181a909d9010e27c806b048a0b9c02186071bea3e92122ceb305aa095c7ec405f88c611842298245048e13e4134826b00bd09a6035855107464d543f3829107f221642268ee6848f0e2c16a8fce848b05e4002409d88b21ad2035c06b1d6e010404e85691fb9027604e8f8f04963d4204ec04100d63adc9fa83e706a101ae0358fdd05aa01060208245013a3c8a020c04107b2549a122c0411d6e3f74035c2571ea10106002807f07b6053c791824500d60f9c0578f511fce3ff4803899f0d023f2c884856b00820b348054041808202b43f1874b0fce207c3419355113e12ac8c582a70b2d01ae79183db1fce09147fe807f029e3f741a883d50fbe2c643f58fcb0f4a3d442ad824b27360e7c8ba8f8f051203847fb862d0afe01ac31280850c22)) (q (ReplayFast.packedGroup 6 0x227204cc0bd0dbd025e8c288390f12083c097810522b102362de85bf230a20e44368789106e209440194ed21b61af4a6991eb0072040c05291110872181c43487ed101621143a291a908620ed49bc407380e60312037c0c90e6e0a3c0e788ee80cb1ce42ef8395112609743d840558bbe20ac463825511250146648804f19622a646568ca900a22e4492187370a76015491f8c1a80ab013c6588cad195201445c89243107221b441b87c709ce1cdc14e84ef00aa31c4a6682e10d7e0b2c19882710b7e06e43704055809e32c465480511722139c54c8cad0e0232141f6828e80a3324464284f7009e32c4654853b00322a646568051021a25245f080a30275014665685dd09ee067c0278cb1153232a41f683ff0436472c24d880310b64e045f080bd035a01540929248809f0d8c0048be0809b177c27393a2809701141f280190012225c035829900d227cc02593550a9d012e0c98f071afa3d3c7a98f4302b253d49f3918b113e148430187e70dba28b440f827d06fe12aa022c071008706ec7a0803f80124d5201acc6506122d5a017c3e7015d008e0048062802b047449040098032002420b8023001200bc0358289002a07146fa816b102210d4372879508261a1c36e89a304d2147a00ac009082600540178651002a00140358023005e0f8c00a803508ee0344110402f802a0014011800905aa00fc01780a300d6005401a8417008601141f1872708ee0132022c5c521f2064c36e82c9028e43cc3f3885927ae13aa021c009082e3fe41f182c4807f0024209803f09360b5400a8005047a012a01fc015000a0e6c24d800905aa008c0358035007e07847508157008900fe0358015006a008c01f839b000a010c004828905aa126c180804b009e4dbc20b81d108ee265c07a835705c5013e02795cc8097002416a802300d6005401a804592160882021c2d508e603b201fc49b00120b5401180150b1a104c05780050d720ab485d40238512005401182d70a5d00be209800880470b5c1f180150ca1006e1808650801302ac03580150346284c2a9803f0012284416d8043101e0e843f388590036118416780b50386170c9eb401b802a068c04f806a801301bc035800902aa4b84164806b038600240aa92e1002a068c50982d70002203a004c0150346284c01f806b006a088400d81c30dd2002422f84fd0136026200dc015006a07541e480e300361a04767401b834e0e8200ac01b0976008c00a80508047006405a806b009601140178022808b02d403585c3008a012c0958aaf19ce338400d849b0c521654ab4404b864a011605a80150036012c0a78289008a01940358a110b82070c046817f05ae3b1c056880e811b0a24025804500ca005400d808d29e20d341eb8008811b0a24025804500ca00543b9826f02820bec38f871105ba284403581c301c602d42e0814f046e44dc509406589a20c7c9c382dc808b02d401782d10592077c011c069002a012c2dd85c325c64b84508880f0d5e284a00ac01b09360a24051801900d6005402280b50b8601344c9801b07ca12fc295815d0045013605a8cbd19c2277c5574023808a006c29583e507c612fc00c806b016a170c209804b0119005602282890036013403283e5096a4dcc00a802305ae03aa032c01900d6104c4d185530096064c1d187eb0ef607840a79371051901360228019005e535c025806b03c2104c4d184350aa6064c00d814f015a105c3ca810f0dca05fc750825b0451011625d801a805f0f8c00dc03f0826012c144803f003201ac01780450036013405f8a27012e07843728811029e064c4d1855307461fac3bd93cb00ca1b4c067843505a209aa067c68723150196144803f003200bc022801b009a02fc513809700961b940ba9093019e03a4144801b0482019412582532bb903a62528141066d033e01f802f008a0a2400d804d007a02fe011816f062d0136025803f005e0a24022801b02da05f419e8a27017e104c0c981cb003201ac0a7804d1e863c6c2aa82d701e63fa405682c91f810136144802f02fa05b401f804500360cf451380e1017e072c0d4801900d6012c0a7839b0aa6064c1d187eb0fce1dec42c81091e0e0b5c78f8f250b120b2478b402f8096061c16b803f082600bc144803f0032012c0c391fb028a033c750843513460134035804b04820194867824d000208a2026c04b0636061a017c03f0096061c0a28289003201ac0a78097009a00bc07494ef0592042c2c685c509d6105c3048477016a02b42e186231e35042e0a7804b007e061c0a28289009a03a40768301003201acad483252b9a4dbc1a6890b01eb02d42e1814881db0b2428740e980960b5c0c3409386024932025c28901d203d408e816b009622e493d809302ce001a074c03f07c600fc0bc817b067d037e2a881ae815b02d42e1852881570f9401f409b83aa02ac10c4061897202d2028c4bf007f006401f806b03a6203c2a880e914260f24028821700c20e8c3f3885901364ca40e186e925960d4c9bd409b80a20c940e9406183a6014401f880f25ba01ac343832525c1014604d80e914260f2401f880f25ba074c0a7806b00c20a24056868725c201441b482d505920cbc50890eb038502b60748a13079200fc407806b0aa2074c0a7806105120e8c3f587e710b24ca40e186e9059e0da450881a90215) (ReplayFast.packedGroup 6 0x1dc0fb88eb162e086cb1d917326f20fc402c934e8133005402888a5009e2a5c6578ca1041e4c1c41e876b190603246c5926100e22c8408f80b48117164c2df85f8806313dc04c4015809e0024018808b002a298c52b80bd01e63ba200ac01500f6014401888a50152036c58b40a980a2022c01880a9171e04a40648b84811700c4028808b195e2a6c09480c9190d022e02880310116139c45288ef03ae473a045c1a9021100c600a8051114a022c01881c9017e014404580d700620054452800901ea27544ec80c500c503d603d80510d9a139c0e4923f182a2bbc086917281af22946578a9b183a13c4ab74031802a022c0518051114a00c452b84f703e602fe54b8a750bbe014428c94b9106e09544f38a8c8063013c00a808b0062130c028800900f602fc5c781f7164102fe452820f0a3248fc07a8c14811701444528105002a035c0858031098600240458b8f01ea2e12045c0510012022c4ea89d9017e018a045c10501ae042c07384c300a22294004810f190e177494e963b2baa168c045859320b9043e02888a501ce146441c8789002a042c02784bf00e20024273810d22e62f541a495a90bc2319a086c04f097e09741948fd68217013c25f801500a22a5c54d8a57072e1b3441d87c1151a17749d8825d04aa3f5c547832302262a049808a9081af0414073829d002a130c02888a50012146441b8803021201ec06b8ac9164a2c8456f8b1723da139cb1d937907da21fc0459173299a1fec58687ef04da1c04909933109de1422084c01500a2013c54b8a57072e2a342ee93b104b62a3c25c84ef1ee9041600a84c300a2229400481a90152041404888b511622a5c5318a9b069e2a241b686bf01622a343af85190bba58ec3a387ed106e52e40ee85bf0b7a022c401858f108a0e4c2114105835200c426188a500f62c8458b80f5841e177494e963b09d2022a054c1f7009d005602880a9002a03d44528d8b00120d845ea40f5914a362c5c240158152013c0048a6314ae067c05e84f7002a001475880f389722a3a054c05101522a6c366883d10c206a41cb8a97009e2a342ee808f0b1a2a3c25c84ef0a9a3b0206cc2951c2d02a602888a51b16321c0e4804f00a222946c589bb09ce146441e876b01b202a406e80c303b2075c03988611076205c64189b7113a03d4a5c91b3058e1c1c2ec85db0b7e56dc9d4848b18fa12cc07986290736505c63d40f589ce146441e876b01ba075c44e8d8b136e320c4dd80d90152030c039858d0b2603cc1d187e10e8a040c58b818d18f503ce6c584e718f612e41d384ef205101460048bdd00a20d8c6554051809e014406980b989060f9c0c64051994e1cac0278051152a320406480b90bba072458f807b218246c43b683b110ca17f42c680d301db193c1d3809d08e902e625c80d280a300245ee83611719013e0278c8d009e02e402880ed02ca2a3a076c04f192101460278c91009e2a3c05c859500a2013c00480ed170e03d464984e701e503d6027820f0172165439b801901ea126c24e8c89028631ec81d80c922e606c403890c909be54bc1f683b1238a125c88682db229503d610785af18f503b62ca8bd7017a0d9c64980ed01e745cc63d40ed89be138436f8c8a81d7002436080cf86c22152028ca47009f02e400c804f00a21654a5a80cf01d6029458b888d22e606c405184df129503ae05c804f00a2033c2ca809109460c540b280fb10522a0454884ad25360f3c1e694fa819f2a5458f8151190101460278091017200640048ca915322f84591807b190a2a6402880c921fa244c3b384df050e200c8e5806d87da0432027c0b9003212ec0368ca9009e32c40288ca30a764c1c41e876b106e200c2708a99190a02de037917326f243f42c683b100e214f2027c04f00db01b425d83a7203d027e1d384bb013d01b605c806d00e2033c05c806d00e2165405b8a9b049e321a05bc0b901d612ec0368071010201fc1d380b708e252d40738517107a218441b882500120e9c2ca84bb144a0f9c517849d079e31fc63e8b85048e534a05bc009016e04740cc81ad044a298c5f18bdb08560caa075c06d00fe020403880b90012068425d83a709de0eac06780eb05f2045c01e40eb8b2a03b41278c8718fa2e1427380ea81db0e5c54880eb893a16a2067ca95016e3204073903a80db12ec1d3806d019e13bc16b8f94819f048c0678cab193e1af4a5a80b90b2a12ec0c3831b18960dbc33083c50bba3202067c0b9019e165425d83b901ce295c0918187221a0c044148b8906e611c48b98b84819f02e42ca80cf02462a6c0e481a90976061c8868301105232741b9847122e6321a067c1c9296a02e42ca84bb024601b48868301105216549218123106e209441d8875019e139c548917318f9033e273859509760dcc06794d3085652440ff845081d31af4a699111085618a422840cf952645cc63f40c5a9960d2463740b98012018c05c8361171d02e605c80b50976002403189d913aa329c1d3901f017f0d2465794cb18dd02e605a8cad296a329c54b94291642128c03d92c901f648b40968c4d000a326433c84ad084253ea04dc18f0e56139c04d40ad82e2495a01ec0b9007902ae0318c0f02ca3022052c0a514960d8c5288355015628fc3e78a44815700241b08a40814b0024520409f8d2e05ca04dc0970206))) (q (q (ReplayFast.packedGroup 6 0x12ec109891f019d013e004836113a500c6052849f15650056004836100c5004e028801509360164036820f002600c405a8c9309c24c1c41b883d10061dac0278b87041e31ec064937922e643f486083b10b1a01c4523853d0235013e028806d009e005402c8013006202d41078c93260e20dc41288030936534c215808d1912209c1d8806e811b0144036801500b2004c01880b5041e324c9838837104a534c401847b00df4de463d4031802602d4009806d002a126c0278009011a02ec64580bd006213dc963894700de4f143b38c7b0802200c8e5937907da0ec43a692332b560922046c01300b2324c028806d0026016445280150012023441e876b106e200c107923f09362e1c2738c8b041e31ec87e91cb26f245cc03883ed10fe0ec42c694cd0a7a1c04634408da4862e1a037c01300da31ec06490c1148d004e009806f00a201b41078059002a126c0278019011e02346509185106e20f4401876b016e31fa046c04f00b201bc009808d011f07dc238408d80a201b41078059114a005424d80190a2e20dc41e88030ed6023465780b7190d0236028806d041e01644528517107a1dac00980150936013c00c8009011a320c05690fc811b083c28b883d0ed620e44368837104a200c05b8bd5011a0fb40778b851e7a0404074408da3d647fc5c2834b18cd004e037805100da083c02c801509360064009894d011a2c7459084e1230a20dc41e88030ed6023a046c059002a2534036805100f6127c64a8c9909c2244c064819a80270144036820f00b2229400a849b0032023426f8517106e20f4401876b00262c84047c0b7162d004e028806d041e01644528517107a1dac03780150936013c03d90fd01ba31fc6438c83018e0cac60a842b092a124c111864f02960f3423f84510026106a046c47900de01b402c8015009e19ec00283a7011a3acc7f1807b00ee09d2046c61f08e1022e1d8858d08e901be277808b00da016400a849b00a2013c00c80090c9e02344a680fd011e187c031806f02c1023e277864f240210ec00c948b06c2023c076858d08020ff44a480a3256222345c7408f879a0b548c0408d89de19b4966941706660f1c124408b809e022c00a406f89ce01ba045c4ef093607c2036c01509360144027806d1526022c548849f014a2a3c27781f08117013c00a806d1526126c547866d259a0efc1d394170d2e0f7a036c08b14ae016454d805109c200245318a97009e00640fb8091260e20dc5478803104a13f403680a88117014402c8a9b03924c1c41b88030d7a229454b9263085620fc270801509362a342ee93b101162a44249800c811711ec23e842903b60b4a02cc04f00120d8c00e8bd6802b0054004805906c6298a02cc015009e0d94073805100120164045808d09c6144c41e876b01ba01c403d808f05062b7a047c3630029023600e8b868117005400480c906c62f5202cc04f002a006400486490e7a099c1b18bda802b01440278009114a005402c80e7043e145441d8781011e02340458ca1171632945ed89c9139a02640ec80b1163a01ec0af8103012e0d2463540b1809e02e404640ad80e2120a04cc8a5043e1454650883d0ed60284860807109062c72045c08d00a2229402c80e7002a087c28a883d0ed6013c047808b190603246c5926100e2120c590408b811a013c25c808d011e0144452805901ce005410f8515107a1dac41b8803003202dc056809900a2229402c80e7002a087c28a883d0ed6023c03980b10fe21d1c3fe87e100a2229402c80e7002a087c28a883d10c2022c7fc8019081e105c202839d204a40b49a093d31e0502c61dd884d0aea1172056c09900b2039c02888a5002a087c28a808f011a20dc401801926f202c405990372072103c20b85bd080a408c7829035015a4f4a059c4b9009d02c6046804f0972014402c80e7011e229400a821f0a2a20dc4019379013220945c294d30856571c267409980a2016400a821f011e321c8b9858d011a013c0c6805100b2023c45280e7002a087c28a883d0ed62c9403d90fd190d02366498015191601645c3805900a2005410f804f011a140425f8ff8811b0144452805901ce005410f8515106e20948f5838f011e013c33d80b5148e26fc0468284811f2a3c02c8a5700a222940738015043e145441b882515262a6ca69842b23d6013c41e8861152e022c0048a6310721e248688a8d074e12e42ee83f12c764ec42c780bf053a023c9398e2d0672288ca668fbb04ee2a22047c19103660404327845080b3005402888a50012026402c8a9b152608ac2888837107a200c4128861011602a454685dd07de023c2c780b314c602f441288b1116a06a41a78a8906da51bc19c879b0eca02c412240bf81b229d2059c0590012298c05e801900a2229404c8a9b002a2a4c1158511106e200c41280a907da0e6c20e84fd151d02a68f481d723da2a3202cc059013201440278c872ade20f43b580c9218207dc592405981320054028804f00b213840544059809e0264028801500b202a605480c918fd02a6ab7883d0ed643040fb8b1c80b3026402888a500a2013c004820f2ade20f43b58073106e20940d4805903ae076406180c9234e26ec4db80a903ee2c5a054d56f10761e04107807b02be1e7c01c80e501650166ab7883d0ed620dc4128803041e06a405088ef2182) (ReplayFast.packedGroup 6 0xa92011c0c70bbe0194128825309ad0056007801507ca008c009802700c22b041bd8b56804f126c0494015802a008e1aa8022802b0054007802500261cec0138ac116ae33cca1580490079009e0028013002a008c00b802700622b5430f91931d62493412e830100223fea018c7cf06c62d62013c73b13c608040184015802e009401a802700ea01cc009873b061e22541c084df0fb600543b6818905ea2b0c11d8a5c80e701d4013832700e501d62598027801e009c2568ce2804f005c0078035004a2b0417a87690f821d9c868802710064a6c1d892171991009e560802718ca04cc11840738022238c0574035802e0294063800f16ae11e40118289004a12cc596803500261cec0398381112a4c2c2ac87d303f6137c03b90d10fee0624928876516b21f3c99c407386020c0cae28b08806b003c5ab8b2d0966008c00b835d084e2d6458489c70f6620fc921807c801f005c0128733006a008c045849b0a3220dc42190d10fba003caed801300e62cb470b89c7045e50e45844073814a0094399849b0a3220f43b580c701ba01dc09c807311fe240c41b90d1107621d440b80191686197caf08e1711260a842f185e5011201e412e868b0c520234303807507ae0f8c1f9408d8cbe122424583bb026e1d2203cc65f11fe240c01287330a3220ec40b91531052152c03a862b06ba2d6203ac79903ce1d4c09b848c801f00d401287330116126c28c883d0ed620dc868883b10ea205c00b831505ea2344466808d1566197c0989153245a20a4417944501ca181c2a5807900ea57842c88e170776079c3fb85e30196003a046c0fb006a005c01287330116126c28c883d0ed60bd45429409002620dc8688017287208bc70b8aa0811700d400b802501160c5425180fb281e50247eb883d00261dac17a83191509022e01a867b002e022c046942b2b8a238c01395bf1611023604580a5002e031c01a802510ba3f5c41b883d21a21dac06e82511c2e2cb2045c0a5006a1ccc00b802506022cb4045885d1b1620dc86888031c2e271c90b825516120ec4414929b1685022e01a8b2d002e029406380230e6619eca11808b01460d8c4778b5909ce02f456a408b806a005c0118733003247f42f380a5018e006401282a32aa21ecc1f6883f0a2e137c4a4407d86b62b5201ac08b00fa165400b85df0cf60094a5c93af0e1a128c0098347068a2b4497f8343032e002401a408b8b2a005c2ef802529721c342518a4680fb009400b85df0b2a13cca5c870d10b6128c00990d10b62005c052821d00e2177c01294b9093601f457f922b06aa2b7203ec31906aa001a037c1f70005007606081750dae126c03880a0802f005c1aa801c8077157c31b4025841e082c052401d801200745e0800900c61cc42ca8a6100322efc5dd80c9111a45cc0a980a309be0fb44a482ae803b002449a893914c2018c00b92d503ca2efc56d8387064208542978161027a0d045e1809b1771005e00e8009002e29841b08a54802f006401d8013055e009400b801d00de187c5ba401d802e0094157801d002600ec39c87cf14fe309c06481b701722bf2037d2b5239a57943ed84df0146201c2928948802f0094157801d074e004c01d8009177e29e461f820d06c22de492387db0fb21db44038861184243f49bc801700e2022a02ec011008a0cfa012c03b0026009453c8c3d0b2a0c449d38c20804b00ec03780250076004c331940915e1009600989fd000a2bec53e837b117e0cb424d802500b901be009800900de29f45e0836116fa561c1b18c4480df0abc25d801304220e9c01d8739062222540e684df0c523e5201dc013001230ec031803b1882576c3ed883f00de0abc1b08b7b0e7629ec10685190f9e516c24e8c431872027c61a406f80263104a048af88077004c61d873b14f6308c06481b715f207dc5bd87cf18860074157402585920d7a00bc5dd0ffd00461f38011053e166c00c83d9002e0dd41aa836300260d841f180d1004a00ec2938417053500ee05280d3167a561c566402585a2041c3bf401786ea004415483550026005c14f867b07b20f8c068826500120d84149803b285e02d40158acd161e181495e401780220a7c004867b07b2005c25c846508a214bc08880830562029c078842d2b8900461f18007001200641ec82db12d225e4008836100de0a6c5108025037a1002008c3e305b625e400380110b32166c00c867b07b20464167808d0c8a01f43bf408d801200ac149803b0c0218648a082ba80df0b3c1ec800907c6001c16d8a2106c225a4012840104f601f412b4025802219a41559471004a095a026cb2315ae2d6c29f8b14806b02940118ae715b601340b04027806a0c54013406d80c62b9c57585af15c101661f283e305aa0cfa028c3112ba100f603d81ee800700b4009800900c606541b28003007a0cb40fe87d910c201445758a2515c10146004804f0026018c0ca81fd0fb620fc454820511765024983849b0cae2b9493a8c00809f2bb40558a72807b000c00280090199000e016800900c6065400982030702000c02282e5093623542334003805a002403181950026080c1c087db107e084c08e8365000612ec27e83b90ada03e403880a3007a0a049488a6d037e145a001c02d00120b5c00183e5087e089a016c04f00a20c0407583e5005901460048127009e)) (q (ReplayFast.packedGroup 6 0x18c04881c10059000e00183d90b1a002403180130032023c035800d06020b5ca74804d083e00bc3eb87db0f4e20fc0058049001e006c0198015007e00840a78057230a4e9c0114021801201844c4832c80370f9c001400f80060f64006804d05ae00bc00480630026023c18094e90fae1e9c2c6867b00a254343048076801b000c00583e7000d002e1f18003808e0024001800700b6002c007831b015e41441f583a70019003e02d800900c6006403585490092004c030832d015e16540a691470bea011401d800f0411002e00480470006001c0248329063a02bc828800b00e603b429e84130bee220c01b81eb03c6069404440038012018c009805b003611642b48003007a022c043802b03f2165400b401b8012016c0238049000a00c4344801b000601d401d8017010e0f6c1e780212536407c034401b808e00148c095d9013a444c03783db000a02140188009011200dc040807f0306019c9b184490035011e1f2849b0012018c019805b008e0cfc18083290b2a020a023c00904ba01f403d80788043011cac3804a801b00340104003801a000a037c00d00dd01b6006806c809f00340274093801a04d2048c00d0721023e0068202811b0034297408b801a07b2031c00d00c502160068084811300342b74087801a0582041c00d08cd01f600686ec80f300341454075801a2152003c00d000d01ce00680d480d300344e54061801a2b9202fc00d14cd01760068bfc80ab00345364053801a3022025c00d181d011e0068be0808b00345754041801a2f4a01dc00d14e100e6006895c806b00344ac402d801a2fa2014c00d14c9008e0068be6803f00345e54017801a301a008ca69001b0d5400883e70019004600882db0022003400b83d90052107c02c80310066013401780490d0e55043f3885926520b3c01a4011801a005c008803b00260d8c1a48361001a005c00882dd056a007c0118030803f00340fa8017801a0f9c16a800d05ae0f6401482c9000301ac026802f007a00d40008032801b0d54006400f809a012400286b900662eb423c82ec801b003c0068017003e0164328800b88b2002a00fc00f0ca2005c006830108b20c74057905107d6016c3528054803700f402480351632013200bc00d002e016416a8120802f003400b800f0ca1005e22c82d705920f5c03a400f801a12fc00786b505b6003425f80290082003c7b6829f008a01fc04092d900b600f42a4801700ba03847b983db0099003e194800d8072003c006801b001e00e4180833f015e0b3c039401b8072003c00d800d80260034187943e8037003c01c8301002f02bc19f807305a2012a007c0390036003c01c83010052018408a833f02b6025421b400f80720c043288039001e0f940b1400f801e00e4014806b0602061c024807f0096016c01e8549015e03dc1b182d10cb200d42b380e31ee60132007c039005a0c0401484bb24ee05d4040804b075a190c00b801f00d20a4c029804700be0b441d980ff08ae003a01cc03105aa00e402d82d700ab00f4026802900d60a24017805500fa27cc1f28033002a01e203ec02f0d060b2415e405580aa0bcc164802b04ca021c01a403985ae00a40358413005e00ac16482d5007a00d401c80df081e00da03cc417006d01de164803480eb016c024803d006a00bc9af8032801b0a7400640178a0e005a039c29d02d1003e00791c6803f007c00b4047808e005a034c27f002d019614e818080c31b1400b405f91fa005a02ec8f1002d016e0078f4e80ab003c6be405384f2005a028c00f04c501360078f428093003c7a5403f801e097a01ec00f1e0d00de0078f4c806b003c79f4033801e3a3a018c00f1e8100be0078f528057003c7674027a0da005a010c05b00c5005601b82e70dba148c9e3400f80320084007833f07b20052010c2d500d615540048021001e009c1ec82d704721e8c88387e9005e014a013c009001e1d6c20982d700d6009c1ec83e30012008400793550a1a3f04772823d1bf9009e004800f1d8e01ac11687a30fd2009c015825b00a500be1f189f326aa1434a168fc080570024a7e402780d6103c015825b004d00ae0078eb9081e00ca013c3d900bd008601083d9059201a2011c30f06220132010c2c9002b00249aa838d001f003c00483db00e2010c12c83e703d1003e0178021045e00140bb817f06020054009800907b601c416b8361059227cc007802b0d06020a010c0150012018c002817702fa05fc180801300e20c6c194800302c206ac3eb87a70f8200bc031822f216201445fd9301179d00561ed800500e20c9400a8021007e3f941bc862c804309640214015800a0c9401f83db00e2282c0dd400f84c254dc1be93a10369003600a8017004a004c007830129d21f6c3e987d90eda4344430800d00aa0292006c017002a004c0078301003201ac0028009004208bc1198235015e00341ec82d70aee53bc0c584f907461f843a383bb26aa3a3c7a283d105aa0a5a010c0170026009400a800f060253a43e990d11c2e177c44989e30eea126c24f800d283e04fc12184971539003e0098015001e005c01080a5040e1f4c8688023004e385c5514027802e00540098021014a081c3ec8861061e010c39b8255217d008e0098021014a004c187805c8043005c00a85df004a031c011802129d2010c12a87d321a2) (q (ReplayFast.packedGroup 3 0xc941ab808702564b540028007009201c402183e700b61a240058016800b003402c800f000a004e1f1859500b5003e02c8003001a00240008357010e024c4808003001a0024192803128ae1c4410b92d5002e1654185805b003e01945044005800600240068001064a0d5c043834128ae1c4c96a8041002e533400e8265004d0006001800906b200040098327009d00060048003001a0d5c043834100320054007801b05ae0b2400282d50b2a00041ec805a80370234001800909360d041ab8087002a003c0498031062a01b200ac003064e004e3ac808c801f002400680350072010400b809b0089003600480628017) (ReplayFast.packedGroup 2 0x180090002001496a803b042e0154192805f02460ddc008849d09760122002c00d0012000402a80a5004a005401d84a30b5e00a2000c0090006000496a83250256085ca2b8711000a014c02580070092140c24e805c800f0034004800325aa0c9409580130095001600180090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30828 : (runProg 6 (evenMask 217) (s30828,get4 s30828 0) p30828).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H4 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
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
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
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
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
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
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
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
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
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
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h42 h82 h88 h90 h94 h100 h102 h104
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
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
  have good : Claims4 f s30828 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,(R (R Z7561 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R u15 Z760 15),(R (R Z4658 u42 42) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1923 u103 103),Z5410,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z2912,Z6416,Z2912,Z2912⟩⟩,⟨⟨(R u100 Z182 100),Z3873,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1071,(R Z4827 u72 72),Z1071,Z1071⟩,⟨Z2197,(R (R Z5728 u103 103) u112 112),Z2197,Z2197⟩,⟨Z3083,Z6726,Z3083,Z3083⟩⟩,⟨⟨Z459,(R Z4110 u120 120),Z459,Z459⟩,⟨Z1394,Z4980,Z1394,Z1394⟩,⟨(R Z2397 u112 112),(R (R Z5870 u112 112) u120 120),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3234 63),Z6981,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z612,(R Z4360 u120 120),Z612,Z612⟩,⟨(R Z1629 u30 30),(R Z5123 u112 112),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2632 113),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3434,(R (R Z7307 u24 24) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3730,Z7687,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4698 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1990,(R (R Z5484 u103 103) u112 112),Z1990,Z1990⟩,⟨(R u113 Z2955 113),Z6492,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z244,(R Z3980 u72 72),Z244,Z244⟩,⟨(R Z1150 u24 24),(R (R (R Z4880 u72 72) u103 103) u120 120),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2252,(R Z5744 u120 120),Z2252,Z2252⟩,⟨Z3111,(R (R Z6779 u24 24) u88 88),Z3111,Z3111⟩⟩,⟨⟨(R u90 Z499 90),(R Z4162 u42 42),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1427,(R Z5009 u120 120),Z1427,Z1427⟩,⟨(R u49 Z2515 49),Z5984,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3258 127),(R (R Z7092 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4482 u103 103),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5174 u42 42) u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2701 49),(R Z6223 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3493,(R (R Z7401 u24 24) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,Z7852,(R u1 Z44 1)⟩,⟨(R Z964 u84 84),(R Z4735 u72 72),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2122,(R Z5506 u120 120),Z2122,Z2122⟩,⟨(R u90 Z2998 90),Z6584,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z300,(R Z4026 u72 72),Z300,Z300⟩,⟨(R u90 Z1265 90),(R (R Z4901 u72 72) u120 120),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2291 u112 112),(R Z5826 u103 103),(R Z2291 u112 112),(R Z2291 u112 112)⟩,⟨(R u63 Z3136 63),Z6874,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4272,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u94 (R u90 Z1527 90) 94),(R Z5043 u112 112),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u113 Z2537 113),Z6052,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3297 127),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4526 u42 42),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u100 Z1800 100),Z5325,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2766,(R (R Z6294 u24 24) u88 88),Z2766,Z2766⟩,⟨Z3575,(R (R Z7491 u24 24) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4784 u72 72),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z2175,(R Z5648 u112 112),Z2175,Z2175⟩,⟨(R u63 Z3025 63),Z6675,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z406,Z4060,Z406,Z406⟩,⟨Z1343,(R Z4944 u103 103),Z1343,Z1343⟩,⟨Z2351,(R (R Z5849 u42 42) u112 112),Z2351,Z2351⟩,⟨(R Z3200 u30 30),(R (R Z6946 u24 24) u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z588,Z4312,Z588,Z588⟩,⟨(R u94 (R u90 Z1543 90) 94),Z5076,(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨(R u113 Z2570 113),Z6131,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3375,(R Z7233 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z742 79),Z4550,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1860 100),Z5371,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u63 Z2820 63),(R (R Z6372 u24 24) u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3632,(R (R Z7526 u24 24) u88 88),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3688,(R (R Z7565 u24 24) u88 88),(R u1 Z8 1)⟩,⟨(R u15 Z764 15),(R (R Z4664 u42 42) u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5414 u112 112),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u49 Z2921 49),Z6448,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3879,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1076,(R Z4838 u72 72),Z1076,Z1076⟩,⟨Z2210,(R Z5732 u42 42),Z2210,Z2210⟩,⟨Z3091,(R (R Z6734 u24 24) u88 88),Z3091,Z3091⟩⟩,⟨⟨(R Z481 u42 42),Z4116,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u20 Z1402 20),(R Z4988 u120 120),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5959,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3244 63),(R Z7040 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z616,Z4368,Z616,Z616⟩,⟨Z1659,Z5142,Z1659,Z1659⟩,⟨(R u113 Z2636 113),(R Z6187 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3452,(R (R Z7315 u24 24) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3737,Z7759,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4710 u112 112) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2002 u40 40),(R Z5488 u42 42),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2965,Z6540,Z2965,Z2965⟩⟩,⟨⟨Z258,(R Z3998 u72 72),Z258,Z258⟩,⟨Z1168,(R (R (R Z4885 u42 42) u72 72) u112 112),Z1168,Z1168⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z5748 u112 112),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3115,Z6792,Z3115,Z3115⟩⟩,⟨⟨(R u90 Z505 90),(R Z4174 u112 112),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1436 90),(R Z5030 u103 103),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2525 113),Z5996,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),Z7116,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z671,Z4496,Z671,Z671⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5179 u112 112),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u113 Z2727 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3517,(R (R Z7407 u24 24) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z969,(R Z4745 u72 72),Z969,Z969⟩,⟨Z2133,(R Z5601 u42 42),Z2133,Z2133⟩,⟨(R u90 Z3004 90),Z6595,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4034 u72 72) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z4910,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2304,(R (R Z5835 u103 103) u120 120),Z2304,Z2304⟩,⟨(R u127 Z3153 127),(R (R Z6887 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4290,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 (R u90 Z1531 90) 94),(R Z5047 u112 112),(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨(R u49 Z2542 49),Z6084,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3319,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u94 Z716 94),Z4533,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u100 Z1848 100),Z5346,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2778 u38 38),Z6348,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3591,(R (R Z7498 u24 24) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3842,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1027,(R Z4793 u72 72),Z1027,Z1027⟩,⟨Z2180,(R Z5656 u42 42),Z2180,Z2180⟩,⟨(R u127 Z3045 127),Z6684,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4076,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1364,(R Z4949 u120 120),Z1364,Z1364⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5853 u112 112),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u94 Z3210 94),(R (R Z6954 u24 24) u88 88),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z594,Z4328,Z594,Z594⟩,⟨(R u94 Z1550 94),Z5082,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R Z2593 u82 82),Z6147,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3394,(R Z7252 u82 82),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z746 79),(R Z4632 u103 103),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1864 100),(R Z5395 u103 103),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2829,(R (R Z6384 u24 24) u88 88),Z2829,Z2829⟩,⟨Z3639,(R (R Z7530 u24 24) u88 88),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3706,Z7588,(R u65 Z19 65)⟩,⟨(R u15 Z768 15),(R Z4678 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5436 u42 42),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u49 Z2930 49),Z6464,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3883,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1095,(R Z4853 u72 72),Z1095,Z1095⟩,⟨Z2236,(R Z5736 u42 42),Z2236,Z2236⟩,⟨Z3096,(R Z6751 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4130,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u20 Z1412 20),Z4996,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R Z2475 u40 40),(R Z5964 u82 82),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3249 127),(R (R Z7054 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4446,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5146,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u20 Z2656 20),(R Z6200 u82 82),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3458,(R (R Z7319 u24 24) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3745,Z7767,(R u1 Z36 1)⟩,⟨(R u20 Z922 20),(R Z4716 u112 112),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z2107 u42 42),(R Z5493 u42 42),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z2988 u26 26) u42 42),Z6555,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4005 u72 72),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1179 u88 88),(R (R Z4890 u72 72) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2272,Z5752,Z2272,Z2272⟩,⟨Z3119,(R (R Z6801 u24 24) u88 88),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z517 15),Z4184,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1470 u30 30),(R Z5035 u103 103),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2529 113),Z6008,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3269 63),(R Z7183 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z692 u30 30),Z4508,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1765,(R Z5188 u112 112),Z1765,Z1765⟩,⟨(R u113 Z2738 113),Z6256,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3536,Z7411,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3813,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u20 Z978 20),(R Z4750 u72 72),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2165,(R (R Z5634 u42 42) u112 112),Z2165,Z2165⟩,⟨Z3008,Z6612,Z3008,Z3008⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4039 u72 72) u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z4916,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2327,(R Z5841 u42 42),Z2327,Z2327⟩,⟨Z3175,(R Z6904 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z567,(R Z4301 u120 120),Z567,Z567⟩,⟨(R u94 Z1535 94),(R (R Z5051 u112 112) u120 120),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u49 Z2546 49),(R Z6104 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3324,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z727 15),(R Z4538 u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1852 100),(R Z5360 u120 120),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u102 Z2798 102),(R (R Z6356 u24 24) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3613,(R (R Z7503 u24 24) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,⟨Z1046,(R Z4797 u72 72),Z1046,Z1046⟩,⟨Z2185,Z5661,Z2185,Z2185⟩,⟨(R u127 Z3056 127),Z6703,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4092 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1376,(R Z4958 u103 103),Z1376,Z1376⟩,⟨Z2380,(R Z5859 u112 112),Z2380,Z2380⟩,⟨(R u94 Z3216 94),(R (R Z6958 u24 24) u88 88),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z602,(R Z4344 u42 42),Z602,Z602⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5086,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),Z6159,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3412,(R Z7267 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4640 u103 103) u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1886,(R (R Z5400 u42 42) u120 120),Z1886,Z1886⟩,⟨Z2860,(R (R Z6392 u24 24) u88 88),Z2860,Z2860⟩,⟨Z3645,(R (R Z7543 u24 24) u88 88),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,Z7651,(R u65 Z23 65)⟩,⟨(R (R Z810 u72 72) u112 112),Z4686,(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5460 u112 112),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u113 Z2946 113),Z6483,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3902,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u94 Z1122 94),(R Z4857 u72 72),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2241,(R Z5740 u120 120),Z2241,Z2241⟩,⟨Z3106,(R Z6762 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u90 Z495 90),Z4146,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1421 90),(R Z5005 u42 42),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2479 u40 40),(R (R Z5976 u24 24) u88 88),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3253 127),(R (R Z7083 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4464,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5169 u103 103) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2681 100),(R Z6215 u82 82),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3465,Z7342,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,Z7789,(R u1 Z40 1)⟩,⟨(R u20 Z926 20),(R Z4726 u120 120),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2112,(R Z5500 u120 120),Z2112,Z2112⟩,⟨Z2992,Z6568,Z2992,Z2992⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4018 u72 72) u103 103),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1259 u26 26),(R Z4896 u72 72),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u100 Z2282 100),(R (R (R Z5820 u42 42) u103 103) u120 120),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3123,(R (R Z6805 u24 24) u88 88),Z3123,Z3123⟩⟩,⟨⟨(R u15 Z530 15),Z4255,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u94 Z1481 94),(R (R Z5039 u42 42) u120 120),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2533 113),Z6024,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3273 63),(R Z7192 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z702,(R Z4522 u103 103),Z702,Z702⟩,⟨(R Z1787 u36 36),Z5315,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2750,Z6276,Z2750,Z2750⟩,⟨Z3559,Z7433,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z985 20),(R (R Z4761 u42 42) u72 72),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2169,(R Z5640 u120 120),Z2169,Z2169⟩,⟨Z3012,Z6628,Z3012,Z3012⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4046 u72 72),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u90 Z1330 90),Z4920,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2344,(R Z5845 u42 42),Z2344,Z2344⟩,⟨Z3188,(R Z6916 u82 82),Z3188,Z3188⟩⟩,⟨⟨Z581,Z4305,Z581,Z581⟩,⟨(R u94 (R u90 Z1539 90) 94),(R Z5055 u120 120),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u49 Z2550 49),Z6118,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3328,(R Z7218 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z735 15),(R Z4543 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5367,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u63 Z2808 63),(R (R Z6367 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3617,(R (R Z7508 u24 24) u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3863,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1052,(R (R Z4809 u72 72) u112 112),Z1052,Z1052⟩,⟨Z2189,Z5696,Z2189,Z2189⟩,⟨(R u127 Z3063 127),(R (R Z6717 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4104,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1389,(R Z4963 u120 120),Z1389,Z1389⟩,⟨Z2384,(R Z5864 u112 112),Z2384,Z2384⟩,⟨(R u94 Z3222 94),Z6966,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z606,Z4352,Z606,Z606⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5098 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2621 113),(R Z6172 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3418,(R Z7290 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z755 79),(R Z4652 u42 42),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1894 u38 38),(R Z5405 u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6399 u24 24) u88 88),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3661,(R (R Z7557 u24 24) u88 88),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3680,(R (R Z7562 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u15 Z761 15),(R (R Z4659 u42 42) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5411,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u49 Z2914 49),Z6428,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3874,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1072,(R (R Z4834 u72 72) u112 112),Z1072,Z1072⟩,⟨Z2198,(R (R Z5729 u103 103) u120 120),Z2198,Z2198⟩,⟨Z3085,Z6730,Z3085,Z3085⟩⟩,⟨⟨Z460,(R Z4111 u120 120),Z460,Z460⟩,⟨(R u20 Z1399 20),(R Z4984 u42 42),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2401,(R Z5871 u112 112),Z2401,Z2401⟩,⟨(R u63 Z3235 63),Z6996,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z613,Z4362,Z613,Z613⟩,⟨(R (R Z1630 u24 24) u30 30),Z5125,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2633 113),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3436,(R (R Z7308 u24 24) u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3732,Z7736,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4700 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1998 u40 40),(R (R Z5485 u103 103) u120 120),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2956 113),Z6535,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z247,(R Z3986 u72 72),Z247,Z247⟩,⟨(R Z1153 u24 24),(R (R Z4881 u72 72) u103 103),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2261,Z5745,Z2261,Z2261⟩,⟨Z3112,Z6780,Z3112,Z3112⟩⟩,⟨⟨(R u90 Z501 90),(R Z4164 u42 42),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1430,Z5010,Z1430,Z1430⟩,⟨(R u49 Z2518 49),Z5991,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3259 127),(R (R Z7093 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4484 u103 103),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5175 u42 42) u120 120),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2706 49),(R Z6227 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3495,(R (R Z7402 u24 24) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3764,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z965 u84 84),(R Z4738 u72 72),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2125,(R Z5507 u120 120),Z2125,Z2125⟩,⟨(R u90 Z3001 90),Z6587,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4028 u72 72),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u90 Z1267 90),(R (R Z4902 u72 72) u120 120),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2295,(R (R Z5828 u103 103) u112 112),Z2295,Z2295⟩,⟨(R u63 Z3140 63),Z6876,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4282 u103 103),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u94 Z1528 94),(R Z5044 u120 120),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u113 Z2538 113),Z6063,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R (R Z3316 u112 112) u120 120),(R (R (R Z7205 u24 24) u82 82) u88 88),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R u94 Z713 94),(R Z4528 u42 42),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1817 u103 103),Z5326,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2768,(R (R Z6296 u24 24) u88 88),Z2768,Z2768⟩,⟨Z3578,(R (R Z7495 u24 24) u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u20 Z996 20) u24 24),(R Z4788 u72 72),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z2177,(R Z5649 u112 112),Z2177,Z2177⟩,⟨(R u63 Z3030 63),Z6677,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4062,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1344,(R Z4945 u42 42),Z1344,Z1344⟩,⟨Z2352,(R (R Z5850 u42 42) u120 120),Z2352,Z2352⟩,⟨(R Z3201 u30 30),(R (R Z6947 u24 24) u88 88),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z590,Z4318,Z590,Z590⟩,⟨(R u94 (R u90 Z1544 90) 94),Z5077,(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨(R u113 Z2572 113),Z6132,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3378,(R Z7236 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z743 79),Z4552,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u100 Z1861 100) 104),Z5372,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u63 Z2821 63),(R (R Z6380 u24 24) u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3633,(R (R Z7527 u24 24) u88 88),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3697,(R (R Z7566 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R u15 Z765 15),(R Z4668 u42 42),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1955 102),(R Z5415 u120 120),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2926 49),Z6456,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3880,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1082,(R (R Z4845 u72 72) u112 112),Z1082,Z1082⟩,⟨Z2212,(R Z5733 u42 42),Z2212,Z2212⟩,⟨Z3092,Z6738,Z3092,Z3092⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4120,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u20 Z1403 20),Z4989,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5960,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3245 63),(R Z7041 u82 82),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z617,Z4426,Z617,Z617⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5143,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2645,(R Z6188 u82 82),Z2645,Z2645⟩,⟨Z3454,(R (R Z7316 u24 24) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,Z7760,(R u65 Z32 65)⟩,⟨(R u20 Z877 20),(R (R Z4712 u112 112) u120 120),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z2083,(R (R Z5490 u42 42) u112 112),Z2083,Z2083⟩,⟨Z2966,Z6548,Z2966,Z2966⟩⟩,⟨⟨Z261,(R Z4000 u72 72),Z261,Z261⟩,⟨Z1174,(R (R (R Z4886 u42 42) u72 72) u120 120),Z1174,Z1174⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z5749 u112 112),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3116,(R (R Z6793 u24 24) u88 88),Z3116,Z3116⟩⟩,⟨⟨Z507,(R Z4176 u112 112),Z507,Z507⟩,⟨Z1439,(R (R Z5032 u103 103) u112 112),Z1439,Z1439⟩,⟨(R u113 Z2526 113),Z5999,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),Z7134,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z676,(R Z4498 u112 112),Z676,Z676⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5181,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u113 Z2731 113),(R (R Z6240 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3522,(R (R Z7408 u24 24) u88 88),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3774,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z972 20),(R (R Z4747 u72 72) u112 112),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2134,(R Z5604 u112 112),Z2134,Z2134⟩,⟨Z3005,Z6600,Z3005,Z3005⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4036 u72 72) u112 112),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u90 Z1317 90),(R Z4913 u103 103),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2315,(R Z5838 u42 42),Z2315,Z2315⟩,⟨(R u127 Z3162 127),Z6889,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4292,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 (R u90 Z1532 90) 94),(R Z5048 u120 120),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u49 Z2543 49),Z6087,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,(R (R (R Z7210 u24 24) u82 82) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u94 Z717 94),Z4534,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5348 u112 112),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u102 Z2787 102),(R (R Z6350 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3593,(R (R Z7499 u24 24) u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3843,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1031,(R Z4794 u72 72),Z1031,Z1031⟩,⟨Z2181,Z5658,Z2181,Z2181⟩,⟨(R u127 Z3049 127),Z6688,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4077,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1366,Z4950,Z1366,Z1366⟩,⟨(R (R Z2370 u38 38) u42 42),Z5855,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u94 Z3212 94),(R (R Z6955 u24 24) u88 88),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z595,(R Z4338 u103 103),Z595,Z595⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5083,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2594,Z6151,Z2594,Z2594⟩,⟨Z3395,(R Z7254 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4634 u103 103) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1868 100),(R Z5397 u42 42),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u127 Z2847 127),(R (R Z6388 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3641,(R (R Z7536 u24 24) u88 88),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,Z7591,(R u65 Z20 65)⟩,⟨(R u79 Z785 79),(R Z4680 u112 112),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5447 u42 42),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u49 Z2932 49),Z6472,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3885,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u94 Z1110 94),(R Z4854 u72 72),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2237,(R Z5737 u42 42),Z2237,Z2237⟩,⟨Z3099,(R Z6752 u82 82),Z3099,Z3099⟩⟩,⟨⟨Z486,Z4132,Z486,Z486⟩,⟨Z1413,(R Z4998 u112 112),Z1413,Z1413⟩,⟨(R Z2476 u40 40),Z5968,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3250 127),(R (R Z7068 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4456 u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5147,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u20 Z2660 20),(R Z6203 u82 82),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3460,Z7331,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3746,Z7768,(R u1 Z37 1)⟩,⟨(R u20 Z923 20),(R Z4718 u112 112),(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R Z2108 u42 42),(R Z5495 u112 112),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6559,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4006 u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1180 u88 88),(R (R Z4891 u72 72) u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u100 Z2276 100),(R (R Z5817 u42 42) u103 103),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3120,(R (R Z6802 u24 24) u88 88),Z3120,Z3120⟩⟩,⟨⟨(R u15 Z518 15),Z4188,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1471 u30 30),(R Z5036 u42 42),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2530 113),Z6012,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3270 63),(R Z7186 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z693,Z4510,Z693,Z693⟩,⟨Z1782,(R Z5189 u112 112),Z1782,Z1782⟩,⟨(R u113 Z2739 113),Z6260,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3542,Z7424,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z88,Z3814,Z88,Z88⟩,⟨(R u20 Z979 20),(R Z4752 u72 72),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2166,(R Z5636 u42 42),Z2166,Z2166⟩,⟨(R u90 Z3009 90),Z6615,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4040 u72 72) u120 120),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1324 90),(R Z4917 u112 112),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2339,(R Z5842 u42 42),Z2339,Z2339⟩,⟨Z3177,(R Z6905 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z569,(R Z4302 u120 120),Z569,Z569⟩,⟨(R u94 Z1536 94),(R Z5052 u112 112),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2547 49),Z6108,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3325,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z728 15),(R Z4540 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1853 100),Z5361,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u102 Z2799 102),(R (R Z6362 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3614,(R (R Z7504 u24 24) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3858,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1048,(R Z4798 u72 72),Z1048,Z1048⟩,⟨Z2186,(R (R Z5689 u42 42) u112 112),Z2186,Z2186⟩,⟨(R u127 Z3057 127),Z6712,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4096 u42 42),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1381,(R Z4959 u42 42),Z1381,Z1381⟩,⟨Z2381,(R Z5860 u120 120),Z2381,Z2381⟩,⟨(R u94 Z3218 94),Z6959,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z603,Z4346,Z603,Z603⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5087,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2598 49),Z6163,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3413,(R Z7278 u82 82),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z751 79),(R Z4644 u103 103),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1891,(R Z5401 u42 42),Z1891,Z1891⟩,⟨Z2870,(R (R Z6394 u24 24) u88 88),Z2870,Z2870⟩,⟨Z3647,(R (R Z7545 u24 24) u88 88),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3725,Z7656,(R u65 Z24 65)⟩,⟨Z811,Z4688,Z811,Z811⟩,⟨(R u102 Z1969 102),Z5462,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2947 113),Z6486,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3954,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4858 u72 72),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2242,Z5741,Z2242,Z2242⟩,⟨Z3107,(R Z6763 u82 82),Z3107,Z3107⟩⟩,⟨⟨Z496,Z4148,Z496,Z496⟩,⟨(R u90 Z1423 90),Z5006,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u49 Z2509 49),Z5979,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3254 127),(R (R Z7085 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4468,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1712,(R Z5170 u103 103),Z1712,Z1712⟩,⟨(R u100 Z2687 100),(R Z6216 u82 82),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3467,Z7389,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3760,Z7809,(R u1 Z41 1)⟩,⟨Z937,(R Z4728 u120 120),Z937,Z937⟩,⟨Z2115,(R (R Z5503 u112 112) u120 120),Z2115,Z2115⟩,⟨Z2994,Z6571,Z2994,Z2994⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4020 u72 72) u103 103),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1260 u26 26),(R (R (R Z4898 u72 72) u112 112) u120 120),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u100 Z2283 100),(R (R Z5821 u42 42) u103 103),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3124,Z6816,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z531 15),Z4256,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 Z1482 94),(R Z5040 u42 42),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2534 113),Z6028,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3274 63),(R Z7196 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4523 u103 103),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z1788 u36 36),(R Z5319 u103 103),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2753,Z6280,Z2753,Z2753⟩,⟨Z3560,Z7448,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3826,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z986 20),(R (R Z4764 u72 72) u112 112),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2171,Z5641,Z2171,Z2171⟩,⟨Z3018,Z6656,Z3018,Z3018⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4048 u72 72),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z4937,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2345,(R Z5846 u42 42),Z2345,Z2345⟩,⟨Z3189,(R (R Z6918 u24 24) u88 88),Z3189,Z3189⟩⟩,⟨⟨Z585,Z4306,Z585,Z585⟩,⟨(R u94 Z1540 94),Z5056,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u49 Z2551 49),Z6119,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3352,(R Z7221 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z738 15),(R Z4544 u120 120),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5368,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u63 Z2811 63),(R (R Z6368 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3618,(R (R Z7509 u24 24) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3864,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1053,(R (R Z4810 u72 72) u120 120),Z1053,Z1053⟩,⟨Z2191,(R (R Z5725 u42 42) u103 103),Z2191,Z2191⟩,⟨Z3071,Z6718,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z450 65),(R Z4106 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1390,Z4964,Z1390,Z1390⟩,⟨(R u102 Z2391 102),(R Z5867 u120 120),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u94 Z3223 94),Z6972,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z607,(R Z4354 u112 112),Z607,Z607⟩,⟨Z1606,(R Z5099 u120 120),Z1606,Z1606⟩,⟨(R u113 Z2622 113),(R Z6176 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3420,(R Z7291 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z757 79),(R Z4654 u42 42),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1896 u38 38),Z5406,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6400 u24 24) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3663,(R (R Z7558 u24 24) u88 88),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3684,(R (R Z7563 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z762 15),(R (R Z4660 u42 42) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z5412 u112 112) u120 120),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u49 Z2917 49),Z6432,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z194,Z3875,Z194,Z194⟩,⟨Z1074,(R (R Z4835 u72 72) u120 120),Z1074,Z1074⟩,⟨Z2199,(R Z5730 u103 103),Z2199,Z2199⟩,⟨Z3086,(R Z6731 u82 82),Z3086,Z3086⟩⟩,⟨⟨Z470,(R Z4112 u120 120),Z470,Z470⟩,⟨Z1400,Z4985,Z1400,Z1400⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5886 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3238 63),Z7004,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z614,Z4364,Z614,Z614⟩,⟨(R u94 Z1645 94),(R Z5140 u103 103),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2634 113),(R Z6184 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3437,(R (R Z7310 u24 24) u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,Z7743,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4704,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1999 u40 40),(R Z5486 u103 103),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2958 113),Z6536,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z249,(R Z3988 u72 72),Z249,Z249⟩,⟨(R Z1154 u24 24),(R (R Z4883 u42 42) u72 72),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2263 u36 36) u42 42),Z5746,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3113,Z6781,Z3113,Z3113⟩⟩,⟨⟨Z503,Z4168,Z503,Z503⟩,⟨(R u90 Z1432 90),Z5011,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u49 Z2522 49),Z5992,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3261 127),(R (R Z7094 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4488 u42 42),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5176 u42 42),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2707 49),(R Z6228 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3496,(R (R Z7405 u24 24) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3765,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z966 u84 84),(R Z4740 u72 72),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2130,Z5508,Z2130,Z2130⟩,⟨Z3002,Z6588,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z305 15),(R Z4030 u72 72),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1277,Z4905,Z1277,Z1277⟩,⟨Z2300,(R (R (R Z5832 u103 103) u112 112) u120 120),Z2300,Z2300⟩,⟨(R u127 Z3151 127),Z6883,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4284 u103 103),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 Z1529 94),Z5045,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2540 113),Z6071,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3317,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u94 Z714 94),Z4530,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5341,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R Z2774 u38 38),Z6332,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3587,(R (R Z7496 u24 24) u88 88),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3831,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1023,(R (R Z4791 u72 72) u103 103),Z1023,Z1023⟩,⟨Z2178,(R Z5650 u120 120),Z2178,Z2178⟩,⟨(R u63 Z3036 63),Z6679,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4070,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1355,Z4946,Z1355,Z1355⟩,⟨Z2358,(R (R Z5851 u42 42) u120 120),Z2358,Z2358⟩,⟨(R Z3203 u30 30),(R (R Z6949 u24 24) u88 88),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z591,Z4322,Z591,Z591⟩,⟨(R u94 (R u90 Z1545 90) 94),(R Z5080 u103 103),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u113 Z2573 113),Z6135,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3380,(R Z7237 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4624 u42 42) u103 103),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R (R Z5390 u42 42) u103 103),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u63 Z2824 63),(R (R Z6382 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3635,(R (R Z7528 u24 24) u88 88),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3701,Z7569,(R u1 Z12 1)⟩,⟨(R u15 Z766 15),(R Z4672 u42 42),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1956 102),(R Z5416 u120 120),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2927 49),Z6459,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3881,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1083,(R (R Z4851 u72 72) u103 103),Z1083,Z1083⟩,⟨Z2214,(R (R Z5734 u42 42) u112 112),Z2214,Z2214⟩,⟨Z3093,Z6746,Z3093,Z3093⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4126,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1404,Z4991,Z1404,Z1404⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5962 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3247 63),(R Z7043 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z618,Z4428,Z618,Z618⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5144 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2647,(R Z6196 u82 82),Z2647,Z2647⟩,⟨Z3455,(R (R Z7317 u24 24) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,Z7761,(R u65 Z34 65)⟩,⟨(R Z889 u26 26),(R Z4713 u112 112),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2099,(R (R Z5491 u42 42) u120 120),Z2099,Z2099⟩,⟨Z2976,Z6549,Z2976,Z2976⟩⟩,⟨⟨Z264,(R Z4002 u72 72),Z264,Z264⟩,⟨(R Z1176 u88 88),(R (R Z4887 u42 42) u72 72),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u100 Z2270 100),(R Z5750 u120 120),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3117,(R (R Z6794 u24 24) u88 88),Z3117,Z3117⟩⟩,⟨⟨Z512,(R Z4178 u120 120),Z512,Z512⟩,⟨(R Z1445 u84 84),(R (R Z5033 u103 103) u120 120),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2527 113),Z6000,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3267 63),Z7165,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z680,(R Z4500 u112 112),Z680,Z680⟩,⟨(R u102 Z1755 102),Z5185,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2732 113),Z6244,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3524,(R (R Z7409 u24 24) u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z973 20),(R (R Z4748 u72 72) u120 120),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2135,(R Z5605 u120 120),Z2135,Z2135⟩,⟨(R u90 Z3006 90),Z6608,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4037 u72 72) u120 120),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1318 90),(R Z4914 u42 42),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2318,(R (R Z5839 u42 42) u112 112),Z2318,Z2318⟩,⟨(R u127 Z3164 127),Z6896,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4298 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5049,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u49 Z2544 49),Z6095,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3321,(R (R (R Z7211 u24 24) u82 82) u88 88),Z3321,Z3321⟩⟩,⟨⟨Z719,Z4535,Z719,Z719⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5349 u120 120),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u102 Z2789 102),(R (R Z6352 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3595,(R (R Z7500 u24 24) u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3847,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1032,(R (R Z4795 u72 72) u112 112),Z1032,Z1032⟩,⟨Z2183,(R Z5659 u112 112),Z2183,Z2183⟩,⟨(R u127 Z3050 127),Z6691,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4078,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,Z4951,Z1369,Z1369⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z5857 u112 112) u120 120),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u94 Z3213 94),(R (R Z6956 u24 24) u88 88),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z599,(R Z4340 u103 103),Z599,Z599⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5084 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2595 49),Z6152,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3397,(R Z7255 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4636 u103 103) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,(R Z5398 u42 42),Z1871,Z1871⟩,⟨(R u127 Z2850 127),(R (R Z6390 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3642,(R (R Z7537 u24 24) u88 88),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,Z7604,(R u65 Z21 65)⟩,⟨(R u79 Z787 79),(R Z4682 u120 120),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5456 u103 103),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u113 Z2940 113),Z6474,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3886,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u94 Z1111 94),(R (R Z4855 u72 72) u112 112),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2238,Z5738,Z2238,Z2238⟩,⟨Z3101,(R Z6754 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u90 Z488 90),Z4140,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u20 Z1414 20),Z5000,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2477,(R (R Z5974 u24 24) u88 88),Z2477,Z2477⟩,⟨(R u127 Z3251 127),Z7070,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4458 u120 120),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5165 u42 42) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u20 Z2665 20),(R Z6204 u82 82),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3462,Z7338,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,Z7771,(R u1 Z38 1)⟩,⟨(R u20 Z924 20),(R Z4720 u112 112),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z2109,(R Z5496 u120 120),Z2109,Z2109⟩,⟨(R (R Z2990 u26 26) u42 42),Z6563,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4007 u72 72),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1235,(R Z4892 u72 72),Z1235,Z1235⟩,⟨(R u100 Z2277 100),(R (R Z5818 u42 42) u103 103),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3121,(R (R Z6803 u24 24) u88 88),Z3121,Z3121⟩⟩,⟨⟨(R u15 Z519 15),Z4253,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 Z1478 94),(R Z5037 u42 42),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2531 113),Z6019,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3271 63),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z694 u30 30),Z4512,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1785,(R Z5190 u120 120),Z1785,Z1785⟩,⟨(R u113 Z2744 113),Z6264,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3543,Z7429,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3817,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z980 20),(R Z4753 u72 72),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2167,(R Z5637 u42 42),Z2167,Z2167⟩,⟨(R u90 Z3010 90),Z6619,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4042 u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z4918 u120 120),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2342,(R (R Z5843 u42 42) u112 112),Z2342,Z2342⟩,⟨Z3182,(R Z6907 u82 82),Z3182,Z3182⟩⟩,⟨⟨Z579,(R Z4303 u120 120),Z579,Z579⟩,⟨(R u94 (R u90 Z1537 90) 94),(R Z5053 u112 112),(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,⟨(R u49 Z2548 49),(R (R Z6114 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3326,(R Z7215 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z731 15),(R Z4541 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1854 100),(R Z5365 u103 103),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2801 u120 120),(R (R Z6363 u24 24) u88 88),(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3615,(R (R Z7506 u24 24) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3860,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨Z1049,(R Z4802 u72 72),Z1049,Z1049⟩,⟨Z2187,(R (R Z5690 u42 42) u120 120),Z2187,Z2187⟩,⟨(R u127 Z3061 127),Z6713,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4098,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1382,Z4960,Z1382,Z1382⟩,⟨(R u102 Z2382 102),Z5862,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u94 Z3219 94),Z6962,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z604,Z4348,Z604,Z604⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5094 u103 103),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2606 49),Z6164,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3415,(R Z7283 u82 82),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z752 79),(R Z4646 u103 103),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1892 u38 38),(R Z5402 u42 42),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2880 u40 40),(R (R Z6396 u24 24) u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3649,(R (R Z7552 u24 24) u88 88),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3726,Z7674,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4692,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1975 102),Z5463,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2952 113),Z6487,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3976 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1129,(R (R Z4877 u72 72) u103 103),Z1129,Z1129⟩,⟨Z2248,Z5742,Z2248,Z2248⟩,⟨Z3108,(R (R Z6765 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u90 Z497 90),(R Z4158 u103 103),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1424 90),Z5007,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2510 49),Z5980,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3255 127),(R (R Z7090 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4470,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5172 u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R (R Z2695 u84 84) u120 120),(R Z6219 u82 82),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,⟨Z3488,(R (R Z7398 u24 24) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3761,Z7834,(R u1 Z42 1)⟩,⟨Z960,Z4732,Z960,Z960⟩,⟨Z2116,(R Z5504 u112 112),Z2116,Z2116⟩,⟨(R u90 Z2995 90),Z6572,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4022 u42 42) u72 72),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u90 Z1262 90),(R (R Z4899 u72 72) u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2284,(R (R Z5822 u42 42) u103 103),Z2284,Z2284⟩,⟨(R u63 Z3127 63),Z6827,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4264,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1490,(R Z5041 u42 42),Z1490,Z1490⟩,⟨(R u113 Z2535 113),(R (R Z6046 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3291 127),(R Z7197 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4524 u103 103),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z1789 u36 36),(R Z5320 u42 42),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2755,Z6288,Z2755,Z2755⟩,⟨Z3561,Z7450,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3827,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z990 20),(R (R Z4765 u72 72) u120 120),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2172,Z5645,Z2172,Z2172⟩,⟨(R u63 Z3023 63),Z6668,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4052,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z4939,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2347,(R (R (R Z5847 u42 42) u112 112) u120 120),Z2347,Z2347⟩,⟨Z3194,(R (R Z6932 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨Z586,Z4307,Z586,Z586⟩,⟨(R u94 Z1541 94),Z5073,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u113 Z2568 113),Z6122,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3359,(R Z7226 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z739 15),Z4546,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u100 Z1858 100),(R Z5369 u112 112),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u63 Z2814 63),(R (R Z6370 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3619,(R (R Z7510 u24 24) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3866,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1065,(R Z4811 u72 72),Z1065,Z1065⟩,⟨Z2192,(R Z5726 u103 103),Z2192,Z2192⟩,⟨Z3074,Z6719,Z3074,Z3074⟩⟩,⟨⟨(R u65 Z452 65),(R Z4108 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1392,Z4965,Z1392,Z1392⟩,⟨(R u102 Z2392 102),Z5868,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3224,Z6977,Z3224,Z3224⟩⟩,⟨⟨Z608,(R Z4356 u112 112),Z608,Z608⟩,⟨(R (R Z1627 u24 24) u30 30),Z5100,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2623 113),(R (R (R Z6177 u24 24) u82 82) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3432,(R Z7292 u82 82),Z3432,Z3432⟩⟩,⟨⟨Z758,(R Z4656 u42 42),Z758,Z758⟩,⟨(R u102 Z1905 102),Z5407,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6402,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3665,(R (R Z7559 u24 24) u88 88),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3686,(R (R Z7564 u24 24) u88 88),(R u1 Z6 1)⟩,⟨(R u15 Z763 15),(R (R Z4662 u42 42) u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5413 u112 112),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u49 Z2920 49),Z6444,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3878,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1075,(R Z4836 u72 72),Z1075,Z1075⟩,⟨Z2205,(R Z5731 u103 103),Z2205,Z2205⟩,⟨Z3087,Z6733,Z3087,Z3087⟩⟩,⟨⟨(R Z480 u26 26),Z4114,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1401,(R Z4987 u112 112),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5934,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3241 63),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z615,Z4366,Z615,Z615⟩,⟨(R Z1657 u88 88),(R Z5141 u42 42),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2635 113),(R Z6186 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3451,(R (R Z7311 u24 24) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,Z7745,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4708,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2001 u40 40),(R Z5487 u103 103),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2961,Z6539,Z2961,Z2961⟩⟩,⟨⟨Z250,(R Z3990 u72 72),Z250,Z250⟩,⟨Z1167,(R (R Z4884 u42 42) u72 72),Z1167,Z1167⟩,⟨(R (R Z2264 u36 36) u42 42),(R (R Z5747 u112 112) u120 120),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3114,Z6783,Z3114,Z3114⟩⟩,⟨⟨(R u90 Z504 90),Z4172,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1433 90),(R (R Z5029 u42 42) u103 103),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2524 49),Z5995,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3263 127),Z7102,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z669,Z4492,Z669,Z669⟩,⟨(R u102 (R u100 Z1749 100) 102),(R Z5177 u42 42),(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨(R u49 Z2719 49),(R Z6232 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3510,(R (R Z7406 u24 24) u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3771,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z967 u84 84),(R (R Z4744 u42 42) u72 72),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2131,(R Z5591 u42 42),Z2131,Z2131⟩,⟨Z3003,Z6591,Z3003,Z3003⟩⟩,⟨⟨(R u15 Z308 15),(R Z4032 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1287,Z4908,Z1287,Z1287⟩,⟨Z2303,(R (R Z5833 u103 103) u112 112),Z2303,Z2303⟩,⟨(R u127 Z3152 127),(R Z6884 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4288 u42 42),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 Z1530 94),Z5046,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2541,Z6080,Z2541,Z2541⟩,⟨Z3318,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3318,Z3318⟩⟩,⟨⟨Z715,Z4532,Z715,Z715⟩,⟨(R u100 Z1847 100),(R Z5345 u42 42),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2776 u38 38),Z6344,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3589,(R (R Z7497 u24 24) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3832,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1025,(R (R Z4792 u42 42) u72 72),Z1025,Z1025⟩,⟨Z2179,(R Z5655 u103 103),Z2179,Z2179⟩,⟨(R u63 Z3037 63),Z6683,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4072,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1361,(R Z4948 u112 112),Z1361,Z1361⟩,⟨Z2364,(R Z5852 u42 42),Z2364,Z2364⟩,⟨Z3208,(R (R Z6953 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z593,Z4326,Z593,Z593⟩,⟨(R u94 Z1546 94),(R Z5081 u42 42),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u113 Z2575 113),Z6136,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3392,(R Z7249 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z745 79),(R Z4628 u103 103),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z5393 u103 103) u112 112),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u63 Z2826 63),(R (R Z6383 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3637,(R (R Z7529 u24 24) u88 88),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3703,Z7576,(R u1 Z18 1)⟩,⟨(R u15 Z767 15),Z4676,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5417,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u49 Z2929 49),Z6460,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3882,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1086,(R (R Z4852 u42 42) u72 72),Z1086,Z1086⟩,⟨Z2217,(R (R Z5735 u42 42) u120 120),Z2217,Z2217⟩,⟨Z3094,(R (R (R Z6750 u24 24) u82 82) u88 88),Z3094,Z3094⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4128,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u20 Z1411 20),(R Z4995 u42 42),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5963 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),(R Z7048 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4444 u42 42),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5145 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u20 Z2654 20),(R Z6199 u82 82),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3456,(R (R Z7318 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3742,Z7766,Z35⟩,⟨Z917,(R Z4714 u112 112),Z917,Z917⟩,⟨(R Z2104 u42 42),(R Z5492 u42 42),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2986 u42 42),Z6552,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4004 u72 72),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1177 u88 88),(R (R Z4888 u42 42) u72 72),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2271,(R Z5751 u120 120),Z2271,Z2271⟩,⟨Z3118,(R (R Z6796 u24 24) u88 88),Z3118,Z3118⟩⟩,⟨⟨(R u15 Z513 15),(R Z4180 u120 120),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1447,(R Z5034 u103 103),Z1447,Z1447⟩,⟨(R u113 Z2528 113),Z6007,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3268 63),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z689,(R Z4502 u120 120),Z689,Z689⟩,⟨(R u102 Z1756 102),(R (R Z5187 u112 112) u120 120),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2733 113),Z6248,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3525,(R (R Z7410 u24 24) u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3810,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z974 20),(R Z4749 u72 72),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2163,Z5606,Z2163,Z2163⟩,⟨(R u90 Z3007 90),Z6611,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4038 u72 72) u120 120),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z4915,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2319,(R (R Z5840 u42 42) u120 120),Z2319,Z2319⟩,⟨(R u127 Z3166 127),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z565,(R Z4300 u112 112),Z565,Z565⟩,⟨(R u94 Z1534 94),Z5050,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u49 Z2545 49),Z6100,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3323,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z726 15),Z4536,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5350,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u102 Z2796 102),(R (R Z6354 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3596,(R (R Z7502 u24 24) u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z139,Z3848,Z139,Z139⟩,⟨Z1037,(R (R Z4796 u72 72) u120 120),Z1037,Z1037⟩,⟨Z2184,(R Z5660 u120 120),Z2184,Z2184⟩,⟨(R u127 Z3051 127),Z6695,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4080,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1375,Z4955,Z1375,Z1375⟩,⟨(R u102 Z2379 102),(R Z5858 u112 112),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3214,(R (R Z6957 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨Z601,(R Z4342 u42 42),Z601,Z601⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5085 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2596 49),Z6155,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3399,(R Z7256 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4638 u103 103) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1885,(R (R Z5399 u42 42) u112 112),Z1885,Z1885⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z6391 u24 24) u88 88),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨Z3644,(R (R Z7541 u24 24) u88 88),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,Z7650,(R u65 Z22 65)⟩,⟨(R u79 Z790 79),(R Z4684 u120 120),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5457 u42 42),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u113 Z2943 113),Z6476,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3898,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1112,(R (R Z4856 u72 72) u120 120),Z1112,Z1112⟩,⟨Z2240,(R Z5739 u112 112),Z2240,Z2240⟩,⟨Z3105,(R Z6759 u82 82),Z3105,Z3105⟩⟩,⟨⟨Z492,Z4144,Z492,Z492⟩,⟨(R Z1417 u26 26),(R Z5004 u103 103),(R Z1417 u26 26),(R Z1417 u26 26)⟩,⟨(R Z2478 u40 40),(R (R Z5975 u24 24) u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3252 127),(R (R Z7082 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4460 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5168 u103 103) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2668 u36 36),(R Z6212 u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3464,Z7341,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,Z7787,(R u1 Z39 1)⟩,⟨(R u20 Z925 20),(R Z4724 u120 120),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z2110,Z5497,Z2110,Z2110⟩,⟨(R (R Z2991 u26 26) u42 42),Z6564,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4008 u72 72),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1247,(R (R Z4894 u72 72) u112 112),Z1247,Z1247⟩,⟨Z2278,(R (R (R Z5819 u42 42) u103 103) u112 112),Z2278,Z2278⟩,⟨Z3122,(R (R Z6804 u24 24) u88 88),Z3122,Z3122⟩⟩,⟨⟨(R u15 Z525 15),Z4254,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u94 Z1480 94),(R (R Z5038 u42 42) u112 112),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2532 113),Z6023,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3272 63),(R Z7190 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4521 u103 103),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1786 u36 36),(R Z5191 u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2745 113),Z6272,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3553,Z7432,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3820,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z984 20),(R Z4757 u72 72),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2168,(R Z5639 u112 112),Z2168,Z2168⟩,⟨(R u90 Z3011 90),Z6623,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z354,(R Z4044 u72 72),Z354,Z354⟩,⟨(R u94 (R u90 Z1327 90) 94),Z4919,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨Z2343,(R (R Z5844 u42 42) u120 120),Z2343,Z2343⟩,⟨Z3185,(R Z6912 u82 82),Z3185,Z3185⟩⟩,⟨⟨Z580,(R Z4304 u120 120),Z580,Z580⟩,⟨(R u94 (R u90 Z1538 90) 94),(R Z5054 u120 120),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u49 Z2549 49),(R (R Z6116 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3327,(R Z7217 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z732 15),(R Z4542 u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z5366 u42 42),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2806,(R (R Z6364 u24 24) u88 88),Z2806,Z2806⟩,⟨Z3616,(R (R Z7507 u24 24) u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3861,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1051,(R (R Z4806 u42 42) u72 72),Z1051,Z1051⟩,⟨Z2188,(R Z5694 u112 112),Z2188,Z2188⟩,⟨(R u127 Z3062 127),(R Z6714 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4100,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1388,(R Z4962 u112 112),Z1388,Z1388⟩,⟨(R u102 Z2383 102),(R (R Z5863 u112 112) u120 120),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u94 Z3221 94),Z6965,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z605,Z4350,Z605,Z605⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5095 u42 42),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),Z6168,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3417,(R Z7284 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z753 79),(R Z4648 u103 103),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1893 u38 38),(R Z5404 u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2881 u24 24),(R (R Z6398 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3651,(R (R Z7555 u24 24) u88 88),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3729,Z7679,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4696 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1989,(R (R Z5481 u42 42) u103 103),Z1989,Z1989⟩,⟨(R u113 Z2953 113),Z6488,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3978 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1148,(R (R (R Z4879 u72 72) u103 103) u112 112),Z1148,Z1148⟩,⟨Z2249,(R Z5743 u112 112),Z2249,Z2249⟩,⟨Z3110,Z6777,Z3110,Z3110⟩⟩,⟨⟨Z498,(R Z4160 u103 103),Z498,Z498⟩,⟨Z1426,(R Z5008 u112 112),Z1426,Z1426⟩,⟨(R u49 Z2511 49),Z5982,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3257 127),(R (R Z7091 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4472,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5173 u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2700,(R Z6220 u82 82),Z2700,Z2700⟩,⟨Z3491,(R (R Z7399 u24 24) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3762,Z7843,(R u1 Z43 1)⟩,⟨Z961,(R Z4733 u72 72),Z961,Z961⟩,⟨Z2121,(R Z5505 u112 112),Z2121,Z2121⟩,⟨Z2997,Z6580,Z2997,Z2997⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4024 u42 42) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u90 Z1264 90),(R (R Z4900 u72 72) u112 112),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u100 Z2288 100),(R (R Z5824 u103 103) u112 112),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u63 Z3128 63),Z6846,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4270,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1499,Z5042,Z1499,Z1499⟩,⟨(R u113 Z2536 113),(R (R Z6047 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3294 127),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z708,(R Z4525 u42 42),Z708,Z708⟩,⟨(R u100 Z1799 100),(R Z5323 u112 112),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2764,Z6292,Z2764,Z2764⟩,⟨Z3572,(R (R Z7489 u24 24) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3828,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u20 Z992 20) u24 24),(R Z4766 u72 72),(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z2174,(R (R Z5647 u112 112) u120 120),Z2174,Z2174⟩,⟨(R u63 Z3024 63),Z6672,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4058,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1341,Z4941,Z1341,Z1341⟩,⟨Z2348,(R (R Z5848 u42 42) u112 112),Z2348,Z2348⟩,⟨(R Z3199 u30 30),Z6934,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z587,Z4308,Z587,Z587⟩,⟨(R u94 Z1542 94),Z5075,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2569 113),Z6123,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3372,(R Z7228 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z741 15),Z4548,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1859 100),(R Z5370 u120 120),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u63 Z2815 63),(R (R Z6371 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3620,(R (R Z7511 u24 24) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3868,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1070,(R Z4812 u72 72),Z1070,Z1070⟩,⟨Z2193,(R Z5727 u103 103),Z2193,Z2193⟩,⟨Z3079,Z6721,Z3079,Z3079⟩⟩,⟨⟨Z455,(R Z4109 u120 120),Z455,Z455⟩,⟨Z1393,Z4979,Z1393,Z1393⟩,⟨Z2393,(R (R Z5869 u112 112) u120 120),Z2393,Z2393⟩,⟨(R u63 Z3232 63),Z6980,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z611,(R Z4358 u120 120),Z611,Z611⟩,⟨(R (R Z1628 u24 24) u30 30),Z5116,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2624 113),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3433,(R (R Z7293 u24 24) u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4657 u42 42) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1906 102),(R Z5409 u120 120),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6412,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3668,(R (R Z7560 u24 24) u88 88),Z3668,Z3668⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30828 ok30828)
