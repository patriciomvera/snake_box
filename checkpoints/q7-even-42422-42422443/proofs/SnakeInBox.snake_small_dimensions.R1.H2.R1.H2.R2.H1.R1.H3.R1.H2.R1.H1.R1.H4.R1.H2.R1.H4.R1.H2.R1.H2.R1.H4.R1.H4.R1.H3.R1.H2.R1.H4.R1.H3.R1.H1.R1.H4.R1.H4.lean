import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s19716 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981870486713860124) (lf 57349) (lf 57349)) (node (lf 16443187379) (lf 1044909887320064008) (lf 16443187379) (lf 16443187379)) (node (lf 7449944167) (lf 1044943972181000252) (lf 7449944167) (lf 7449944167)) (lf 3506479)) (node (node (lf 9887580933094851559428) (lf 981890277923356712) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11806208975238779568160) (lf 828753594659684364) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 1974385) (lf 3293533)) (node (node (lf 1253401) (lf 7527172407557188288576) (lf 1253401) (lf 1253401)) (node (lf 7315497035) (lf 1098959680723828756) (lf 7315497035) (lf 7315497035)) (lf 136905641238713) (lf 8855121781696298680336)) (node (node (lf 855771900466610318) (lf 8855419057754612645974) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 48934106505241) (lf 909835981346619434) (lf 48934106505241) (lf 48934106505241)) (lf 8658067569) (lf 7084252369413516525592))) (node (node (node (lf 1409392645) (lf 9150422815860589019164) (lf 1409392645) (lf 1409392645)) (node (lf 135801968418983) (lf 1044909887320309768) (lf 135801968418983) (lf 135801968418983)) (node (lf 66528037642281) (lf 1098999263142838332) (lf 66528037642281) (lf 66528037642281)) (lf 3326269)) (node (node (lf 13892706439) (lf 1080977167783411752) (lf 13892706439) (lf 13892706439)) (node (lf 98530627489893313900199942) (lf 990889780730806284) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16443662515) (lf 3309933)) (node (node (lf 828746454143238280) (lf 9298086860234290741312) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 130855776862350) (lf 8560117993903508357140) (lf 130855776862350) (lf 130855776862350)) (lf 16846315739) (lf 837748699420753936)) (node (node (lf 417827) (lf 81371108990996) (lf 417827) (lf 417827)) (node (lf 1126020867820175514) (lf 828760193877082162) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3260675) (lf 981868287690604568))) (node (node (node (lf 7305658333200028598407) (lf 7600977378459460927516) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 66524279021593) (lf 828737104132898824) (lf 66524279021593) (lf 66524279021593)) (lf 7449976939) (lf 3195211)) (node (node (lf 10403094675) (lf 9298059828740921819182) (lf 10403094675) (lf 10403094675)) (node (lf 57730333745223) (lf 120952453562380) (lf 57730333745223) (lf 57730333745223)) (lf 16712114419) (lf 3449251)) (node (node (lf 15944730714125) (lf 8043708267617806041160) (lf 15944730714125) (lf 15944730714125)) (node (lf 1513271052548505616) (lf 1098959680724205588) (lf 1513271052548505616) (lf 1513271052548505616)) (lf 114852675792889672658288700) (lf 7527136352371890192400)) (node (node (lf 1333122668064743462) (lf 6376063036) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 1810637) (lf 990889780731117618) (lf 1810637) (lf 1810637)) (lf 3326221) (lf 9150422813661565763608))) (node (node (node (lf 900803498022609030) (lf 1116988373152940072) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 137451705688218) (lf 990866690986934280) (lf 137451705688218) (lf 137451705688218)) (lf 13429788193594314358860) (lf 3359063)) (node (node (lf 1253525) (lf 8855301948771138011194) (lf 1253525) (lf 1253525)) (node (lf 99740291179273090748661770) (lf 1098999263142838284) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16577880247) (lf 900805692213190684)) (node (node (lf 221207) (lf 8043744298613848326220) (lf 221207) (lf 221207)) (node (lf 1810581) (lf 828760191729549354) (lf 1810581) (lf 1810581)) (lf 974943) (lf 8855355968876922372112)) (node (node (lf 12953444497) (lf 127550328922200) (lf 12953444497) (lf 12953444497)) (node (lf 843877) (lf 1098979471933276216) (lf 843877) (lf 843877)) (lf 3359007) (lf 8855355973274968883224)))) (node (node (node (node (lf 548869) (lf 7379481341585722294300) (lf 548869) (lf 548869)) (node (lf 2007225) (lf 6567707497755597504520) (lf 2007225) (lf 2007225)) (node (lf 6912794663) (lf 111056580591676) (lf 6912794663) (lf 6912794663)) (lf 3326259)) (node (node (lf 9887797112474236461060) (lf 918844280247222312) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11806492703664705568800) (lf 101158828195852) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 8657969261) (lf 3195235)) (node (node (lf 48932092846101) (lf 9150485886046581620800) (lf 48932092846101) (lf 48932092846101)) (node (lf 7315628109) (lf 7453286327881157722132) (lf 7315628109) (lf 7315628109)) (lf 1121531563521933496) (lf 6715317483540607893520)) (node (node (lf 2214797329) (lf 74773166751752) (lf 2214797329) (lf 2214797329)) (node (lf 1549287205854838808) (lf 1044946171204288554) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 8657969217) (lf 7895909108658213191704))) (node (node (node (lf 2617319431) (lf 7600923335263932383260) (lf 2617319431) (lf 2617319431)) (node (lf 9076653869361651826838) (lf 801715504489578504) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 108807456308923179341512744) (lf 108858899628102) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3440961)) (node (node (lf 1140973577) (lf 1117010363385823272) (lf 1140973577) (lf 1140973577)) (node (lf 127007486189767) (lf 101159096745996) (lf 127007486189767) (lf 127007486189767)) (lf 16846315699) (lf 3441009)) (node (node (lf 6107144219) (lf 9298122889031309770816) (lf 6107144219) (lf 6107144219)) (node (lf 5302231057) (lf 945837291111677972) (lf 5302231057) (lf 5302231057)) (lf 16846119099) (lf 927820693310341136)) (node (node (lf 88859811120682653817520134) (lf 860285396503117862) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51133398229021) (lf 891810587452342322) (lf 51133398229021) (lf 51133398229021)) (lf 3326211) (lf 7084333434206809341976))) (node (node (node (lf 40134926016521) (lf 9150503880653881835548) (lf 40134926016521) (lf 40134926016521)) (node (lf 16711622839) (lf 9002839845076273135624) (lf 16711622839) (lf 16711622839)) (lf 7181262891) (lf 3490127)) (node (node (lf 14161240211) (lf 7527136373262611120182) (lf 14161240211) (lf 14161240211)) (node (lf 5973286921) (lf 1044943972181000204) (lf 5973286921) (lf 5973286921)) (lf 16980582645) (lf 3219847)) (node (node (lf 51129237020685) (lf 8043744296414825070664) (lf 51129237020685) (lf 51129237020685)) (node (lf 12470512453668972421186) (lf 1098959680724369428) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 1153060609606975708) (lf 8855301925681393827856)) (node (node (lf 10994736881380318601250) (lf 108858027212870) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 14832738461) (lf 8560280139982768406578) (lf 14832738461) (lf 14832738461)) (lf 3227925) (lf 7600923333064909127704))) (node (node (node (lf 1138699) (lf 1116992771199516712) (lf 1138699) (lf 1138699)) (node (lf 68723839311901) (lf 8560280116893024223240) (lf 68723839311901) (lf 68723839311901)) (lf 7449960527) (lf 3178841)) (node (node (lf 5838675991) (lf 9150485882748046737466) (lf 5838675991) (lf 5838675991)) (node (lf 113813212455051) (lf 6567788569145960087572) (lf 113813212455051) (lf 113813212455051)) (lf 2039929) (lf 1080973869248479267)) (node (node (lf 778263) (lf 8855419052257054507084) (lf 778263) (lf 778263)) (node (lf 48934106587207) (lf 101159096746026) (lf 48934106587207) (lf 48934106587207)) (lf 2105591) (lf 8043708236831480463376)) (node (node (lf 131954281660560) (lf 120953527591004) (lf 131954281660560) (lf 131954281660560)) (node (lf 942183) (lf 8560235107285029503032) (lf 942183) (lf 942183)) (lf 3522847) (lf 8855364980474223640600)))) (node (node (node (node (lf 286739) (lf 7527091322972686172188) (lf 286739) (lf 286739)) (node (lf 1499191) (lf 8559955857719852957704) (lf 1499191) (lf 1499191)) (node (lf 15638257831) (lf 1044950569250865212) (lf 15638257831) (lf 15638257831)) (lf 3522871)) (node (node (lf 5301985295) (lf 1117002666804314152) (lf 5301985295) (lf 5301985295)) (node (lf 614467) (lf 127550328487948) (lf 614467) (lf 614467)) (lf 140753663541480) (lf 3211625)) (node (node (lf 84628054252200188107210772) (lf 8043699256020504772672) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 14832738507) (lf 8560090972305744085012) (lf 14832738507) (lf 14832738507)) (lf 8389615731) (lf 7526974222785304559632)) (node (node (lf 1319069) (lf 105014500835340) (lf 1319069) (lf 1319069)) (node (lf 51133398278219) (lf 127550328864810) (lf 51133398278219) (lf 51133398278219)) (lf 17249018097) (lf 783709901133512728))) (node (node (node (lf 10134560903) (lf 9298023790048298139676) (lf 10134560903) (lf 10134560903)) (node (lf 35737953558553) (lf 8117369107938839773192) (lf 35737953558553) (lf 35737953558553)) (node (lf 136904835915977) (lf 127550597431384) (lf 136904835915977) (lf 136904835915977)) (lf 3547567)) (node (node (lf 10805715081) (lf 1135026961187029032) (lf 10805715081) (lf 10805715081)) (node (lf 1035945575865450695) (lf 101160975794188) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 68727597867123) (lf 3195253)) (node (node (lf 12550643867) (lf 9298239982621621616704) (lf 12550643867) (lf 12550643867)) (node (lf 7583932489) (lf 1098959680723976212) (lf 7583932489) (lf 7583932489)) (lf 68727732019261) (lf 1116971880478474256)) (node (node (lf 126456052433063) (lf 1098983323579875366) (lf 126456052433063) (lf 126456052433063)) (node (lf 1567303803656044572) (lf 1044932977064640562) (lf 1567303803656044572) (lf 1567303803656044572)) (lf 3260681) (lf 7379517368183718068248))) (node (node (node (lf 79791760605864921497911300) (lf 8855364982673246896156) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16711622809) (lf 74772696760328) (lf 16711622809) (lf 16711622809)) (lf 68727060930667) (lf 3260753)) (node (node (lf 10182728842672787832836) (lf 9150485880549023481910) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 13490512009) (lf 1044950569250865164) (lf 13490512009) (lf 13490512009)) (lf 8121147479) (lf 3506557)) (node (node (lf 85837127663781805736280076) (lf 9298140907827865796680) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14698602707) (lf 8560118003799113007142) (lf 14698602707) (lf 14698602707)) (lf 139105000128732) (lf 7600959357463881646096)) (node (node (lf 11142328850567594852366) (lf 1098987168514957382) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 778331) (lf 1098976173398786098) (lf 778331) (lf 778331)) (lf 3375385) (lf 9298023787849274884120))) (node (node (node (lf 5033271307) (lf 918836583665713192) (lf 5033271307) (lf 5033271307)) (node (lf 516155) (lf 81366679191564) (lf 516155) (lf 516155)) (lf 16175194319) (lf 3293529)) (node (node (lf 12282175639) (lf 9298077849736501100602) (lf 12282175639) (lf 12282175639)) (node (lf 120410416439435) (lf 9002758786880050085908) (lf 120410416439435) (lf 120410416439435)) (lf 66528305946681) (lf 6420151563962208682000)) (node (node (lf 1319055) (lf 9298276018015710412876) (lf 1319055) (lf 1319055)) (node (lf 103367511432038939215052822) (lf 990893079265738794) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2056431) (lf 8855401004873196158992)) (node (node (lf 11289920815357025861650) (lf 666607512983797768) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1925351) (lf 1098979471933505592) (lf 1925351) (lf 1925351)) (lf 3424553) (lf 9150566928849641881624)))) (node (node (node (node (lf 1204363) (lf 7379535384781250838556) (lf 1204363) (lf 1204363)) (node (lf 101717107957927) (lf 828737101985300488) (lf 101717107957927) (lf 101717107957927)) (node (lf 15503777959) (lf 7248478268) (lf 15503777959) (lf 15503777959)) (lf 3506491)) (node (node (lf 13892722831) (lf 981896874993221672) (lf 13892722831) (lf 13892722831)) (node (lf 1630279) (lf 97860561813516) (lf 1630279) (lf 1630279)) (lf 7718199347) (lf 3178861)) (node (node (lf 88520954912905) (lf 7896134310629814681664) (lf 88520954912905) (lf 88520954912905)) (node (lf 100949364644899552838074382) (lf 7305739396888977145876) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8255135803) (lf 8855139796094808195088)) (node (node (lf 1319057) (lf 134148203995148) (lf 1319057) (lf 1319057)) (node (lf 121510733373595) (lf 127550597431338) (lf 121510733373595) (lf 121510733373595)) (lf 3162371) (lf 900803493189976088))) (node (node (node (lf 13355835527) (lf 8043681221830785957916) (lf 13355835527) (lf 13355835527)) (node (lf 66524279136281) (lf 828737102253850632) (lf 66524279136281) (lf 66524279136281)) (node (lf 131957033582792) (lf 1099005860212736104) (lf 131957033582792) (lf 131957033582792)) (lf 3260743)) (node (node (lf 3422724115) (lf 7527136368864564609070) (lf 3422724115) (lf 3422724115)) (node (lf 1646665) (lf 1098979471933243404) (lf 1646665) (lf 1646665)) (lf 1675405039932162148) (lf 3252619)) (node (node (lf 14698111115) (lf 8043699260418551283784) (lf 14698111115) (lf 14698111115)) (node (lf 1513271052682756168) (lf 9002920916466635718676) (lf 1513271052682756168) (lf 1513271052682756168)) (lf 68727329235005) (lf 7084387473004291375120)) (node (node (lf 57728185999399) (lf 97863783407666) (lf 57728185999399) (lf 57728185999399)) (node (lf 14832853197) (lf 9002902918560800620594) (lf 14832853197) (lf 14832853197)) (lf 3195149) (lf 7084387477402337886232))) (node (node (node (lf 110510650499207) (lf 9150666010240467468316) (lf 110510650499207) (lf 110510650499207)) (node (lf 94905178124558541550665754) (lf 1098953083654209544) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 13429788193594314408036) (lf 3227987)) (node (node (lf 1243008891726479364) (lf 8043744286519220420662) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1663051) (lf 7248478220) (lf 1663051) (lf 1663051)) (lf 16712130791) (lf 3441023)) (node (node (lf 120957017759892) (lf 7896134317226884448332) (lf 120957017759892) (lf 120957017759892)) (node (lf 1810643) (lf 990883183661121574) (lf 1810643) (lf 1810643)) (lf 1007735) (lf 9298059812248247402512)) (node (node (lf 1071961176664227982) (lf 990907373118521426) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1802400) (lf 101160975827000) (lf 1802400) (lf 1802400)) (lf 3375389) (lf 9298059816646293913624))) (node (node (node (lf 111061010333835) (lf 900825483422728232) (lf 111061010333835) (lf 111061010333835)) (node (lf 1564859) (lf 81369766199308) (lf 1564859) (lf 1564859)) (lf 16040911055) (lf 3539291)) (node (node (lf 12282159239) (lf 9150566947541339553850) (lf 12282159239) (lf 12282159239)) (node (lf 1053955576194228362) (lf 909808493555695636) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 113643749955258445145505848) (lf 7526956208386795044880)) (node (node (lf 1564827) (lf 9150566958536455831630) (lf 1564827) (lf 1564827)) (node (lf 135254360342678) (lf 5906071594) (lf 135254360342678) (lf 135254360342678)) (lf 1958079) (lf 9150666003643397701648)) (node (node (lf 12550824083) (lf 828737101985054728) (lf 12550824083) (lf 12550824083)) (node (lf 7315726437) (lf 1098979471933669432) (lf 7315726437) (lf 7315726437)) (lf 3326251) (lf 837755296490520604))))) (node (node (node (node (node (lf 90117) (lf 1080949679992406044) (lf 90117) (lf 90117)) (node (lf 1466517) (lf 74774038544392) (lf 1466517) (lf 1466517)) (node (lf 7047274567) (lf 108858899480636) (lf 7047274567) (lf 7047274567)) (lf 3522863)) (node (node (lf 9887797105876965343236) (lf 1080969471201902632) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11806492703664705601592) (lf 990883183660941324) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 7584211053) (lf 3318163)) (node (node (lf 48929945346069) (lf 7600959383852160712768) (lf 48929945346069) (lf 48929945346069)) (node (lf 5167996941) (lf 6789203541226405904404) (lf 5167996941) (lf 5167996941)) (lf 141303956185273) (lf 9150269686876188377104)) (node (node (lf 2214830105) (lf 9150566962934502342742) (lf 2214830105) (lf 2214830105)) (node (lf 66526426882073) (lf 108858899480618) (lf 66526426882073) (lf 66526426882073)) (lf 8658067521) (lf 7379400274593406222360))) (node (node (node (lf 1105927) (lf 9297996768450533867548) (lf 1105927) (lf 1105927)) (node (lf 7010591510958326464662) (lf 74774038790152) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 62129453998121) (lf 127550597431356) (lf 62129453998121) (lf 62129453998121)) (lf 3350935)) (node (node (lf 13892968591) (lf 1117005965339246632) (lf 13892968591) (lf 13892968591)) (node (lf 98531217785703672605851654) (lf 1044932977064558604) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16577880275) (lf 3342701)) (node (node (lf 828750302635262088) (lf 8043744292016778559552) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1071970524325265550) (lf 828743702544842772) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16846315707) (lf 864770297587630096)) (node (node (lf 1368103) (lf 1098983322371915796) (lf 1368103) (lf 1368103)) (node (lf 1126020317460381850) (lf 8560118010396182773810) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3285391) (lf 1080947480969150488))) (node (node (node (lf 1122313) (lf 7896125283639350624284) (lf 1122313) (lf 1122313)) (node (lf 11511308769138242289688) (lf 8117396129536604045320) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 8255283307) (lf 3244363)) (node (node (lf 12013723795) (lf 9150503890549486485550) (lf 12013723795) (lf 12013723795)) (node (lf 48933166964745) (lf 127550328635404) (lf 48933166964745) (lf 48933166964745)) (lf 16980549875) (lf 3506553)) (node (node (lf 18143888187405) (lf 8855365006862502707272) (lf 18143888187405) (lf 18143888187405)) (node (lf 1728595) (lf 990873289130475540) (lf 1728595) (lf 1728595)) (lf 114852675792889672121417788) (lf 7600923328666862616592)) (node (node (lf 1333122667058085896) (lf 127550328660028) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 2072797) (lf 1044932977064869938) (lf 2072797) (lf 2072797)) (lf 3490065) (lf 9297996766251510611992))) (node (node (node (lf 109960827576454) (lf 864791188308672552) (lf 109960827576454) (lf 109960827576454)) (node (lf 35738222026781) (lf 1044909887320686600) (lf 35738222026781) (lf 35738222026781)) (lf 1957999) (lf 3424599)) (node (node (lf 1286293) (lf 9150449853951027707962) (lf 1286293) (lf 1286293)) (node (lf 99740291233316286277107722) (lf 127550597431308) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 16577781975) (lf 900805692213452828)) (node (node (lf 221199) (lf 8855401037858544992332) (lf 221199) (lf 221199)) (node (lf 2007189) (lf 97860561813546) (lf 2007189) (lf 2007189)) (lf 909407) (lf 9150503874056812068880)) (node (node (lf 1581201) (lf 7248535640) (lf 1581201) (lf 1581201)) (node (lf 876645) (lf 8560181064089500958776) (lf 876645) (lf 876645)) (lf 3440927) (lf 9150503878454858579992)))) (node (node (node (node (lf 90119) (lf 7527055294175667142684) (lf 90119) (lf 90119)) (node (lf 16443187349) (lf 6789068426640514777096) (lf 16443187349) (lf 16443187349)) (node (lf 16040927463) (lf 1044946171204288572) (lf 16040927463) (lf 16040927463)) (lf 3359031)) (node (node (lf 1171471) (lf 927851479636181032) (lf 1171471) (lf 1171471)) (node (lf 12953526433) (lf 4026875916) (lf 12953526433) (lf 12953526433)) (lf 13577380161132323242088) (lf 3309923)) (node (node (lf 31338296188937) (lf 9298059838636526469184) (lf 31338296188937) (lf 31338296188937)) (node (lf 6241755149) (lf 7748434233061047418900) (lf 6241755149) (lf 6241755149)) (lf 1153058410315186360) (lf 6862891436130552741904)) (node (node (lf 4362346521) (lf 1044909887320743944) (lf 4362346521) (lf 4362346521)) (node (lf 12691900403601495359512) (lf 111057922768938) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 17249050873) (lf 8855139800492854706200))) (node (node (node (lf 4764803079) (lf 8043645193033766928412) (lf 4764803079) (lf 4764803079)) (node (lf 9076653868811560468630) (lf 7305712368694143107080) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 108807751488355205353373736) (lf 111057922883658) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3473729)) (node (node (lf 1140957193) (lf 1135024762163740712) (lf 1140957193) (lf 1140957193)) (node (lf 113812943986823) (lf 891813885987192844) (lf 113812943986823) (lf 113812943986823)) (lf 16309182643) (lf 3482023)) (node (node (lf 6107389979) (lf 9150566950839874437184) (lf 6107389979) (lf 6107389979)) (node (lf 7583948873) (lf 81369766526996) (lf 7583948873) (lf 7583948873)) (lf 9298289549712696230074) (lf 963849490866176016)) (node (node (lf 100617059360903) (lf 860288695038050342) (lf 100617059360903) (lf 100617059360903)) (node (lf 68725718605853) (lf 945853783786094642) (lf 68725718605853) (lf 68725718605853)) (lf 3350935) (lf 7527055291976643887128))) (node (node (node (lf 40134926082057) (lf 9298077833243826683932) (lf 40134926082057) (lf 40134926082057)) (node (lf 106115288719513) (lf 891787497708158984) (lf 106115288719513) (lf 106115288719513)) (lf 16040943819) (lf 3178833)) (node (node (lf 14161436819) (lf 9150449851752004452406) (lf 14161436819) (lf 14161436819)) (node (lf 7047028745) (lf 1098987168514752524) (lf 7047028745) (lf 7047028745)) (lf 2040053) (lf 3375485)) (node (node (lf 51131384569877) (lf 8855401035659521736776) (lf 51131384569877) (lf 51131384569877)) (node (lf 12470404365078690807826) (lf 909818389160345638) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 140754468946164) (lf 9150449830861283524624)) (node (node (lf 10994736874783047434250) (lf 990900776048754758) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16980353181) (lf 990889781804892210) (lf 16980353181) (lf 16980353181)) (lf 3277077) (lf 7896071238244798824472))) (node (node (node (lf 1006739467) (lf 1135007169977434152) (lf 1006739467) (lf 1006739467)) (node (lf 1423205656064114716) (lf 990866692060708872) (lf 1423205656064114716) (lf 1423205656064114716)) (lf 7449731119) (lf 3211609)) (node (node (lf 5838921751) (lf 9298059835337991585850) (lf 5838921751) (lf 5838921751)) (node (lf 129207314784459) (lf 747678906030800916) (lf 129207314784459) (lf 129207314784459)) (lf 66528440393817) (lf 1080973869248479299)) (node (node (lf 86441664369572614215221262) (lf 9150566957436944203852) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 65426915254355) (lf 891813885987192874) (lf 65426915254355) (lf 65426915254355)) (lf 2105583) (lf 9150512881256066826256)) (node (node (lf 1466419) (lf 1098999263142862940) (lf 1466419) (lf 1466419)) (node (lf 942187) (lf 945857084065988664) (lf 942187) (lf 942187)) (lf 3162407) (lf 9150512885654113337368)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150404801462079504412) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339772796967) (lf 666607518889443336) (lf 31339772796967) (lf 31339772796967)) (node (lf 16040911047) (lf 115455969345596) (lf 16040911047) (lf 16040911047)) (lf 3326265)) (node (node (lf 9731956875) (lf 1135017065582231592) (lf 9731956875) (lf 9731956875)) (node (lf 680003) (lf 7248101388) (lf 680003) (lf 680003)) (lf 1990771) (lf 3228009)) (node (node (lf 84628054252200188107210760) (lf 8855355995265201438784) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 14765629642) (lf 801722104780570644) (lf 14765629642) (lf 14765629642)) (lf 8389615723) (lf 7600761199080276983824)) (node (node (lf 10805780625) (lf 6376062988) (lf 10805780625) (lf 10805780625)) (node (lf 104576584825608357357961290) (lf 7248478250) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 2105593) (lf 819738698689347608))) (node (node (node (lf 11208302727) (lf 7527172387765978988572) (lf 11208302727) (lf 11208302727)) (node (lf 66524816023607) (lf 8560090965708674318344) (lf 66524816023607) (lf 66524816023607)) (node (lf 136905372803273) (lf 134148204101720) (lf 136905372803273) (lf 136905372803273)) (lf 3162439)) (node (node (lf 87970662170760) (lf 1117024657037197352) (lf 87970662170760) (lf 87970662170760)) (node (lf 963883583378350214) (lf 990893079265738764) (lf 963883583378350214) (lf 963883583378350214)) (lf 13724936103172250681444) (lf 3228021)) (node (node (lf 12550627475) (lf 9298276011418640646208) (lf 12550627475) (lf 12550627475)) (node (lf 5167980561) (lf 891794097328144404) (lf 5167980561) (lf 5167980561)) (lf 70926889558125) (lf 1134986279256391696)) (node (node (lf 126455515504774) (lf 1098969576328912934) (lf 126455515504774) (lf 126455515504774)) (node (lf 1567320846287716380) (lf 97863783120946) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3293449) (lf 7527091320773662916632))) (node (node (node (lf 79791760605869319544422404) (lf 9298086840443081441308) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1116998273120780440) (lf 990866690986704904) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 68727060930661) (lf 3293521)) (node (node (lf 10182728842672787832836) (lf 9298059833138968330294) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 128106595147913) (lf 115455969345548) (lf 128106595147913) (lf 128106595147913)) (lf 8121147447) (lf 3539325)) (node (node (lf 87971467575444) (lf 9150666034429723279432) (lf 87971467575444) (lf 87971467575444)) (node (lf 16309215443) (lf 828753598149492774) (lf 16309215443) (lf 16309215443)) (lf 140754468896988) (lf 8043681215233716191248)) (node (node (lf 11142328850567594819598) (lf 111057050468426) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 778327) (lf 891813885987225656) (lf 778327) (lf 778327)) (lf 3424537) (lf 7527172385566955733016))) (node (node (node (lf 5033517067) (lf 1080966172666970152) (lf 5033517067) (lf 5033517067)) (node (lf 516151) (lf 801722100888010764) (lf 516151) (lf 516151)) (lf 16175194287) (lf 3342681)) (node (node (lf 14429659287) (lf 9298086856935755857978) (lf 14429659287) (lf 14429659287)) (node (lf 129207314768011) (lf 801722100888190996) (lf 129207314768011) (lf 129207314768011)) (lf 66527500640313) (lf 6862873421732043227152)) (node (node (lf 1564833) (lf 8043744299713359953998) (lf 1564833) (lf 1564833)) (node (lf 135804116164807) (lf 1044936275599491114) (lf 135804116164807) (lf 135804116164807)) (lf 2056383) (lf 9298122862643030704144)) (node (node (lf 12550856883) (lf 747672307484426248) (lf 12550856883) (lf 12550856883)) (node (lf 1990887) (lf 990893080339775544) (lf 1990887) (lf 1990887)) (lf 3457321) (lf 9150666008041444212760)))) (node (node (node (node (lf 9799024774) (lf 7527109337371195686940) (lf 9799024774) (lf 9799024774)) (node (lf 101717107859607) (lf 74770817564680) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076870068535266164902) (lf 134148203937852) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178813)) (node (node (lf 11745222795) (lf 1080976068271767592) (lf 11745222795) (lf 11745222795)) (node (lf 47834058006599) (lf 909824986230177804) (lf 47834058006599) (lf 47834058006599)) (lf 16577896691) (lf 3195245)) (node (node (lf 101715631349897) (lf 8043708263219759530048) (lf 101715631349897) (lf 101715631349897)) (node (lf 130855776895174) (lf 7453313349478921994260) (lf 130855776895174) (lf 130855776895174)) (lf 16980599027) (lf 9297861653864642740240)) (node (node (lf 1581217) (lf 860278798225293332) (lf 1581217) (lf 1581217)) (node (lf 138003407855819) (lf 1099005860212703274) (lf 138003407855819) (lf 138003407855819)) (lf 3187075) (lf 918817891967893528))) (node (node (node (lf 11208417415) (lf 8855337961075482624028) (lf 11208417415) (lf 11208417415)) (node (lf 35737953443865) (lf 7305739390291907379208) (lf 35737953443865) (lf 35737953443865)) (lf 136355080093896) (lf 3293511)) (node (node (lf 5570207763) (lf 9150449847353957941294) (lf 5570207763) (lf 5570207763)) (node (lf 5973286983) (lf 108856349261836) (lf 5973286983) (lf 5973286983)) (lf 1675407238955417700) (lf 3375481)) (node (node (lf 14698373275) (lf 8855355999663247949896) (lf 14698373275) (lf 14698373275)) (node (lf 1513252360850833424) (lf 945837292856688660) (lf 1513252360850833424) (lf 1513252360850833424)) (lf 68726792364093) (lf 7379535378184181071888)) (node (node (lf 57727112241161) (lf 1098976173398679602) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832853149) (lf 945853784188928050) (lf 14832853149) (lf 14832853149)) (lf 3244301) (lf 7379535382582227583000))) (node (node (node (lf 110511187370119) (lf 9298239962830412316700) (lf 110511187370119) (lf 110511187370119)) (node (lf 104466155454618) (lf 891787500258377736) (lf 104466155454618) (lf 104466155454618)) (lf 13429734148749317144652) (lf 3277139)) (node (node (lf 1243008891927830532) (lf 7379562422871689527354) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 50033081294923) (lf 134148203937804) (lf 50033081294923) (lf 50033081294923)) (lf 16712130775) (lf 3506559)) (node (node (lf 270363) (lf 8043708269816829296716) (lf 270363) (lf 270363)) (node (lf 2007251) (lf 1044926379994873894) (lf 2007251) (lf 2007251)) (lf 1007727) (lf 7600977371862391160848)) (node (node (lf 1581231) (lf 115455969452114) (lf 1581231) (lf 1581231)) (node (lf 17181671584) (lf 990893079265771576) (lf 17181671584) (lf 17181671584)) (lf 3391773) (lf 7600977376260437671960))) (node (node (node (lf 15944059559947) (lf 918839882200645672) (lf 15944059559947) (lf 15944059559947)) (node (lf 1564855) (lf 1044916484389896204) (lf 1564855) (lf 1564855)) (lf 16040911023) (lf 3195229)) (node (node (lf 14429642887) (lf 9150666026733141884986) (lf 14429642887) (lf 14429642887)) (node (lf 1053962173263995018) (lf 990873288056324116) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 136905775554793) (lf 7600743184681767469072)) (node (node (lf 1237135) (lf 9298140911126400680014) (lf 1237135) (lf 1237135)) (node (lf 135254360244374) (lf 120952453562410) (lf 135254360244374) (lf 135254360244374)) (lf 1153058960071049406) (lf 9298239956233342550032)) (node (node (lf 16308986035) (lf 74770817318920) (lf 16308986035) (lf 16308986035)) (node (lf 7852597349) (lf 945864778902454332) (lf 7852597349) (lf 7852597349)) (lf 3359023) (lf 864776894657396764))))) (node (node (node (node (node (lf 155653) (lf 1116978477548240924) (lf 155653) (lf 155653)) (node (lf 2007219) (lf 1098953083653816328) (lf 2007219) (lf 2007219)) (node (lf 7047274535) (lf 1098987168514752572) (lf 7047274535) (lf 7047274535)) (lf 3162419)) (node (node (lf 9887797112474236461066) (lf 1116998268757737512) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 96718788228421268288241696) (lf 1044926379994693644) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 7584211049) (lf 3514795)) (node (node (lf 31337759285257) (lf 8043681241621995257920) (lf 31337759285257) (lf 31337759285257)) (node (lf 51132458688525) (lf 801722101559345172) (lf 51132458688525) (lf 51132458688525)) (lf 1153058410315284712) (lf 9297843639466133225488)) (node (node (lf 2214830097) (lf 9298140915524447191126) (lf 2214830097) (lf 2214830097)) (node (lf 66526426767385) (lf 111056580591658) (lf 66526426767385) (lf 66526426767385)) (lf 8658034801) (lf 7526974227183351070744))) (node (node (node (lf 1006706695) (lf 7379562406379015110684) (lf 1006706695) (lf 1006706695)) (node (lf 9076653869361651925158) (lf 1098953083654062088) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66527500509225) (lf 1099005860212703292) (lf 66527500509225) (lf 66527500509225)) (lf 3375425)) (node (node (lf 1187857) (lf 1135020364117164072) (lf 1187857) (lf 1187857)) (node (lf 98531217821732469624815622) (lf 97863783038988) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16577880243) (lf 3285391)) (node (node (lf 1269787) (lf 8855401031261475225664) (lf 1269787) (lf 1269787)) (node (lf 5302231113) (lf 9002839851673342902292) (lf 5302231113) (lf 5302231113)) (lf 16846250203) (lf 900799095143464976)) (node (node (lf 30239724216359) (lf 1098959680724262932) (lf 30239724216359) (lf 30239724216359)) (node (lf 1810525) (lf 828760195219259442) (lf 1810525) (lf 1810525)) (lf 3293443) (lf 1116976278524985368))) (node (node (node (lf 22541666230281) (lf 8043699236229295472668) (lf 22541666230281) (lf 22541666230281)) (node (lf 12953526455) (lf 8560117987306438590472) (lf 12953526455) (lf 12953526455)) (lf 7315742795) (lf 3293515)) (node (node (lf 14161207443) (lf 9297996782744185028662) (lf 14161207443) (lf 14161207443)) (node (lf 57729259986953) (lf 7248248844) (lf 57729259986953) (lf 57729259986953)) (lf 2007283) (lf 3539321)) (node (node (lf 33537319477261) (lf 9150512912042392404040) (lf 33537319477261) (lf 33537319477261)) (node (lf 63228026216531) (lf 1044916484659019796) (lf 63228026216531) (lf 63228026216531)) (lf 139105067245789) (lf 7896071233846752313360)) (node (node (lf 10920940896786378440712) (lf 12818677820) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1810589) (lf 97863783350322) (lf 1810589) (lf 1810589)) (lf 3178773) (lf 7379562404179991855128))) (node (node (node (lf 109961364447366) (lf 900819985864507432) (lf 109961364447366) (lf 109961364447366)) (node (lf 68723839311931) (lf 74774039166984) (lf 68723839311931) (lf 68723839311931)) (lf 7584211023) (lf 3490135)) (node (node (lf 1237015) (lf 9298023806540972556346) (lf 1237015) (lf 1237015)) (node (lf 120410416455883) (lf 1099005860212703244) (lf 120410416455883) (lf 120410416455883)) (lf 16577781943) (lf 105557411561507)) (node (node (lf 778267) (lf 9150548943038434689100) (lf 778267) (lf 778267)) (node (lf 134155184259220) (lf 909824986230177834) (lf 134155184259220) (lf 134155184259220)) (lf 115457138689183988937637950) (lf 9298077826646756917264)) (node (node (lf 1974465) (lf 134148203995224) (lf 1974465) (lf 1974465)) (node (lf 942181) (lf 891813888537444408) (lf 942181) (lf 942181)) (lf 3473695) (lf 9298077831044803428376)))) (node (node (node (node (lf 155655) (lf 6863008536317934354460) (lf 155655) (lf 155655)) (node (lf 2007189) (lf 666607515668217864) (lf 2007189) (lf 2007189)) (node (lf 16577798375) (lf 1098989367538040892) (lf 16577798375) (lf 16577798375)) (lf 3424567)) (node (node (lf 3154255887) (lf 981894675969933352) (lf 3154255887) (lf 3154255887)) (node (lf 1153027620231119008) (lf 111055640805388) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16175194345) (lf 3342691)) (node (node (lf 48932092846089) (lf 7600977398250670227520) (lf 48932092846089) (lf 48932092846089)) (node (lf 7315496973) (lf 801722103438393364) (lf 7315496973) (lf 7315496973)) (lf 1153058410180968632) (lf 7084252365015470014480)) (node (node (lf 4362346513) (lf 74774039224328) (lf 4362346513) (lf 4362346513)) (node (lf 1549304248486395928) (lf 1098989367538040874) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 17249050865) (lf 9150287705672744402968))) (node (node (node (lf 4765048839) (lf 8855301932278463594524) (lf 4765048839) (lf 4765048839)) (node (lf 1515577) (lf 7748434226463977652232) (lf 1515577) (lf 1515577)) (node (lf 136905372803303) (lf 1098989367538319434) (lf 136905372803303) (lf 136905372803303)) (lf 3506497)) (node (node (lf 10035172900632860393480) (lf 1080983764853276712) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 127008023060679) (lf 909828284765110284) (lf 127008023060679) (lf 127008023060679)) (lf 9224480056519836713138) (lf 3539313)) (node (node (lf 10537361555) (lf 9298140903429819285568) (lf 10537361555) (lf 10537361555)) (node (lf 5302198289) (lf 1044916484390223892) (lf 5302198289) (lf 5302198289)) (lf 2072701) (lf 981863889644093456)) (node (node (lf 127005875298439) (lf 105014501015590) (lf 127005875298439) (lf 127005875298439)) (node (lf 68725718491165) (lf 97862440943666) (lf 68725718491165) (lf 68725718491165)) (lf 3211529) (lf 9150368770466037219352))) (node (node (node (lf 79790579942186610048679940) (lf 7896134290838605381660) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12953526425) (lf 909801896486076424) (lf 12953526425) (lf 12953526425)) (lf 16846250187) (lf 3211601)) (node (node (lf 7748434236364146507923) (lf 9298023804341949300790) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 57730333745161) (lf 111056580591628) (lf 57730333745161) (lf 57730333745161)) (lf 2072821) (lf 3391869)) (node (node (lf 51131384569869) (lf 8855419050058031251528) (lf 51131384569869) (lf 51131384569869)) (node (lf 12470512451469747699730) (lf 9002812839971183280166) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 1153060609606975708) (lf 9298023783451228373008)) (node (node (lf 10994736881380117200906) (lf 1044943972181205062) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16980353229) (lf 1044932977333436466) (lf 16980353229) (lf 16980353229)) (lf 3293461) (lf 8855301930079440338968))) (node (node (node (lf 1812045835) (lf 864793387331960872) (lf 1812045835) (lf 1812045835)) (node (lf 1423205656265465884) (lf 1044909887589253128) (lf 1423205656265465884) (lf 1423205656265465884)) (lf 16175194347) (lf 3227993)) (node (node (lf 10268893331) (lf 8855355991966666555450) (lf 10268893331) (lf 10268893331)) (node (lf 120410282221707) (lf 8117315071340380995604) (lf 120410282221707) (lf 120410282221707)) (lf 66528306077785) (lf 5756068777307456864272)) (node (node (lf 1319067) (lf 9150666036628746534988) (lf 1319067) (lf 1319067)) (node (lf 48934106488855) (lf 909828284765110314) (lf 48934106488855) (lf 48934106488855)) (lf 2105535) (lf 9298086833846011674640)) (node (node (lf 11289668611578869858322) (lf 1099005860212703327) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 942115) (lf 1044936275599753272) (lf 942115) (lf 942115)) (lf 3211559) (lf 8043744270026546003992)))) (node (node (node (node (lf 1138823) (lf 9297978754052024352796) (lf 1138823) (lf 1138823)) (node (lf 93696104730989123407855638) (lf 9002677715489687502856) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16040911015) (lf 120952453791804) (lf 16040911015) (lf 16040911015)) (lf 3359035)) (node (node (lf 9731956871) (lf 927853678659469352) (lf 9731956871) (lf 9731956871)) (node (lf 1679561) (lf 134148203560972) (lf 1679561) (lf 1679561)) (lf 7852679251) (lf 3260777)) (node (node (lf 84122774184073) (lf 9150503900445091135552) (lf 84122774184073) (lf 84122774184073)) (node (lf 1695823) (lf 9002812830075578630164) (lf 1695823) (lf 1695823)) (lf 8389615707) (lf 7895909104260166680592)) (node (node (lf 12953329817) (lf 120952655151116) (lf 12953329817) (lf 12953329817)) (node (lf 104576584825608357357961242) (lf 134148203937834) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2105585) (lf 837753097467265048))) (node (node (node (lf 13355786375) (lf 7600959364060951412764) (lf 13355786375) (lf 13355786375)) (node (lf 31339772715033) (lf 801715507710803976) (lf 31339772715033) (lf 31339772715033)) (node (lf 1117024664621465800) (lf 1044956067077619804) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3211591)) (node (node (lf 1204243) (lf 1135039055815114792) (lf 1204243) (lf 1204243)) (node (lf 1035941177416278150) (lf 1044936275599491084) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 13724936103172250681444) (lf 3277173)) (node (node (lf 14698111123) (lf 7600977402648716738632) (lf 14698111123) (lf 14698111123)) (node (lf 7583932433) (lf 9002902902068126203924) (lf 7583932433) (lf 7583932433)) (lf 68727329366109) (lf 7084369458605781860368)) (node (node (lf 126456052375686) (lf 111063492804650) (lf 126456052375686) (lf 126456052375686)) (node (lf 1567320846287601692) (lf 1098976173398392882) (lf 1567320846287601692) (lf 1567320846287601692)) (lf 3326217) (lf 9150404799263056248856))) (node (node (node (lf 79791760605869320014209030) (lf 8043744272225569259548) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1531963) (lf 1044909887320457224) (lf 1531963) (lf 1531963)) (lf 68727060930637) (lf 3162451)) (node (node (lf 1243008891927830546) (lf 9150503894947532996662) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 15638012041) (lf 1098993765584617484) (lf 15638012041) (lf 15638012041)) (lf 7986667575) (lf 3359103)) (node (node (lf 120957017759898) (lf 9298239987019668127816) (lf 120957017759898) (lf 120957017759898)) (node (lf 16309248211) (lf 891803990382575654) (lf 16309248211) (lf 16309248211)) (lf 1056887) (lf 8855337954478412857360)) (node (node (lf 11745419407) (lf 111057922941002) (lf 11745419407) (lf 11745419407)) (node (lf 778319) (lf 909828284765143096) (lf 778319) (lf 778319)) (lf 3490073) (lf 8855337958876459368472))) (node (node (node (lf 13624270987) (lf 1116994970222805032) (lf 13624270987) (lf 13624270987)) (node (lf 516143) (lf 828743699054886924) (lf 516143) (lf 516143)) (lf 16040943823) (lf 3391835)) (node (node (lf 12282159251) (lf 8043744288718243676218) (lf 12282159251) (lf 12282159251)) (node (lf 1053962173398221003) (lf 828743699055067156) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 113643749955258445950943288) (lf 7084234350616960499728)) (node (node (lf 1269911) (lf 8855401038958056620110) (lf 1269911) (lf 1269911)) (node (lf 135254360342726) (lf 101162317971498) (lf 135254360342726) (lf 135254360342726)) (lf 2023663) (lf 8855419019271705673744)) (node (node (lf 12282388627) (lf 74769609359368) (lf 12282388627) (lf 12282388627)) (node (lf 1990891) (lf 1044936275868319800) (lf 1990891) (lf 1990891)) (lf 3162411) (lf 9298275989428408090648)))) (node (node (node (node (lf 872488965) (lf 7600896313666168111132) (lf 872488965) (lf 872488965)) (node (lf 135802102669479) (lf 909801896485928968) (lf 135802102669479) (lf 135802102669479)) (node (lf 1908841) (lf 1044956066809086012) (lf 1908841) (lf 1908841)) (lf 3244349)) (node (node (lf 13892706443) (lf 1117004865827602472) (lf 13892706443) (lf 13892706443)) (node (lf 56630687948871) (lf 945853783786012684) (lf 56630687948871) (lf 56630687948871)) (lf 16846332147) (lf 3244397)) (node (node (lf 720660063086346376) (lf 8855365002464456196160) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 113813011087502) (lf 828743701202665492) (lf 113813011087502) (lf 113813011087502)) (lf 16980599019) (lf 783705503087001616)) (node (node (lf 319523) (lf 105013293056020) (lf 319523) (lf 319523)) (node (lf 120410684874907) (lf 134148204101674) (lf 120410684874907) (lf 120410684874907)) (lf 3219847) (lf 927825091356852248))) (node (node (node (lf 13355901063) (lf 9150485866255372320796) (lf 13355901063) (lf 13355901063)) (node (lf 66524816023593) (lf 7453313342881852227592) (lf 66524816023593) (lf 66524816023593)) (lf 136355549880520) (lf 3342663)) (node (node (lf 5570453523) (lf 8855337970971087274030) (lf 5570453523) (lf 5570453523)) (node (lf 7047028807) (lf 115454224334860) (lf 7047028807) (lf 7047028807)) (lf 1675407239156768868) (lf 3408249)) (node (node (lf 8043618171440365453450) (lf 9298077857433082495048) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12396716463577138528272) (lf 1044916484390453268) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 114852675792889672658419804) (lf 9297996761853464100880)) (node (node (lf 57728185999369) (lf 105015709368376) (lf 57728185999369) (lf 57728185999369)) (node (lf 14832853197) (lf 8560235103986494619698) (lf 14832853197) (lf 14832853197)) (lf 3260685) (lf 7527109335172172431384))) (node (node (node (lf 110511187435657) (lf 9298275991627431346204) (lf 110511187435657) (lf 110511187435657)) (node (lf 137451705688242) (lf 945830695786921992) (lf 137451705688242) (lf 137451705688242)) (lf 13429788193594314408012) (lf 3293523)) (node (node (lf 10268876947) (lf 7527136375461634375738) (lf 10268876947) (lf 10268876947)) (node (lf 99740291233317385855918146) (lf 1044956066809085964) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 16712130743) (lf 3539327)) (node (node (lf 270359) (lf 8855365009061525962828) (lf 270359) (lf 270359)) (node (lf 1728661) (lf 91266713354278) (lf 1728661) (lf 1728661)) (lf 1007711) (lf 7896125277042280857616)) (node (node (lf 1433745) (lf 1098993765584724050) (lf 1433745) (lf 1433745)) (node (lf 17181671584) (lf 1044936275599523896) (lf 17181671584) (lf 17181671584)) (lf 3490077) (lf 7896125281440327368728))) (node (node (node (lf 15944059559941) (lf 927847081589604392) (lf 15944059559941) (lf 15944059559941)) (node (lf 1564847) (lf 81371108376588) (lf 1564847) (lf 1564847)) (lf 16040714415) (lf 3244381)) (node (node (lf 14429905047) (lf 9298239979323086733370) (lf 14429905047) (lf 14429905047)) (node (lf 1053962173398212746) (lf 1044916484390076436) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 136905775456441) (lf 7895891089861657165840)) (node (node (lf 1564823) (lf 9150666037728258162766) (lf 1564823) (lf 1564823)) (node (lf 1108003719927611542) (lf 127550328635434) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2105473) (lf 702645107438092312)) (node (node (lf 1089973376620322962) (lf 74772696367112) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 7852630117) (lf 108857557303356) (lf 7852630117) (lf 7852630117)) (lf 3440943) (lf 900805692213231644))))) (node (node (node (node (node (lf 286725) (lf 1134992876326158364) (lf 286725) (lf 286725)) (node (lf 1515669) (lf 666607514460258312) (lf 1515669) (lf 1515669)) (node (lf 7449927751) (lf 945866977925742652) (lf 7449927751) (lf 7449927751)) (lf 3309875)) (node (node (lf 9887797112474035109892) (lf 1135012667535654952) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11806492703664705601568) (lf 1098969576328445964) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 7584194665) (lf 3162467)) (node (node (lf 48929945329673) (lf 8855337980866691924032) (lf 48929945329673) (lf 48929945329673)) (node (lf 59928551710733) (lf 7305712375291212873748) (lf 59928551710733) (lf 59928551710733)) (lf 1153058410315284664) (lf 702640709391581200)) (node (node (lf 4362346525) (lf 9150666044325327929434) (lf 4362346525) (lf 4362346525)) (node (lf 1549304248486510664) (lf 990902974870536234) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 8658034753) (lf 7600761203478323494936))) (node (node (node (lf 1543577607) (lf 7527136358968959959068) (lf 1543577607) (lf 1543577607)) (node (lf 9076653869361651925142) (lf 6789203534629336137736) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 108807751488355205487820872) (lf 134148204101692) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3408193)) (node (node (lf 1140973581) (lf 1080981565829988392) (lf 1140973581) (lf 1140973581)) (node (lf 118211393167559) (lf 1098976173398310924) (lf 118211393167559) (lf 118211393167559)) (lf 16846315731) (lf 3375473)) (node (node (lf 3959660571) (lf 9150548936441364922432) (lf 3959660571) (lf 3959660571)) (node (lf 7583948877) (lf 891794094777925652) (lf 7583948877) (lf 7583948877)) (lf 16846250171) (lf 918813493921382416)) (node (node (lf 56628540153895) (lf 105014500868134) (lf 56628540153895) (lf 56628540153895)) (node (lf 68725718605901) (lf 9002839868166017318962) (lf 68725718605901) (lf 68725718605901)) (lf 3318163) (lf 1134990677302902808))) (node (node (node (lf 40133852274697) (lf 8855355975473992138780) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416639129) (lf 828737105475076104) (lf 12416639129) (lf 12416639129)) (lf 7315742763) (lf 3342667)) (node (node (lf 12013756563) (lf 7379562420672666271798) (lf 12013756563) (lf 12013756563)) (node (lf 7047159881) (lf 134148203708428) (lf 7047159881) (lf 7047159881)) (lf 16980582645) (lf 3187075)) (node (node (lf 33537050976269) (lf 9298086864632337252424) (lf 33537050976269) (lf 33537050976269)) (node (lf 50033618214931) (lf 9003056024455457079316) (lf 50033618214931) (lf 50033618214931)) (lf 141304224719069) (lf 8043645186436697161744)) (node (node (lf 1333122668064743432) (lf 134148203995196) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 16980353229) (lf 1098976173398622258) (lf 16980353229) (lf 16980353229)) (lf 3195157) (lf 7527136356769936703512))) (node (node (node (lf 109961364504713) (lf 918834384642424872) (lf 109961364504713) (lf 109961364504713)) (node (lf 68723570860061) (lf 1098953083654438920) (lf 68723570860061) (lf 68723570860061)) (lf 7584210991) (lf 3539287)) (node (node (lf 3691192343) (lf 8855337977568157040698) (lf 3691192343) (lf 3691192343)) (node (lf 129206509478091) (lf 134148204101644) (lf 129206509478091) (lf 129206509478091)) (lf 16577650871) (lf 105557613084712)) (node (node (lf 188431) (lf 9298122895628379537484) (lf 188431) (lf 188431)) (node (lf 1761367) (lf 1098976173398310954) (lf 1761367) (lf 1761367)) (lf 2105595) (lf 7896134284241535614992)) (node (node (lf 1974417) (lf 1044956066809110620) (lf 1974417) (lf 1974417)) (node (lf 876647) (lf 909828287046959160) (lf 876647) (lf 876647)) (lf 3490079) (lf 8043708241229526974488)))) (node (node (node (node (lf 155659) (lf 7084369465202851627036) (lf 155659) (lf 155659)) (node (lf 134152768077972) (lf 8117233999950018412552) (lf 134152768077972) (lf 134152768077972)) (node (lf 15638257863) (lf 115454627168316) (lf 15638257863) (lf 15638257863)) (lf 3473719)) (node (node (lf 5301739535) (lf 1080973869248479272) (lf 5301739535) (lf 5301739535)) (node (lf 581699) (lf 5905924108) (lf 581699) (lf 581699)) (lf 17248952553) (lf 3178857)) (node (node (lf 84626873552489231146975240) (lf 7896125303430559924288) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 59929625468941) (lf 8117369114535909539860) (lf 59929625468941) (lf 59929625468941)) (lf 2056315) (lf 7379400270195359711248)) (node (node (lf 10805813393) (lf 1098953083654496264) (lf 10805813393) (lf 10805813393)) (node (lf 1794139) (lf 115455969345578) (lf 1794139) (lf 1794139)) (lf 2105597) (lf 9297861658262689251352))) (node (node (node (lf 9597689991) (lf 9150449837458353291292) (lf 9597689991) (lf 9597689991)) (node (lf 35737953558569) (lf 801715506368626696) (lf 35737953558569) (lf 35737953558569)) (node (lf 132506789404873) (lf 120953527566424) (lf 132506789404873) (lf 132506789404873)) (lf 3522881)) (node (node (lf 9731956873) (lf 1117012562409111592) (lf 9731956873) (lf 9731956873)) (node (lf 127008023109831) (lf 945857082320945164) (lf 127008023109831) (lf 127008023109831)) (lf 2007157) (lf 3178869)) (node (node (lf 10537361547) (lf 9150666030031676768320) (lf 10537361547) (lf 10537361547)) (node (lf 7583948817) (lf 81371108704276) (lf 7583948817) (lf 7583948817)) (lf 68727732084845) (lf 1080943082922639376)) (node (node (lf 100067236438150) (lf 105014501408806) (lf 100067236438150) (lf 100067236438150)) (node (lf 1567320846287716428) (lf 990889780730888242) (lf 1567320846287716428) (lf 1567320846287716428)) (lf 3227913) (lf 7084369463003828371480))) (node (node (node (lf 79791760533807327459983364) (lf 8043708243428550230044) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16711688377) (lf 945830694041911304) (lf 16711688377) (lf 16711688377)) (lf 137454927306954) (lf 3244369)) (node (node (lf 1220629) (lf 8855337975369133785142) (lf 1220629) (lf 1220629)) (node (lf 15638012103) (lf 1098989367538040844) (lf 15638012103) (lf 15638012103)) (lf 2023543) (lf 3416479)) (node (node (lf 85837127663781805736280084) (lf 9150566955237920948296) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12470512453668770955282) (lf 828753594928267302) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 140754468946140) (lf 7527172381168909221904)) (node (node (lf 1433647) (lf 108858899685446) (lf 1433647) (lf 1433647)) (node (lf 14832738461) (lf 9003056040948131495986) (lf 14832738461) (lf 14832738461)) (lf 3326229) (lf 9150449835259330035736))) (node (node (node (lf 2885787659) (lf 900822184887795752) (lf 2885787659) (lf 2885787659)) (node (lf 532543) (lf 1098953083654602760) (lf 532543) (lf 532543)) (lf 16175194343) (lf 3277145)) (node (node (lf 10268893319) (lf 9150503897146556252218) (lf 10268893319) (lf 10268893319)) (node (lf 129207314800843) (lf 747678909252026388) (lf 129207314800843) (lf 129207314800843)) (lf 66528306077753) (lf 684626310882066448)) (node (node (lf 1319063) (lf 9298239989218691383372) (lf 1319063) (lf 1319063)) (node (lf 103367511432038939215151126) (lf 101160975794218) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2056439) (lf 8043744265628499492880)) (node (node (lf 11289920813158002606098) (lf 134148204101727) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 106994141370981130044981282) (lf 101162318233656) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375401) (lf 9150548914451132366872)))) (node (node (node (node (lf 1204359) (lf 7084387479601361141788) (lf 1204359) (lf 1204359)) (node (lf 93696104730989123407757334) (lf 747672308961034248) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16577781927) (lf 127550328864828) (lf 16577781927) (lf 16577781927)) (lf 3391803)) (node (node (lf 11745239183) (lf 963882476215304232) (lf 11745239183) (lf 11745239183)) (node (lf 1671368) (lf 828760191729549324) (lf 1671368) (lf 1671368)) (lf 7852679219) (lf 3309929)) (node (node (lf 101715094462601) (lf 9298077853035035983936) (lf 101715094462601) (lf 101715094462601)) (node (lf 5302214727) (lf 828743699323617300) (lf 5302214727) (lf 5302214727)) (lf 8389615675) (lf 8043483056850111528976)) (node (node (lf 1319065) (lf 7248535564) (lf 1319065) (lf 1319065)) (node (lf 104576584825608357357895706) (lf 120953527566378) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105537) (lf 864774695634141208))) (node (node (node (lf 11208351879) (lf 7896107269240841109532) (lf 11208351879) (lf 11208351879)) (node (lf 66524279136297) (lf 9002812823478508863496) (lf 66524279136297) (lf 66524279136297)) (node (lf 136355549880550) (lf 9003056064037875679324) (lf 136355549880550) (lf 136355549880550)) (lf 3227975)) (node (node (lf 1543675923) (lf 1135043453861691432) (lf 1543675923) (lf 1543675923)) (node (lf 1035945575462789254) (lf 101162317971468) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1675407239156768882) (lf 3309941)) (node (node (lf 12550627467) (lf 7896125307828606435400) (lf 12550627467) (lf 12550627467)) (node (lf 7583899665) (lf 909808495837659156) (lf 7583899665) (lf 7583899665)) (lf 68727329366077) (lf 9150404794865009737744)) (node (node (lf 31338833174537) (lf 97863783145522) (lf 31338833174537) (lf 31338833174537)) (node (lf 1810651) (lf 891810590002561074) (lf 1810651) (lf 1810651)) (lf 3178765) (lf 9297978751853001097240))) (node (node (node (lf 79791760605869320014209028) (lf 9150548916650155622428) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 33539064487979) (lf 74774038937608) (lf 33539064487979) (lf 33539064487979)) (lf 110016824881924623630630988) (lf 3195219)) (node (node (lf 1243006692703223812) (lf 8043708257722201391158) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 127556839325832) (lf 127550328864780) (lf 127556839325832) (lf 127556839325832)) (lf 16712130803) (lf 3383707)) (node (node (lf 120956816408724) (lf 9298276015816687157320) (lf 120956816408724) (lf 120956816408724)) (node (lf 1089990970954113170) (lf 91265371176998) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 1056863) (lf 9150485859658302554128)) (node (node (lf 16040452263) (lf 115455096979538) (lf 16040452263) (lf 16040452263)) (node (lf 2097372) (lf 945857082320977976) (lf 2097372) (lf 2097372)) (lf 3522841) (lf 9150485864056349065240))) (node (node (node (lf 13624369291) (lf 1135009369000722472) (lf 13624369291) (lf 13624369291)) (node (lf 1581247) (lf 81367887151116) (lf 1581247) (lf 1581247)) (lf 16040943791) (lf 3490139)) (node (node (lf 14429642899) (lf 8855401027962940342330) (lf 14429642899) (lf 14429642899)) (node (lf 981897982156300426) (lf 81367887331348) (lf 981897982156300426) (lf 981897982156300426)) (lf 113643749955258445950812216) (lf 7379382255796850196496)) (node (node (lf 1269903) (lf 8855419053356566134862) (lf 1269903) (lf 1269903)) (node (lf 118211594469526) (lf 111055640952874) (lf 118211594469526) (lf 118211594469526)) (lf 2023615) (lf 9150566924451595370512)) (node (node (lf 16308953267) (lf 801715503818178568) (lf 16308953267) (lf 16308953267)) (node (lf 16242262246) (lf 9003056044246666379320) (lf 16242262246) (lf 16242262246)) (lf 3309867) (lf 819740897712603164)))) (node (node (node (node (lf 1409359877) (lf 8855274910680699322396) (lf 1409359877) (lf 1409359877)) (node (lf 100617327796375) (lf 74772696612872) (lf 100617327796375) (lf 100617327796375)) (node (lf 66528037642313) (lf 120953527566396) (lf 66528037642313) (lf 66528037642313)) (lf 3277117)) (node (node (lf 11745222791) (lf 1135019264605519912) (lf 11745222791) (lf 11745222791)) (node (lf 98531217821735768226848834) (lf 97862440861708) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16443662547) (lf 3260781)) (node (node (lf 828750302635278484) (lf 9150512907644345892928) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 130855776895118) (lf 8117396136133673811988) (lf 130855776895118) (lf 130855776895118)) (lf 16980598971) (lf 819734300642836496)) (node (node (lf 352291) (lf 105013293449236) (lf 352291) (lf 352291)) (node (lf 1126020867820241050) (lf 828760191998033970) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3252619) (lf 963853888912687128))) (node (node (node (lf 13356032135) (lf 9298059818845317169180) (lf 13356032135) (lf 13356032135)) (node (lf 66524816023577) (lf 7748461248061741924360) (lf 66524816023577) (lf 66524816023577)) (lf 1925227) (lf 3162443)) (node (node (lf 10134659219) (lf 9150485876150976970798) (lf 10134659219) (lf 10134659219)) (node (lf 4899528713) (lf 5906071564) (lf 4899528713) (lf 4899528713)) (lf 139104933028083) (lf 3424633)) (node (node (lf 1286173) (lf 7896134315027861192776) (lf 1286173) (lf 1286173)) (node (lf 1513271052682756112) (lf 81371108933652) (lf 1513271052682756112) (lf 1513271052682756112)) (lf 114852675792889672658419772) (lf 7379562399781945344016)) (node (node (lf 1333096278779019272) (lf 101162318291000) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 16980353243) (lf 945853785531105330) (lf 16980353243) (lf 16980353243)) (lf 3293453) (lf 8855274908481676066840))) (node (node (node (lf 83572548509830) (lf 864786790262095912) (lf 83572548509830) (lf 83572548509830)) (node (lf 1126004372998078618) (lf 9002956938666584981512) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 13429788191944845590604) (lf 3342675)) (node (node (lf 10537345173) (lf 7600923351756606799930) (lf 10537345173) (lf 10537345173)) (node (lf 99739700883462732043010058) (lf 120953527566348) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16577880279) (lf 83567380332568)) (node (node (lf 778273) (lf 9150512914241415659596) (lf 778273) (lf 778273)) (node (lf 2007261) (lf 1098969576328626214) (lf 2007261) (lf 2007261)) (lf 974959) (lf 8043699229632225706000)) (node (node (lf 1974447) (lf 120952655151192) (lf 1974447) (lf 1974447)) (node (lf 2097312) (lf 101162318004280) (lf 2097312) (lf 2097312)) (lf 3522845) (lf 8043699234030272217112))) (node (node (node (lf 42333143965709) (lf 963875879145439272) (lf 42333143965709) (lf 42333143965709)) (node (lf 1581121) (lf 1098959680723648524) (lf 1581121) (lf 1581121)) (lf 8855513644349823500462) (lf 3277149)) (node (node (lf 7896026202252887867526) (lf 9298276008120105762874) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1679437) (lf 81371108556820) (lf 1679437) (lf 1679437)) (lf 141303956283625) (lf 8043465042451602014224)) (node (node (lf 1564815) (lf 9298239990318203011150) (lf 1564815) (lf 1564815)) (node (lf 66526426882121) (lf 134148203708458) (lf 66526426882121) (lf 66526426882121)) (lf 8658067577) (lf 6862891440528599253016)) (node (node (lf 1515699) (lf 990866690986311688) (lf 1515699) (lf 1515699)) (node (lf 1892455) (lf 990900775847247932) (lf 1892455) (lf 1892455)) (lf 3457327) (lf 918820090991149084))))))
set_option maxRecDepth 524288 in
private def p19716 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x74a2d0c6a50b411b7628a83948db7036400780868db3065c1ef45f98bf217a236bc02f0062060236ac03104451b3e0b5868c8d9b11c419046c9802a017a363c47109211b0e153837a8d83068463c4167846e059a35cc3830d851aae00f8c728d230ff462f468584ea324a341c7af0f6919de1378c7c8c630a3c34841ed834207b2144c26f0511074613a81d08393067c0e441cd833e07320e5c19f03950a7e147829e854b0a3c152421784e6085a0d4c19d0351074e13a81d285c30a4417041f1834207c2142c26f05090a0e1378282850309bc140434d85260d32150c28f05410a8e14782a286930a4c1a4434b85260d2a1cbc3d1072d0e4e1e883928bc718c42f1462f8c6218ba308c6310c21180e31886028baf18c42eb416b8d0a05aa2eec6850bb9192634286488c471a1433b45c38d0a170a2eac6850ba9004e31180128c43188c31045c18c4617022dac6230b69182631186088b4b1a0c2d246818d061a02338c6830ce1194e34186528b7f1a0c2df465d8d0619722ffc6ab0bfd17ce35585f28cc71b0433146b58d9e1b3233ac6cf0ce9185e36786168d131b5c34445a98dae16a2330c6d70cc1185636b86148c171b5c30546a58d4a1ad233fc6a50cfd19be352866e8c3f1a9430f467d8d7219f2327c6b90c9d187635c861c8b771ae42dd466b8d9219aa326c6c90c991a1e36386868b331b1c2cc46558d8e19522b2c6dd0ac91a3636d85648d171b642b246898daa15921f7c68907dd1a1e34383ee8bd31a341f745e78d160fba0b5c5e702d517962f2816a8bc717a40b545e18bc605aa2d4c5e102d5004e2d480128b4b169400945a18b42004a2ccc599002509661388258872b0f441ca436f87a60dba1b8c3d306e10c661ea831885bf0a4416f42e385220b8a16ec29105b90d3e149834e995f09e46574c838892320a636c4ab18d933060c8815898d309c46344c63851e318a060c2790181076613e81d8844b09ec112422984f608a2115c27b0455097613c825c84b709e412d422384f6088a113c27b044d312e13d8c4a997f02e40f78c7701b1174e36085d28be31b042f846658d0a1992306c6c10c1932f632281ee9977173435b409f813e026c00d43db87860f6a61ec137187932e650884908f6332e43d88799046221923d8c23b0f6132e63e288c7046a21e265bc0f3194d32d60c38263024e053a659c13901260602658c14f0bbf18c42ef4caf8a3e0972656c41108752846237846d07ed218e13d80f104451afe36086be8f5f1ebc431879704661e4a431c23f0472218a3d7c241046e08f43d74a0f94aa28040a38a1090d321a4507814b029a27c2507ca0f028e27fa655c411086d21a650689fb0292294a3dac8690f6932a62c6854a994f138c156837a994b138c1bd4b59832e047a576c7d7008a1d5a541caed1506051c5ac425f84f2097a651c03300bd32860cb83da8bf3188c2fc4869994208ec11888689943221411a88ca8f6b1ed43d2822f0f9d327e00b805e993b00cc0da4c9b882e10542bd41ef834207ba477c9151092098c4774c99888e067c62b47b18f6208bc3e24c978d2e16ce34185b2992b10440d84c93811a074a130c27904c104c6098815499233224647447b88f611dc1fb4c8f833e01bc0e64c8d8b2a0f7a53cca79021a041c53a4a799562041453c4c8b888e067c0378c7b039a322632d85b6990f03cc1bc4c8582da05d408e4c83833e01cc0e645cd8d061732640c48f091a15ea2e7c6230b9d31fe1f883f30a5530fe20c8c3e851b09dc2cb819b051931f62c1828498f701bc62e4c5b87fa316a63cc4970172035c0f78c778c0a171263ac51b0b1615ea637c59718dd140e27e85030af531ce08380d698e3076403a80a305f11816363860498df066c1ef4123813202ca090c12102de048a636c0cb06ad085613982148bf718942edc6d70bf505fe0b9817f0165147636785da82cf134c0b3451b8a3a146c1fb463b814618ea1aac52106aa0e7a635c44d07ed059e13981a508ce074c0b3821698d31464095825898cf09e4293846d0af505661e283da82af055c0b6815898af0fbc62b845e98cb08ec11a88c898c7102401682a48b5b04cc00d450d8d9216b2284c50d0ad214222a4c58d0a91318633086d70ba1317e29a830f08bd317600e830d0156020a62dc53708bd31661f78c578d321b1c3434c55888a116a629c44708b5314629b83e28d3b1ae434e4c4f8a6e12ea626c69908b5312e27380fd044d046608c81150301312605d80d8988f139c07e83788b971a942e5463f8c7e1b1c2db4c4589f613fc2bd46c381d21344089846189f211762ea86850d85002618080088437104410d803b03690f8e23083e308b931065988209162d0306293825c817f030405f81808c8b181436386ae8c7711f418f455388fa0c8a2a8c5510ace154a004c009000619122fac6830c7517b62f685f48c671b1c31f459b8b3618ca003c007000a310232dc6c70be9184e31a86408b5716ac30945a38b46196a621c00900021a4620182a28b3b16743484c4184ae125c0f846358b3a18d2322c44505c1190e32186b90cb117b636386988bd71b242f645a78b4e19122cfc6c70bd503ee34e859f0d6612ea07bc0f701f6006a077c0f901ea006a076c0ef01da006a61fc03f03690a1e1378286987b15b42b38260987715b42b3813104bd) (ReplayFast.packedGroup 6 0x37c634584f88d531afc3544d7d9afa03626f7c497017207c26e8c0b91bb90e5e2c183968bf30a442fc45fb831a17ea6e4c06f1b9136e61fe8dd09af306dc6bc4d9d86fe36e26c9c3fd1b25365e00e8d969b330fe46cc4d2f831234ba638c27d18e135ae0108d9c93570fe46b5454f84ea26aa28fc2670a9d0f1e28f83c69bdb0f041ec4cdf830e337a6f5c06f088e072a174c2e9013a0c72692c4e71a4937a6205840d0af5085626982148bf70a042fd86849bcf063c04a81809bcb09240d84111831604426f1c187031a062c37646598cfa19626f0c47507ed34561dc8d148da3162c2824397874e145469389450da2056c1cb4ddf899614226eec49703dd376e32a834c9bb30da46af424b8496047a65ec0b9092e32f44d44d5d817635726ebc50d0b8d375634784269ad3067c1fc8d689ba711442134dd18a6a12ca4d3c447134d373e05e81f09b9b0c5c6e34009857a00226e5c03300c937260a680868d171afc3454dc7805a10241514c49892a370462446b984821ae26e2ccf50a7d1536266854c9b87035c6e0ccbb0975074604881d09b7f16ec2d74dbd8b120a0a6ddccf50a8136e626880e90b0e08fc14486290ba6198c35f81131b6f0dc416284f89b6b14a409d82609b6709a413387b899f3160c28a8cf899b700fc66d4db18172125c06b8c7798ee07c266ac16d19a936be2c98c7891cb0fec4724dad8b9a197406b8383069936ae06c8da98b9616f26d3c6550b89369632e86069b4716442828da18aea12426cfc4ed070d36760a38c489b3712cc22a84269b330c34243845a9b2f0c3405580889b2b01c418380829ad711142438d6a9b2301c42228d909b27313c0a386b70b9a31226c8c30705c1363e09b825a9b1b337c2d486249a1f061c6874d8b817a12641a74d89801e07c26c3c62f0d893616352869e9b0707c430485e88c37181430d4d818b0e13dc362862f051135fe2c382889afb16642e24d7b87e610ea6bcc029020a0132627c495189d310e0f384388d23111c348461380a2325c2144009862e00243098c429aef100c21449a787f2100c15e8487085233cc22d45738c260b820bfc573134e355c2bc856d04fa09dc0bf849103d135d66b085f70b7e358a2fac27d04ee05fc0f445e78bea179a2fcc4490bf2320a6b9c0bd0b31117622e81109ae300ac0294d6f8b6e02026b6c06f010535ae180845a9ad3111c34349a7934e15ca6b3c44905c135964d489b199761aaa4d4c3fb135126be15283e9069926b62d1863893570f54048816a9353125c47249a784f609f464a499b88060a7a4c8c035056d0b8e039844905c5239627684b8902f0b5414b46038c061592406c0d7197612e22b9c8e5133626442b982790ada05cc0bc89af135a054c4d38147102e20344d5820903fe26c42a589a90a6e095c4114817935a26bc2b982790ada09dc40b8257135208144d8854b0a6e20c2406c9ad0ae609e42b6880d045e1fe412b826513523594403480d935a15cc13c856d04f6203412b8265135220546b2c2050a9523962b982790ada09ec13b820d040e080c4d889ab135226b44d7854b134e14dc12b88c510ee08bc4724d6380de021a6b0c257191f111c6474d5f893202f41a64d5d8212035a6adc497097135662b685770a09355e13d827d1aab00cc0d74d39870634e26a9c2710a2e1a22252c4a90949354628b85429a9f01fc0c281509a9b165463c4d4b8ad20dea6a4c3df1a8f05c418f40f381e604726a2c13b0a520e7a6a1c5930a0d350604980950035317e1e2859318bd153e093851704b10f1e1e3854e9a13066c684454f8b1e153a69fc4e5045534f62c983de9a77135407582169a7303a4268836e8bbf0eb413385de9a6f03bc00d81f5044d34d611c80e71a67134c10b4bf997f22fd42788c3897f313b42798bf8818b032406281809a630d441ba49458b0614541d38cf88eaf1d5c6988953065e2512698c32d066e25f23abc7790ed60cac3ab4d2f808e342a696c47d01460c8207fc0ff0301185e30b862681bb037400d4d2b86a20de2694c0470225349e28a85428c3318640a74d2581fa0dea308c6110ac9348e07584d50d9d34862b3856b074205dc18f46198bba18622efc1270a2e177c0a84d1f8b9a17da68ec351188d16962d285f69a371b5c02f4d198b1e0f5a68bc59507ad345617283d907ae05b42b383a09a2730fc16b4d1181e2047a098c3c5026131ce2c78c7282b306442ca8158872f188c1cb4d0f850e34360a883cb8bba18b2097c58f079504b6096812f0035342e07381129a13165c1ee4d0788be34162e086a29a07137c2bd44a5894a15ea0e8c46b03a1340601a806099ff163c1ed4cdf84d2337a67ec57503b133ee2c18cf9850e33de2a18cf58d6a189a679c59d0d3533c60f582588bab0a142ea811299df03bc1144ced81e2089a2efc5430bbe1b4a675c17102f60472674c0f10451339e15483f699cb00cc0d9447388e61242671c41103653386074811299bf160c14343cb83220f2c1ee4cdd8b2a331a66dc419056d33661e48cd783220f6266ac1770165334e1e08cd183320f62667c1290756333628a8396999706441e283d899930b9431d4cc787820f5a662c57506f5330e0c38c938b120a1a63ec19907bd1ab631786ac98f306641ee4c7383320f6a62fc19107b917562ea862c8f6b078c03347af88d6)) (q (ReplayFast.packedGroup 6 0xf441e980bb06950a8616782a089270f544f282c70672121c4f7441986c227bc74f835d0926351420c8481090e27b44c8829507aa0f441e983d707b215a42b5859302de05c421a8379081e26ee190897293230f541e883d312b6258414b83d9054e05bc1bb441986ba124c6a28e9f07a2106468b896888330d742498d4513ca0f4414a8999083226ec4c7899113da0b1c68b894c93770f4474c80ab129a35343a9499186ba264220cc3d507a2274415d8941083225324c8c40f132200d421d806509b6321a249c35d13ba27944f78e9f07aa124c14a899913763a8415d8e99058e27444c789ed05a70b4c19f80a51ce10b4e24082d29d430d7474f83d507a60cec19c80a501561204243898f13da10e42058067081a39d4643893e93770f4432586551b16080c4dd449389260a5a4e3c5950d8d124e1ae89dd13de3a7c1e883d31d42195c1a48493138d3a8615c8e9f07aa0f4c31a864d0672121c4f68817059e263c150c9d100560a824e3c9dd13de27ac1e883d30696362c05a89bb03fa271c2a88c470a76259a74fc99906160d844f54e9d82020e244f24e9b87aa0f4c01180350542274274cc2c913c907be24c81ee885713cc166842a80a300740284ca18b26328274bc03300c5380e13d84dd0af511861c284608d73062402286b8856b0e14701403f807e0ad274acd4707b13a4e0cb83d89d2310b41fb44198b2a11c41ee817106410ad620c82b49d1f0fc421d4e8d8ffa01143c144a7894e0eb41d38854894f25844b383ab1085128e25384a30af50df626f857b094e0df2745c411036912763e9874f008a222224dc49d093615ea744c497017a37746d2834c9d0f10cc24847af81221eba742c46b034a1a1226cc4d909ae0fda741c2991a593a06268838309f139fe1e183d68d870a9c361817b064118fe6ca863f1b21381e07483831c0d34a60c48d288aab15541444e7d8862146a73dc2f1064539e61f18d05000512fe25f86d080af136c1bd405580ae000402a4e778b260f5a67ec59307b9180e67e822a856700e415941d387aa09d4235860303a539d6031802f006a0c82739c2b700720c7a738c03500c524862b3856f0a0d237e216851a81b7065c69e40d581b6001406a42d3881e0b4c21c47f984ca1fe2414c82911be099c4904e538ff6221c133886c90b7099442d4d79803e35e2627c3fd189d364e0108d92942306245084e1d89be3872708c4df1c210f6e0cb83da9c03164c63e4dad89ce3802697c4191a5d360e0d08d8291ab02ec6d648c79ca62354463891491ab08bc11e88d49cdf39bc1a048c7846e2322432c8651ce208dc11e88c69ce3234411789089cdb0c341808aac9c9f393c7388e6d122939c611e82410f8d39be326869a9cdb08ec3f14e6b802e0192734c1c51ccf17c4314487190e21ffa732c91311da098c423487190e2098c43d4e6388960bd2730c2571b61397e08b81809cbb00cc7264e5b82ea0e7a1cec077073a04f2721ce43106a20ec19388328247066409146ad8d5a38f2432c879112208cc4324e5990f2224411f8798995f07cc6574e459c8a220a72bc445088e2db24f9ca01037227ca433c79b10f608c44334e5581c20482729c89d10f608cc4334acd861a0c045664e5198f632246f54e3b969e06ec5ee46ad8d5a38ea04bc0970165044e02581129b3b062c6ce4d6780e6359a727c79b113a08fc43d4e4d882a06ca0ebc41503ae06ca725c495092e28b2724c00d009d391e24a84ba9c8b21cc13188029c83098c7204d07888e01bc68380829c87390c198832b1081390e423832510a139060938d0e9c7f2adc1818be69c7b162414446a98d52122a71dc589091538e60838b169c6f13242834e358b12122c3568c929c6705bc0bd80b291ff145409483ab072921760c581870f19208642e826504d2208242ec85d04c623fa718c70b0e991ce60ba817b00f203b20d4c02d03511c2e385870d04ce1ce2717c3b71a1138b622a8d508cef19dc48b470b84ca09a4385454d8ae215ac1e1854c9423062c0c1870c898715c42618a109c570f2c7124dff9bfe0f7a714c5870b0a1d226e7c4971b9d389e0f98d8e9c4b161c1424e2384ca206a479c26311e537de13288189953161c6fb441388260ac2470c931105a099c47044c3898632a247cc129024e23e217cc44b05f1175611f85d49c4319943164db789a203a422ec45d09f119de1d589108817102c21c45d581d213441c2818b0b0e09a433b85d50c52198c35f8db69c3f049c2a7461b8c3609aa07cc227044a03e40d94e1d86a60de270dc4cb1a8538660f9825e879f0f3c0ab4e17881610da30cc51f04ce049c30c4de188f2378214dc38303120a6a70ac4ab07ed02161198084807b00f41154e1381ee0dea708c35306e9383e0cb8c8c9c1b03a42ea429b808e0a6a705c0fd045538262b585750a0934ee01a831c8c2309cc26a86111a7531860b6839e853703a414d8c6102250a6e1c280e90536381e26883708d7b1ad435e4e058c1a085a044c02b011235da701c4d3047213e2063c0c70301380607e822880c3005c0304dff82de0dea6fec16f07bd37ee0c382690ced19d633a86269bf309043e645d583161752697c03f0365118626984611a5d37de1428d8709f137d600a80649be700cc018822a992f0e0c6704089992e0142042c4d309f1000e04480030109) (q (ReplayFast.packedGroup 6 0xd943f68295019e05a44a4429f87a60f444c283870b2a2604637892312c20cd43b78ccb0332129c22e83d882cb0ec463780570aba0f541e8815f0aae05941bc8c8702de0f6469e83df074a165414f83c506a6246c42787e712f225ec4bb895b047e09a422a828599ee0a121a9c165053e015c1ba82a7052d0a7e02b837902de37b20b2c0570ad20f7c0b78377032e0f5c1d28cc118fa138c26d8575076231bc1e883c102ca0a9c14f83ae82cb0f541e8816502be155c48d884f0ed2256c3f3897912f608fc1348d4f055b0f2c142429f887612420b4c23f070a05a202bc3d107a6015c14f83b113090a7e63783d307a2015c4918055053e158c0af83870b2a2604665885504d20ab429a8e34855b0f4c02b83d106a60e1c2c9859518de248c156805508ba10dc4f3445d87a60f44665885504d216544c0855d02be0f044b0845519f50e1e63783d307a2248c1eb8c7d19820e943b7885504d20e1c28e862719bd0e1e1e883d302ca353c663896080af0d4c02b82a707aa0f441c3897b0763163c73f438787aa0d4c02b82a707a20e1c14a895a870f0f541a98057054e0f44665884f18de246c134838703321da40b2855700fe0eb4687438787aa0a9c1e88ccb109e31bc48d855d02be0f646468cff1bda0e944bb897b0ce611544c640578762332c63783d507a205940af816f02e206640cb837b00ae15a42ba83d71cfe331c19083a512f6256c48d89790fce213c3b48269047e38ac6a742ad86e60f7c2b58d3d191a31bc1ea83d1052a33fc1c38ca7055a32dc0bd80fd0642235c4ad891b12f61f9c4bb823104a611544df438787e60fc41ea83d107a625cc1ab82a900320bec18d437387aa0f441e9816f02e2329c4b982a908f20c821a9c3d507a20f4c1c3837307823a4c1eb83d90ad215ac2c9859502de06641a9845d086a103c65289ba88bb01544f082c90576262c68089cc86a70f541e883d3129225041a9837b063e0abc1a5437387a20dcc2ca83af03320ec61ac83d886e70e1c63783d107a60f5c63e8cc107be39fc1d283af02e611741d8847109460c7c190849306660dcc4b0449389460f441e9876f06e70dcc1578c6b0af511761e881650aae24144a8893910721d4c134807f1a1d0ec61ea83d112b60ccc3b443af875e25341d88938875f0ebc3ba83310ebd0ebe199833712d10e1e0b883d907be16541e083d507a20e1c1d78941127202641d8c3350ea50ebe1ea83d106620cdc4ad80990ebd0e1e1ea83d112ee25344b4809906661dd21a5c2e707ed0d260bb83a2867f148429283f6867711c418f41698ac2057c0b4855708b90b7e04c832085bb103426f83f685a707746974055853e015424382d305ba0b7c19f835906750cfe16e899a86770fec4ef863713950b7e169833b05bb0af416389c885a70a7c02a848707aa0f4c16982dd05be0c241a589d7058e13b419c864f070d0b761698055053e0cec15c82c7052e275c17f831113a60d2432182dc8677015414f833b13ae0d2432a86af189e270219dc29f09da015424383fb075e19bc33586950d62109c1f484b885bf277c163849285a70a7c02a848707aa0b4c163899900aa0c34184835913290b4e02a82d306120cea169c993053e015424383d505be262401a82d106b2277c169867b0c9a0cfa16fc29f00aa0b7c328867f05a60cee1ac89de85bf0f5416f405580aa278a16fc2cb0675015602a82c7053e0ebc334866d0c66195433e834913b6265c17f83d105be275418889e906ba0ec40a489a09323028400d464f8c9e19b2249c9df13b20ebc2498348931b09a467d467387aa0f44153835112b50cee055833a80ab278c4d2829f07a613b41c386690b3626444e78055131a0b4414b4055853e26941e984ed070e19ac35886690caa0d244ed867306ba26844d489b90b6a041c02a81bd03fe26fa02ac0550156265a4d2c2b9052d190632686409337121c1ea83090a6a0ce4326869b07c5266619c86510cde0eba4c7c3b71d25196601a82d100c918de201899109da166c6ea45a385a239c220cc0f706ed0ebe1e98d9e85bf0f541e882de871711146264349892a0f441e9834886970f441e9849505a619641a442d387a214d41d7429f85a60ae414f82ff052d0b4e14f82ff0832269416988170696263a169c2d3131e10644d2834b871627744f283d3020e0e241a584938caa19a21c5c999053e0c2c1ac89ea85a727b414f82ff0832269414b82d313ba0d644f5830b13310b4e16889d1132226b41a5429f85a610644d285a3131e0a7c328866f07150b761ea83d1088a0b721c5c3d313ca0a860838388853f0a7c24989ec853f168c4c782d307aa0a7c31b864f067602ac4cc429f8b46263c16983d507a60a842d1898f05a610644d283d507a60a7c24083390ca219bc1c58cad087626cc2078c6313a10e2e1e984e913ca041c1c5429f853e10e420789d08b470b4c1e985a30c9619442cd866f1d3627bc4f682d5133527be16985a30c96166c74d86510cde0f4c4c889d105a2266e74e806493230f541e9899a8b470b4c1ea833906761204052849313da0b5403380db08790a7e1ea83d3053e0ffc21c42df80e20b7a169c2d31d32263a169c2d313310cfe19f80a500c50b4e20c89a50b4619444f282b907aa0b1c15d89ed05a627422d1c3d10b4619fc1a589dd06b227ac0a483b08697) (ReplayFast.packedGroup 6 0x3064147802d0b4226a210cca570066086465181dd035d08661048c27048e081c6e58b2f04320b54611421984322ecc1088cbd1831142e26d850a855b061c13182ad1969003e26c8506800b003c002808293b7121c629438b8d0e0e2a4ecc4090d0d275e083864e93ab12546b449d3995608aa4e8c1df1955273e16189ac937f00a4323c0ab009d173e2e78646935b0da44df89ad1abd273626585069397104421c49c987e233924e0c069003526fe1b48c62937712ec1f58c5a9367107c21188049343268441f49af83ce1d92334c02b0cd126866fb88248eff36cc3bf82650f01266e08d8e5e82d303840b449999a5e3492334c369020e02ec1c486690b3619544d74997892e0ff429b844709761abc32d86050399265604e80a101b9264e2c18e40931b13441bf8ca89317136c28348dd8a2a0eac46e4989870638324bdc3ab12f5261e2c98d48930b05c41ef4983832e0472294c07f0ac504ee09d85291c3126061238d10879b0f342a846dd825209a436e897b0cf20424658497b82521b7433a8dfa92f334bc31d803e92ef0b3c14b40018002003406b45e78bce0a8a4b9c58108aa349a4b5c3b707ba05bc69549698d2236146dc496199e6109a491c4711245256e303865306791b0e2c98cc689af092436141f581ea07d225fc4d7097d18461e986108bf3067c2fc40858b0e02124a8c15903d1253e0c38cfa9293165c36c493f879a3462491c5911d0d246e0c68e3c91fb05c4646410f8312011408748f587820d9223bc47703b11b46263856f1cfa1b42470c591086632e246ec5831b760a0a46cc5230a4e3a4246bce4b146e126452f485b866a0c9c37d451384de04a46c645118a2614441f748559b7e013a27bc4d3046613da427c421195120e62c2841f00ad207e0c58e3c901b376c357456384d2158a0a7c1870252053a3f6c5150b0615023f3c4dd1a851dde30b851e8eeb13741124637963a080c5d0422383e60894111856f0c6d1dce2c58e36835310240d4476f8ade152a3afc58508421ae21edc58f07b51c56238831a8aa7028c2a946c383e6129a358c241047a1f4232fc335064e1ca231ec8e10c7a207c13488fc8c7b098c42d46398aea15ac285427d84fa026c2dac077030112ce39182330e3d073612b8d8903990fb670080db00bd034e26d837880f7139c705401186d2100c14784ed092a01ec008800d054a18e42cd86350d4a1a3c1f78dd3096501ee24a840307fa0da4276834d0cae19542ce86af1b35004e08380bb0526008401582c306d2197c1f683e9054a18f42e785b50026034c03d804e8cbf041c05d802100560da41a6865f0b9e16d4069807f009d0f5604783d50c5218b42e985c302d6043c056c14101591a561318cc28cf7117c2f68c828ce7049c13381508cdf08c4685466d8bda3582328c4a503f9193e24a80bb1019190e0ea81b28c6f05d412f45638b0604a41d58d0e8ac313840fb822a8abb160471641ef8842071205ec0bd03dd155e2ba8e5d0451148611e8df88a3b1fcc11d892e89bf2b3456c83031855130611d87f489730fc421b44a789ba089a0fac1f50445127e20782cf0875124e0968152810f00840a3808688c3099c46e4435888e117a1e5c30d028e111c0108d991a0a358a1d7c19f00de16621a7cda901ad0d2e0e78e50856312541a7429f82de32320afc4c107ed04e620782b080ab01540af846107b205b41ad813882bf01541af83d5053e0f44637891b00aa12bc2ae815f0aae3a4c66b83d70fce213c2c985950b1e25e44bb834b12f504e61cf856707ad04d609c8134869708fc13483cb1b8a389214fc29f094e159c02a83b707b205b425c429f894e15a402a849f0696163c2cb83af09260a7c1b9c3c11d250d2e24f84a70ac60f440af83d30b2a165c26f892313020f2c1a58949083e1ab21a5c4df094e163c21a856b053e37b41e0837306963a5226fc4a70ad201541d7c35b06be0ebc1bc43cb80aa12bc2b0815f0aae121c1e544a186be0f6224fc4a7093e0f441e985931305127e25383d10b2616544c383a3129e0cc419b896b19a61dda21ac4a70b2e163c2ca859309be01542508569095e15741e8815f0aae0f4c24f89851246260c21a8e93074a148428e822d046633b446c452187a20f4c134826510aa30ec47a451d8a8233d4712443587a60f441f987ed086a0a5414f443587a60f444c08983129210d41c2841f13c1127e2538055093e15a41bc816f08c20f6226fc055093e129c2b38461073e05b41ec44b986b60e7a1d0c33f07ee0bbc1d044a788c20f5a249c3d107a6248c11f87ec88f30914146446186be015222ec6d30c5e0a1a1e5c2891b0e13d21a9c479055e0c8202ac05505e60d4c02a8569076e34ac1d7c16f07b10e8e2b585690d850e1e1db83d886a701541ea83d306a60edc1eb83d90b2a06644ba8767066e0cd449f829512b10d4e1a9805507a634541db83b107ae335c1ec8d210b2a05b40b8819905de0d5419083870eba258c1fb8337055224da1c3c3d3070e0ccc19a8ce712950e1e1e987730ee21c5422a83ad13d10d4e02a856b05e70edc1eb4135826a006a0b4c251024103de1a88e111a620ddc2b784e302ea03dc1fb82f30745059665283f680af08e4230405587a20f4c1d88165130a01544c18593070d01561e983d107620594637892300ae015414f83c11d26)))) (q (q (ReplayFast.packedGroup 6 0x31a59ecad7061a30c2438c87115ae2f0c59e8b911862051c6ed4dbb9b9a306455f830d12c534460ff8cd91a2124ce30180b11a79031e06388e304ce24ca687ce270b5a096a301cca300be00c40178dbb04a6343c0ff860303d223646934dbb841223646dd8da303d1376e0108d749ab309ec12988d91ab125664ac895f0fb63674486463f801218fa6eac9090842241a478c8f1122e098c425428584d20a126e9c7f90c7a10844104dcd9832121c60b48ed91da244c132896e9b77327c6dd42f989221b1c17c4dc791de21341978d9e9b8b1d046e0c32f1219130e26184909b77017c04f8e09006607626a6c1351a9936e66dc890e923324646dc8327123e0e0c3e44db98f8e0e0c48a4919921e0c9c48c4db381d20f426d7c36119a136ae07184929b530fc464e84769b1b166c6e34d3f9a7e2b0a426c95f12b20e0c3ed482990522084479878f07062132479c26911e5031e410882e8187030c063496392da244c3f0852312c5141626e85049b17362c6c64da588960bd26d0c44b05f5367e3f08963070625b2295c3b91b5d112e225852a9b37111c6154cc5912a226c19787268aaf11ec2ab4c919c0632420b2ccc502c931e61bb837b06b215a463c4d8b884a362c4974d8d9b16220a3dbc23b045e1eda435c86b0469148629d814d1cf1147628e87a31b1a220a28ec5210a39130626089328ae30c84256c5750ae212b46f046db828e1b6a632c79504ca1e9a46dc26911b5219e6328866936726cc42c8425100536566f083209b1b08fc45945738ae639626c5c423083e22126c4c8470842212212fc1f304be15bc69045238b0e148a691c89d0f360e0c44b49db89ca33ba4c4c971122a09a442448ef8df21d8c1c1875c90e323bc732842110e109e62c8827892e70fe44ed4523847e26221e8c18707a10046160801089ef0e9c4b944758b0e13da0fdc52303f50bbe23a82ee82ff068c0bf43d583120f524a7c3d31a45144e134894e87a30f44289401187f60042215c1bd0855361645c887b034a2322687c2530d92328c68782289abb09043a54ce9848e33a2632cc651ab902f66c58da5017933b6676843a8ff708fc3fd4d6785ea0bdc1f8801503651eb611e823b0f591fae11e823b0fd5357e25183789a9f08ec3bf8d4e83f707ec12e4d5d8f8e08bc3d948eb8ffa224c1348878901f20bc11b880e8ff323ac3fc4235846a1f426a7c23b1a9e1f0a435c86b0f4d23ae729826904c621da3fcc8070ff21fea0fcc1f904b50a160c385830509234613188ea917f22fc0d288d0919722ec0d288ca99ff095c67f4d4f84c61e3a271c4e30af5353603b82f69937176c3d7446f94a20b2c60b446d88da29540db8b5a88db06f40dc8a1685770aec16482bf17f9057e236846f02bd05fe0bf8c9a807b34bc207803d056d26664cc807a9a97159c2b884908ae715cc3e2823d0fad35261fd86129a8306640594155825a05520e9c17500f203ba048c09103a534fe1818c0a846b221c11a88cc81ff1b5c07f4d3b83e632e21bec5871c8105961be81649a6319146ad47f7913e21ec44e879b112e15fc4c44233900a1fdc11987fa8af315b42bc84909a4f15a46d04229845207fc1154d2183e608aa688c25d0279190618086409a1f03bc07682528c2706ec3094d0b8f3a228c11f887c9a070c3467b42fd80ee04d417e42bb94960aec5284641862e0cf43208d669a03090411d882e8ae7090411d890880e7112403983170ae6373267fc1071b612d56015802916a933de18b8d910c820cf267ace6d1c7d1e3e3bf878e996f1394113411f82f605c408f49f193e232da676ccad1a7d32962c284f88a0f15d42b5850698cf103c6524a7998ce29e20bec57702fa0dea673c56f089e13922d0c5a1035d047606e811c846308c43774cb9848e33b2118c2310e3d21ae118886a9923326c0da4a798a460fda271cd0309c60fda084cc911426042453249f194f227c408489fc996f29e44fc44e589ca13841fb415f82be3822295c44d0af512a6254852a996b146c2644c87990e320e0868c82994f329c65a8c2509e2305a65ac4ef09e6306a658cdc101b132a66588ca914a932c665482bf180132a615e82cb1495329e5f08bdd09da2f62648c10d020a2cfa643ca0d02122942641c105165531ae51c8e3917b131361ac8a4e899313242c5c58b0a950226162808892b7256c6ee4613805210143094c3b805e34ea615cc911ad9300e0bb817b01991b6e01085cd0b7e1b6a5aec0bb1aba0da46ed85c48c3f187c2de4acd86561f22007c15f001d046603b80750231297e481832f120d27be6b683af0b6d236640b83c111b127b605d89eb828e00846d5800291b3334446c4969892e25a24f4c48d0815279e29d83e28cf7111c33d49e581c2083a4f1c1a50b0608bc4f0ce690511236616a8e9300cd0e2e222829107fa12541c5427984f223642bd434f80420d3c6ca463f862e18fa4efcd4100360d5c176c13505da01e209bc1370b5927761ec83d702de352a07ac0f5019927166a080b28a4b09ec0788180869302ac52c432385be39d2177c2ef0a4a0d2419149c1813e07622d0c03b006e060210cc1ff1766019402f8209184e010c4e282d105aa300c6118c1913521abc32a8dd91826086405780b116ba2b1406289c10412309c0ce820703fe2cbc5d9802101720b4416a8c031846) (ReplayFast.packedGroup 6 0x6dc02685af0b7604566b68b6680770f2c0f38cab082207740d98c950076129a06fcbd1022a23645e7848700ba037c1e58ba703c6142428e411591b22f3c5538bd1061a0f2c5d381151946017c5a6803503722ee44d38b66822b0f2c4f240df8796083c46c83cb03ca079c2408bd1154e0c345e783f903be2d9c62986990d46196c2d58c8f0a122ed41e58ba701be017c65186d50d05037e5d3810101be04544318233178e355413184f3169a232c12142cd859a2f1a41bc0ab106d0f2e1e58a3717a2081c58a8bb5154e051c4148bc7020e16f600f80ab1b2e16f42dc85cb0a1a3924068482985922f1a1e5cbd111b22f3c5da8207162a2a9c1e58b66835f09140d7442987f210a46798c528edf125424b8bbe831f063c02c84928a8f15a43b745458a8e151424d88289a77161c27a4d05808e1c9a0b1cd631a0a10d2053c163014e0542688ca35145214dc51b49d585262752153cd11054d297e52f873e9963125c05c8cb0930b08ec14443a383160e0c268823f1b01044e074838102250a9e15383a3130a0c82688c2a70ad615d46ff4ce78996393a13dc27704f61a0a65bc1e304311dde3bb8cde98c3160c2a1496b876e0d444b583dd0ade318212fc25f04a5215e49d874f065e24d2415c24d00cd1b761c088568cef1d4c38786f70e7e1b743ac421d905619da0d8c21d0361146e2c7851a82a7063c0a9437986b20de20a9ccd502a532266cc84871cdd20f6483883b129a158c4aa4837890e184a3c1c83d106e0e0c3c14c67803e35224d9c9b30ffa20f4210883a954704d463f45ed8bda37aa0c9c0c103251b4626383cc8b171b442c5441399b607643b9841295232a445728997154531965cc8ae3168a30e45e680211cc12726669829690c7218c4e48cb680bb36bc02e4c2b8a0610f20fdc83b075a25520c9c1fb07ed02ce6c58dd480bb064c02e8ceb0165017602e8e9307820a5a155c0170555300e6f187808a7b15fc29e41ad835a34da2d6c25b1b1e16b25aecc1d09da308259ecc17080a2d5a4eec77f008a11ba4d0c35f1a2d2656086877e92ff076460189c092fb0aa46ca497586c2345a36ec3ab0db925ce18689728a17164c28545278a4e09822f3c28f0bcd1b760c586dc929f09cc4a742ab8556180a430c56b1a8d138627284e090bf1cf40a6814b14e91e460378d631912072a39ecb1717b6052455444e182f6089a0c8c37b06ad03e61f984e101f104c60c881308aef15a42bb47358f22218411f885e8e1708f411b873488df38c4385873d04c61c6a163c2c708dd257e1b08e92920b2b040558a5290a30cd4194897f10a209a448e48319b8a244a33bc677104d20ae482882b106123e63b1832f12bd216e42d88f8858f0b1c1648a5486930d245634449889230aa050c63b1a5e0282496c92d07061de63bc8335065225f23bcc779064e1daa496c92d066a0ca44ba492d8ee20c9c3b3490587520eb4496437786ee0d644ee437786ea0ddc2b48dfc90570e9c41548cd932a0c7a462c99506410bf60bb832105f9180e4c8832080a7180c02948158756241218ec80500fe1cc208ec19702390c6e46288cd04c62052050c31d0636028472649659b6a363c17d48db870225923c4c38506fe1e22409c9a11026236c12a826713412a16483895504d220ea23fc47f0af5264604e899088ff05fc23f4a8186620ccc39746a98b0a1aa465249f38f9e1fd4134878c93e3051c56e49d38eb20cd44aa4999938207a2468ce211c0d204e468890a8aa713944e944e38aa607a225bc56909c511ee0fd825b08f612da271c56f0aea138a1cec0c90739203e63782188f6b1ed410c45778ade15d42bb84e28fd734b4123cc3f0ee5091612382450431154e3b98c3f0aa51b5e11e878c8a9707cc69d856f04b90ade3f5891f04820ada119c233101e08f411788128a37146c2a5413982721b5a2c6c14d109508c6118872289871c8c38382690e65074e2c684c282f705ec0e944a5894a126c107496383be34ba31cc5910c721242499cc650f2d1f26361829685bb319c1fb82dd1abd04e609c823b1ab904e637a823d0e05042609c8108856f1fac3e44139861a27c201cc2b7027200e4173831e90d739cc09c47c3892a2d723c7caa9061a2f7a3bfc77f0f1e1f4413187c2818f208406347b786be39da11ac2350f6e21aa48cc7e111f31be419787da91871c94445832f111d025e0cc809688e71654239487187861542259c4b30e61217619080a119c520a66f483f68ee711f43b947f781561c923b9c0a303b11b5e3778731047e1c8a264c4c913e606f40db8a848d5b03e464a40018002013a315c14701a9132655a89f903762a0225ec4c90ade1dca25bc17703b107f606181fc87cb12f41f284b68c07375c06a455b8ab61ab2175ca45020e2c8210cc2091ab2236449982530c0607fc05882191bea39ac03286d71be615bc2ba84e519ce0a5c1758d108433180c63e856b0432196416f42198c06334463e856918e60a540588933040e0164249825303fe343c0ee89990422079c104822d00860edc3158dbb0fee08641868ac314ee2a6465e8ac68fef010c42689630fee36e46de86290c5a17c40df81c7034610846c48229118623e442e80e50a9d18ae021863d0ff22e440e385f30c5621c44148327123238f40c3818b0f0921c659e887097231fe431e8dd30842)) (q (ReplayFast.packedGroup 6 0x8b413d868301ea1fbc2c480a10fe204d411e82ed058a01e2050c61507a609c4341851918d207ac050817b05b2333c1d887f481431a0c13d822d0302089c03b84cf01421a2423282b681eb01742738c4b01fa34dc0f581811966049409687f1025e1e32048c05d00b202bc05881f7018a079c28e868304f608b4048879701ea1e7c2738c4b01fa34dc0f581811966049409687a10efa04be28c82630d2a185c12c40f583ba01740fb80910f4a13441e981e70a3a16143cb8059015e02c406380c503461a0c11680f90e6a339420b897d1a6e1e741e587af025e176c3be86250d29024602e8059015e02c40fb80c7018a068c0f3851d0d0609ec11680f5110a16140ee80f90e6a339469783f1082e25f443e8d2510fe1344048850f0a2e11fc2c7888681eb017402c80af016207dc06281e70a3a1a0c116823f0316056c0928135025a22bc402851904c61a54312861504b207ac62588a901d203d20adc18b047e017405780b103ee09ec0c080e501eb079c02e81f70a3a162402c80af0162031c06281a30d0608b40ee80f90e6a33944be88a30f5e18042ed854f0c4a049c143880504ca04bc45b40c580ba031407a887510da08fc3ca40f580ba1a0c13d81370302389c07740c580ba1a0c13d815b03e6089400d80bf018a04cc07a422580ba389c34140c780ba07dc341822d00b207d400d8e27053a031c0adc15b04760904471415b8f8208f43dc40c7853a08b402e81f70d060dd46d681e70a3a02c413880c70b0a1084120823d0d6201543e5851709a2056c34486a7091611541dd415b847a09042328467056e1dcc3d440c7853a0dd40fb805d0982077402e81f70d0608b40fa80590036389c1ba80b102b636ac063415b83ce01740fb851d02b622ec23380590162089417883bb9bda393a178c55d074a0eb40aa882e85d30bb4162c2f105890896116805d0d0636b449383d303ce14742c080b10d9618546a984cf044a07ac28f8c69105e0ba4495415b80ba145c0f381f70a3a160414e822d0d0636b411d87ad04ca1fbc23383d307761b2c36986151aa618bc2678287044a056c67843bb80ba07dc14e823b03ce147413280b1199637b43c68e4f068b0eb42ae429d80ba07dc341822d03ea016400d8e2706ea0a7445b887503ba22140f3805d0a3a16043d2818b04ca0a1c3128615045a1a0c6d688a907a602c439a84671aa6133c11281eb0eee31a440288af05d30eec0aa429d845a01740fb868303ea016400d83751b5a079c28e80b1015e16141f6879710fe221c1e984d103ba389c39a886d04ea119c28b8d530d1a1a9c36586651a72381c14e841b09161fe42778155074a14f214ec2990dce1b94341821108a6114422a8e4f05d221f4048829d035217ac17683ef068a220220dc5170b0a354c35386cb091613bc29f43ed83ce01740fb851d0b0a08b434181f500b2006c1ba8dad047e1e7c1e984d1079701743d381e70a3a1a0c05881dd1c4e1cd4499879508ce354c31286cb0d2a1df40aa83c9074a1574727437580ba07dc2a688d906ea13342a34375845a1a0c11282050a36196420d41f780b20fb207cc1f701f10b1602e81e71c9e147419382b7114506c600580230396073c0d9417f8ade15a40bf81b084870e1453142338096062c2c484231cd22612082c105076223c2082c1051c46209a082c26908c1014625b83748007014450e805d196e014450e805d151a2e2c18688d91712121c1fc81e7014a2db432c81e317022ddc28e8403057a13a421386970d2616fc34e800307c6051c29b8af9041a2e32028c051169604141038b6d04062d9410981b7041a2e3402e8b85021a13c43c987750f4904165bb8051169600a40528af9003e04145b681ff16ca02e45c281070d56171c286804f057208ca082caf900a22d2c0528d790b62172c0828a8d0c562dda028c051040e2be45bb81ff16ca02e411982d3170200ac54681470572081c57c80b9003e029406c85c70a1a013c0838b848467029414b82ff13d62a32028c2d31702079c5b681e316ee014414b89cb127e33645c482c5037a23aa028c2b916ee078c0ee8b6d008601740f389b51c66335402881bd171232ac6718c95097a2e146f384d7132901465c58a8d061a2ddc1698b810056029402885af0b76000c0a68147170e0d8457c419388223794655411582960352071c2451939037e20782cf0871018646280610c050196246860280c7018c02e806480770f2c5d38bd1154e0c3406f8a37048600ec15c8b67015600746b685b90a1a08cc027403b81be28dc553803b07962e9c0718bcf037a04545dc82c50fed038e01d80df146e0f2c5d38297127e129c0db8b4d041e272c20880e101c62ed40c981e513b9129e08a8bb901be28dc1e58ba7041e03845e3810d05861e6208ac0df146e0f2c5d38115169a06dc01d8aa7094e02ac4148724894f037c51b83cb174e04545a681b704862f4455382b916ce0b360558c7b1b7e014208ac0df146e2a9c08a8bd08487037c51b8aa717a200ac0148bb9169a045669781cf1ca22d9a01dc0df146e00ec015802917720b4c5a6403b822a16e428680a500762f3c1e58ba701be28dc0de8aa7059a014208ac0a5154e037c51b801d17a20c3408a403b81be28dc1e58ba7007608ce0868bc680770f2c0528aa701be28dc00e8bd1061a2e9c01d8b4d0052) (q (ReplayFast.packedGroup 6 0x320400b84a301fd087e2db8c7a83fb07e424b83fd03fa2bac10f86af1ab613b4595421f8cb637ac0e78d2f164e0a3c2018d6883fb00a40dd82cc83f30b2459541f78006018a068c4c70b15020670285fc8017007406885c90b8e16ec286804f001602020ebc30d03ee075c1af8ae50a6e2b0a0fbc1f715a20bfc14b81f915920b445008ad706122b741b0835f14f62b940d78ac283f307dc56881d706c20d7c53d8ae515ae02ec1fe849506d20d3432a86af1c8d07de1ac81d786122b720e5c3591821070e05c84971b8506be05d89b1189d02be14980ae8353062c4c24191858619a201bc0370c85063e01981ae82fb027473d4133826607e201cc40f007105ee13f8d4e82cb05f40b240c1818225920b9c40f10d5058e19a83291285056e34584f482ab060c0c281870de903e642f873d1566051c58f40f58a6a058a008c01111b2285407a82cf166a00ac5a082b901f22c940868a7f16922c0400e8135815604be42a8c7a81f329fc5a4801101f22c02096c3a50a7605342a8815719a21c6a07ac011052e03d4361843c81df0d541d040c7890e0c5c18089ab01de1a6a008c011018e2852008cb49168e29fc008848702590046116801118822c0412b8c8a825b2d040218b4701ea2c94090850909e604343f940f596022d2407a80c7142a079c0f28a7f061a02ac645872704aa33641e687f9166103d65a480c7142a12044d180f5168e1234247812d164a06dc578841114fe02ac0ef8963041e129464a8b01166a08841fb82bf0c82112c59c412d960203d45a38a7f01f22d2207ac0c7142a06f459280f5160103fe19f819081f3236450a8c8b0022095c59840f580222d245988257191629fa077c64d0671031e46c8b471692121c46c8b4716920fe45988b0114fe03bc15c82d11682031c59a40ef966203bc46c8b4700c600cc57880f5111e06e414b8b25079a0f3c3da824d150903d60318035166a23645a382c1168103be07782b9090223645a38b4907f20b445a08b3514fe2cc458080c792e6100c34c869b0cb616746b084270022031a077c1e7090223645a38b4907f23a5c578829705fe07941e68a7f16620f3c5808c530d32196c6478d6104aa00443fc81b91649031e2798b24818b1d8c37c87411b3a1d72061c0ab1a9102c666d87730566104a057c1a11ae502863fd880480f32ecc29a8bae80e701740f440598ada05cc1ef4011841207fc01d40099c66000e02e8cb700e6002403c805d00b22364052865900062fd455b8ba516a62f94016828f03c616b45ef8b7500222c8c106850901e9004603780210172051c1d78d6e8007017432c807300f2016446c82b9014a004418680031746121c1fc8e6f18a62d82001c011061a02940f185ad0142000c5b58bd30cda25ca050cb7317ba111c12b8d611b36196c010869916420834062400383ce02942438cf70142000c5b485211cde2dc41f183110a5a23b2008c0a5015e0c24559835f002102be55a83f9090e39bc6298a888107111c62c8c5280e7017432c807900e6002446c81e7014a0ae4102878f0a12080c0c78011156e2f945ba8b5301de2fbc591806f17f2051c04088590b6e0c9c6c64011861a0c2455a8aab15622ae4559801106b22aba039c00900f22364052807316e62d4455a8be317ea2f740cf828f0812111c1028bf70a6e0ff462b8d07092a00845f4835d164101ce03c82b9014a01cc5448ab707f2121c7378c5280e701e415c80a500e62dd45b58b69090e33dc2908b6d16e2020c1b08af4810701e45b481e7019e051c0c78311108d01ce02e80790572029446c80af0162002402c81e700de031c5f289bd17be2d4c147802d00e6030c5f3801b00ee03bc04189ef0b6e166c2cf8c6306ce03fc10881a90406063c59180bb028e2fac25589df1bbe3622077c02104062c8a063c2b90143111c644400980b202bc0588d5703ba355400480a119ca105c69b8e271a5e349403483ff03c607dc0d1807911b20ae406380ef17ea2f7c07ac1e7199631cc5c840ef91b2010c18680ef17ba332c66883c1020903be186805d03ce029424380ef16d22dbc2908d9f06222dc2077c487061a25cc22384290d321a840df865b0ca617bc0e58c9b0679031e02e81e7156a2a5c5588a89156e2aa4243825711ee1efc1c188fa801302c40ee8d5519ca105c02c8d371aae34bc692801900d20ffc1f983f100f22364052817b09c232cc1ab8203040a33d40048ab5155e2ae45448ab7155a121c0cf838a801300245918beb13da2f7a004ce5700122f745e9863f17a9002606286a10b7e021c0418b211636002458c40c598b636645fb40a18186087c2da801a812306d41f981fc80f3078c02e80b1015e01640fb8683018e068c062809100f2028412080f5056e077445d8d2f0f5e1804692892701d203bc6d5882e81df060c70f40a18122079c02e81f70a3a01e43e78421015e031c0d18683045a010c0ee80f90f5233944be82b70f5e17f42f881c280f3024402e8059015e02c40fb868304f608f411d80a10f1a04b40c080ef00f204bc17487f0825f0e3c02e81f701620164048823d047602843c680c701ea07740aa83c91acd03d60578059018e075c1698320814301740fb8059016208b434180a11a6e15a41ef40a183ce01740fb851d00b202bc05880c7018a1a5431686230c4a098c048823d0476) (ReplayFast.packedGroup 6 0x6fc56941cd87f6295c60c8c13037f007c0d8c4ed13ad064e00682090326309c0a38ae6832707fc104803b00820bfc02d800d07f2121c0c98021028e0b1c52c83490c26340c5af89791809064e05c8a05003e2b6c08380d70b921a7462a403f987e00fc108831512b5063e60e8c370a6e30d20bcc17902960524561417993e23072020ccdd01be01020a2c85304ca2072020ccdd052a010208bc117157d04de5288a670a6e2992020c04104120f34205843900b607fc10385f51856096c63f83bd06ca0e6c189404180b6082409b8295079a010209bc2950f920a540f2817500b607fc1038ced190a094a020c17902ee05d44e5843d0872102c0208503026e2a8a09ecadf0a6e2b82096ca51028e27f208dc1d903d1045e56d853715b1016e02d811703c60a5441540c18d421adc060411780b60dcc10c40c98296051c57040c18a6e0ff44dd40af980213b460240758cd60e2202dcccb052e000c01a88d903fe082410380af018204b410c805b00ea006c08b8177019215c46a64117852e081c1048003015e07fc060812d0432016c46c80750036045c06683591d2501d610c811b022e01d403b827d133615e40f4412d84ee093414586c9193e346c09e839d07320d92057cc6f052e000c01a8245015e1c5427140af83fe0a5c10c805b0b5a08241038e0f015d020e24b8082815f086408d8251052e000c46c8043045a07a41d883d9015e0d642be856b12fe068c09684df0ef20514428846e828b34fc2768c0d0602309a096c105198a20c40df8e67050503ee0a380210172125c12b8c7701b1038e05c8021028e358468f80d880bf000c02f40af8432046c1ef40719d1a1c3a006c00d049e094410c824900da01a41048207002207fc5898b2f168a284c24b83fb01f629f457f8071003a095c05780e30bf22d0c1888b3681f7100c2028b33187e2bba006c207001a01a45098a7d003a01b45a28b2f03fe2c4c104801115fe095c03880af01c62d0c1888b3701561122071c539029a372430f826a815f29f45978011015e2d0c2a881570a721632057c3fb015d01c65978b1315fe095c00883fb00e202be1ac8b3b167e373c2768d3080e30bfc5978b1315fe095c53e8011168615440ab8539029a0c1441180c1166d00361038069041200440ff8b13092e01b45a283fb15fe00d45998403165e095c2fc8b37051e267c038800d004600b46c1806315de10fc00180e3082a063c0ea805f05fa266a038c20700d200d4599806d168a082400881ff16262cbc15e8245101e046c0578b3f09da01c459d80fb0b5a124c41083590aa103ee5978b1315fe095c019805b15de2244474847b117d02be5978b1315fe095c1268b3f09da238c484805b0b5901b6103806901f62ccc03681ff16262cfc104801111b2284c01582c3015e10f46568aef139e03dc59d40af967e13a405740fb80da103c3e4843a80db081c034806d086603ec24f8b3281f701b415c8069040e07fc5898b3f0412004407d8b3b06d226b47448aef0422077c64a40fb80da03de1ac8d1680db0ae41048207002201a40ff8b13167e01b4274824f04a2086450982cf166600ac057c07116760d6473b40719bb20da432b86550c6a1abc15283e11ab501b6103806900da2364509406d80d2081c6558aef086e103c59981ff162601b414a8069040e2bbc59781ff16262cfc4e78b3b06b2332c1ec8d091d2605b40b7825f020901b65998b3f139e2cec1ac8b43061629f2034c20700d2082400880af03fe29cc4cb8a7080d703ec1f1406980d223640c98209040e0044057853707fa12ec359869d00d601b4186843480db121c57e406b861a0f8a034c209040e004405781ff00d228244cb8a0680d306c41048207002202bc4cb806b061a01a2035c0710412081c057831115f602ac09640698412081c00880af132e064c038853707fa0a5c25d86af0d6e1acc30285bf0d3a117c1f1843f0882110c0558c5d1b2e121c244800500d201ac0368145029a2bf46ee82fb15f60b3c4a780f7077e259a0d8c01d0412081c00880af0a6e0ff40ff830d0156341c57941938412081c00880af0a6e0ff40ff83eb07d2125c539830d08be1a64350869f0b3616cc35283e509d22c342768b1111b2127c5048b07003a0b0c01582a50706191a038c209040e0044057853707fa01c424b899703261114538830701f6117a0c9c209040e00440578071132e2be2038c20703fe02bc5398b09061a082400883fd0a6e111422f86a10b7e01c434c865b05222bcc33d8deb039e064c574818f0361064e0578255040e07fc539830d041200441fe853708be1a6432d8deb0d3e1a9435186210d4216fc0c981cd02ae1544587814d1b9209b4403801d04fe069450482450635073624a8359161506c662e8a088327067c29b83fd193212d40bf840509d22c1c24f8b1081ff196c3028497039902be057820714ee082400881ff160a125c0d083fd11b22cb401a8b27051e100c186848701062bda01ac03505a2018a057c20714ee2834055820714ee2bdc0378447141a0074104801103fe2c1424b81a1133a0ff40fc81fd165a087c32d8deb039e03fc5758029015e05fc59382cf093e103c14b89e91886093c65a82510a062cac66c833f0ced05fe14789d881ff196c103899d03fe2c14208821b036202bc0c98d2f02fe338c594848f091a))))) (q (q (q (ReplayFast.packedGroup 6 0x295c24b80791446095c6f786070c0a1974357835914ba29946ec88e514b625dc536407980b601ac52b820914de0034535814b0a72016c52b820914de00ec00680c1144501ae01d805b001a0824103806b14b20ff403c8a530a6a27ec4348021196101e6035805b14a20d64527803b0412296424b800d143601e452a8cbd11ca0844357865513aa37642028a4b187e285a03cc06b00b629441ac8a4f041229641fe82b900760b3c5258dd9135a0da432a8a171d121abc1088d5b192a13a44e8406b8076001c02d800d0412081c03580790a6e0ff41ac855110d2055c041884b061227fa060c257007d01ae01d800d00d601e41fe80830076265c02d89f4810700840a38cb080f3082402d800d007628140718a2480d7082402d81ff11ae003401d80b90a6e01ac0f886070b9a01e40a38a0480f3003401d80b900b6082406c8021140901ae29b803b00b6082412b8a248077001c02d800d03fe082401d806b0106030451480c3059e28ac51780d506b228b446b807881ab3444514855101aa28c2061c007052d030600389a5001a020c0ff8209000e081c06180c08003007c2e685b30001030600f80c1175a2ea454c8b63020e00ac09a40c1803e00ec1fe8537022a3124095830d0db60302095ca9d06b215440ab8aa10612212a08ac14b028e2a8454f8359035e2a72061c06b000e25da041c1ff178a003402d81ff146a007c4dc89b7176601ac104803b000e041c14b82cf01060ae45db8bcb005614e40a581150b8a17242e3859b0c3a19f4286866b04d609b41da83b3009e0e341c48519025606342c38329015213ac1b686cf080e0a8a041c297059e0d645db8bbf0ede0da405d834d1b4e1aaa03cc0bb189e0da4406406b83fe082401d800700b600340358551010601e429b80c3179203560a583091996212a061c1ff041200ec006805b000e01ac04180790a6e030c5188bc109da041c1f286b70b9a03540a38aa0818707fc104803b001a016c003806b010601e429b814b018501e62a8803b17622eb403c8baf090e0c24276896f1b4625c2061c2090aa2001c103830902ae212a041cbcd176628d45e58bc50a7213b408383e519760452035c1ff041200ec02d800d00d62f3451a835907f6007c5df81b1178901ae03581ff041200ec0068bad06b22eec6c98a9e80d707fc104803b07fa016c006806b176228a41ac84ed003e275c0fc406b83fe082401d800d00b601ac1ac819280d707fc104803b0a6e00340d7800d020e07fc104803b06b22ef427683e50d6e173406a8147153901061888a4c800f0a54003403f8c3637ba003c2ff00b6082401f800700822814104805b14de296400681ff007600846ba8a248083003400f806b0082001c1048c39184a07fc01d803f05fe2a446ba8b9a80d7003400f81ff0412001c01d80b9007e0bfc06c85c90b7601ac2438b9d1ac62b9a035c2cb19b207fc1048007007600fc020805b1076079c6a5870f01560d2454a825d04ae2062003c03f041201ac003812d079a020c29b80c2810704b4003806b007e0bfc0ff8207045a0f3c1fd82cb090e20ec37186e10ffa079c0ef81e503761c3c4048825015617ec54c8a8b0802020a096c00700b60f0409685350a6e294a096c06b07f600fc02d800d03fe04b45148cb1004227ea096c00700d604b4276817907c9064e5168d9313ed05e6359869d090e0bfc1f1412d80b607fc5178997143d001e035805b001a07fc1048007025a28d452b853914d60d64501813714ba26a465d8d6a825b01ac1658207079e003400f806b007e07fc0968bb3017203642e686b713523062096c0070a5a01ac01f82ff001a07fc29c801f025a2f2c1ac8aa5177e02ac4f6412d87f602e406c85c50b9a181435b8def1ab60954274881303ca26ca003c06b07f600fc02d800d03fe08241e6800701873364165883e800f28d452b8a23092e32c425d8645000d01ae01f804100b600340ff806b179a308c53680b9003e03642e286051bde095c5cc406b8082016c0ff806b146629544cb8a2080d7003400f83fd007e01040ff8209018632c429a8537031e0c4403540c3803e0ff45d88537079a31245de835917860b2466b883e807f010402d800d0412081c01f8a0f02f20c441ac806b028e2b445718ae5035e2b5a035c00d03fe2ec46118ac31816305c05c80ab020e0d3a01fc20905fe016c00681ff040e030c1888869003e04b41fc848700d600fc0a48ac7153214d40e180c9820e2afa01fc20903fe003409683f9090e01ac02d820710d20b2c00f890518422b045d7861301722a0c01f8bff051e00ac4f78b7a80d7052c0a380c900d62a82096c12d0296051c56f412d958a052460f40c38412030c09681bf185904b6061805b001a08241fc812d181a293400f831306b230240d88c06825b121c1fc80c305fe00340ff8209028e2a6c567806b8a6e125c03540c3832606fc222848707f6010417f805b001a07fc1898359039a0b1c0fc80c3153228a45d680210361030e24a800d01761114243829100b608b40fe88e5157e04b401080c301562d5c681803f17f907f60d0849501760fec35786b30c0a1954343869d1ba237bc1a682b1080a100422b85190a6618420fccbab149e303c0eac0b91ac907360a3853708ae1a7c3528c4f0976125c54e41bf87f6016c006831306b207340a38a0315b2) (ReplayFast.packedGroup 6 0x204342418f98de25420c0c7d90476242a0bcca47061a27e20b9cd4b0a91055e14681e882ab10cc25f88e082a3062c0748113070217442e986610c5215541b8414b8b02177a09ec7890f0504d60938258825f1b743c640918e222104197884680b30164048411980b20462096c0590a89014602c80508257016416e411780b2368208ac0590895042e02c8da481f7016464840e380b2168206cc0591a35035602c86508193016425140c380b2126a060c05918e902fe02c8c448177016405f40b980b215ea059c059030102be69583511cb502260c5866e8107393c67488c680f3105c0d640758166362c43c406d8ade29e2035c23f1c4901a60c281870f8e01743a0404f866e0cac3ad403f8002083a01dc4711a5a2172004cb2f00d22c5c01d82970572002459683f9007e28341688a77164e2cac2438af7080613cc4b08972807f00245968b2f090e01a458b83f90076013c14b400980762cbc0348b17001223645068a770242320c18680ab0df100ee5978069162e00ec15c803f165a23641678a0d14ee320c5938af701560074015812e807f2cbc2438069162e00fc50683f90076013e15c8b2b190613cc21586970ce20e3201fcb2f07f200ec15c82ff00d22c5c1688b271656121c57b840309e62584629403b85fe2cbc0348b17001200fc01d80ab14ed00ee17f8b2f00d22c5c004803b007f283446c8e97165a168c5758af7164e06e44d3403b965e01a458b804300122cac0908c8305921bda004c03b165a01b458b803f03c6079c02e8e01086e32ac341840d001208a201fc1e700762cb406f806d03c62c5c59388d9141a017459789cb087a0a5c57584cb079e1b440db8011041e07ac01f88930f621e643fe85350446042c30c886e807f0b0c595403b807e2834027803f141a000c597848700ba079c32c803b111d013e001805d03c6372c10c8aeb03722c5a01fcb2f090e0fe405282cb14ee077400e861315d634bc5938089037a000458b403b857a2c9a014c47102e61c52011c3ab0a2a04a40c3862d0c4e177431186b5029e0544666839518c202ec1a7400d82aa2844601400b88221ab2003c49d0092012c37c40018412003401d80b900d60004011800b000e051c1338def0c0e17343558116800f01d40008023001614e4027802900d6003401d8007052e0b3c01f8c2880eb0004011800b0a72013c006806b003e00ec05c81a105320a3c015803f1afa2b640378b928017013c0118001001a01ac01d8075001500fe00f80b9020e1aac6d885c504ae19545c18b971bb20d645c7400b803e002c0a38a9319fe2b62005c0b9007e095c5498b93020e002a03ac0071349013e006803b009e008a02dc27309a637c2029c1e700ba1e8a014c00d0076008c014804f87fa01ac00f80010a6e070c0838083132e2a3a014c02300020034035803b0052075456c80fb172500a6000806b001a07fc10482071862041c6324023841200a40118001007600345ca80e315b500a600389a5001a01ac08380230002007c01d80b9000e08240278297059e035c2e285c70cb618142868029152a2b2c12b84471ae207240f681cf034a084464a8a86809f008c006806b020e000400f803b0172082406b85c50b92181434e802915ca2a541fc848704ae111c62981f108b20c2424c813d06b22b52014c1470b79008e006806b000e08246198297020e0ae4006803b017201ac000820915ce051c005c0ab001500061048001184e0034035801f007602e460d810701ae17242dd8b7f18f62b1a000c00d00d600ec00080231846075460c40238002001c14b82b900460034035801f007602e402d81ff04120ff401481070d56075436081c30b8a171c2e682110a6a063c32a850d0d6e0d646ad80531bb202bc61f89bf16b500a6011806b01560ff40008007052e0ae4006801f00b60b5c60b8dcd0c262d5c697834b16f10006003829700460034035801f007602e4167802900022ff418680ab051e00ac4f78b7880533064000c10701560002011cac500f200a4035803b000e003401180c90912120c1fe801f01720a5c00082b9157e06140548db10386035c36081270a5e171c4a780748047015401483fd001a01ac00f803b0172001c10480c10046061405480c9052e0ae455f8db10386035c3608271024e19cc2e385d90cd616a407582a08047003403580c9001a001c01d806b00f2000600f80b9052e0b3c15c80d70002171c303850d1ba2013c10880231d162d52060c3fd003e0e9429a83090aa2070c44f896f008a26ba03cc00d00d600ec55f81d51585014e0fc8c108053001c14b83fd00760034035801f1962016c03c844701820b5c1fe8535057200ec24b800d00d6007c05c81a1041232fc06c82110b8a173435b8d5b187e00a4343829300a630541ac8c0e80a726a40e58b5c8053007c05c80d90b9a1adc24b8cbf167a041c4d48b5b0052069c02940c180aa01e422383fd0076125c006806b003e02e40d08007045a107414b82cf057232c465f80d90a6614bc29a82730b8a171c2e6866b0d6e356c26980c10d0e030c0bf84071be2184415040c3800e0a5c1678aba81830a3c1498bff06b22fea03cc3fd001a01ac00f803b0172001c65880d90a6a17142e686550d6e2de44d4829715822b0c1ac82cf157a376455d406b800e0a5c01d800700b60034104806b14de)) (q (ReplayFast.packedGroup 6 0x1840e4877911f1018603082d5138e31bc1688d2d000607a2030c061006a0c8c2628de080c3032c1ae8203095a00d416f80608197000414b820f01960c440e540cb86260d9417382e501963854636899106a5072e61d806283931de44b640c797be2f745e980c717a9017e02f80628067328c01981f68233193c62640dd823203720c1c18317da2fbc5588b6f17b20fe4243830d00de314c34c86a10cb616fc6b080870c6d070610180108307060c46c8a40835300741fc82cb106d0656520818395622dbc5ec8bef088e31ec6458257061a17045d086a3040a316c5f8417398d605ca079c19701e505ce3e387e511ba1f7a09ec7c70fca25ec3ef40af876e02ba003c49d000e34143cd412f827a04bc3c1416786660cc43bd40c5818a05840b3890306521cfa0b3c1670ea21d4c3ac870f0ac60b6c134830d072d059e1948835128214a44a34161926a1f4c02b893912021d3c49b893d011e36ca062c161018a0cb44ac416186660c943b587430ece1bec3b685d50e2505560bc8a4313f2052402b415194a630740de8bda826b159c1ee412b8042007c4fd40e589661c2c072406d80da1f8a087c105125a371a082c91910b61fa4194870081cb1cc43a5822f0e6d004653a80e514162c8c0828b21090e0fe401a8af5162e2c644b98403057a1a6434d865b0b3a35842138b03040a00442768b1c820b039446c8a0a81cb2c8c18680ab003a2bd40728b17088e366c2e082570d462c0c62d82050021039653a8c7b15e9030e4b8817312d902b60d286850abe085a04cc4fb022a030a036c06d02b2015a036c1df0f5602640f381df0f561be40c684e904fe393c6bf86250bb618b431186290be202b403687bd024e04fc13f8105083a079c37c818d09d2393c6bf86250c2a18a42f8879b04de02340dc80e5038206943d9810f099e156411581eb0269043e20e81e70df206346bf86250c2a18a435f858709ea345c1d2837d055a01f4360851f07621f92056c7ab034634bc01d87af0fb501b620e84e91c9e1e6c03687b3034a0702036c595085e01b414f8d210aea139468b844f07620edc16c87e5199e1f7a04cc1e70df20634274827f1c9e35fc31285db0f3616542488d270d8e118c3ed86851d0a068c3d9829f045102461db8d1680f701140c186290c5a174c2e1816b015a043a02bc12b00ae210c03d87ff0122079c38880990f0a0e0c022818919c2174c3148d7f03d90266707809180ae210c095884701220e0c3c283db109631bc4138e93076e077428a8844812304ac27487ff1b12211c03d80571086134465286c50c5e024441380990e221d7c4a487848133211c03d812b00ae210c26884e90ffe362465286c50c5e06a4048c07b1236207c0aa871080f7024403d8810812304ac11b87fe80f701ec41380910f0a03840ca4091839a04aa03dc1cb0255015e0958c6f104e161c02b881109ce03f4048883303921e141c2818b047e0a2431486250ba617c430a809903ce165438880471a520cb40b0884108e202e428787ff084a07140d1807b1a4207ac40d810504b102660e4812b012220cc423841f18de209c3c2823f00ae204427380fd09d21ffc21e804b0466068c6d68d210432041452a40578122015c3c28e0f0122015c0ea878480af04ac2698833070a08e402b8847083e20e465287110d8a18bc40f882702a220cc095823900ae211c1c284d3083e329435d860b0bb6059c3ff40578256015c2c381ec80af04ac0f3871100ae10943ff409186ee04ac274849f012232340b78d171a4e0de2048c099054e024204cc12b09d2079c02e88470f0a31f463985971096026441341a983c6209a0aac05d0f0905460f0880a825721240d481e70e220554419812b065a2102095c1551066036c3c28593191a11c4637816f02e2209c19d832105321b1c3ff823b02a2210c26d8115025505563ff8c8d0336209c68b843301b61e140f387110312164c11d89231082077c40581551096160c14486250bb63a14408835f0a0906a642480db0f0a211c637882704de16240c587ff047606a4314862d0c4a174c2f886231c021c4402281f1106602441538e7710860e9467083c3076e212c422851503d218ec3b982d903460e4c0e2836b090a06ba0f8c711066e211a0f6c1e5104d07760ee878500ba1c440c681c9108613441378585032e072c71e8625035e119c232880b108203844c087ea83bb13a404cc18b109208fc71e862d0c4618a435f8581090207744198385083e367419b82b509f2210c3888e431022156404c819919a203f46238d1d01660e941a18845024a0e520eec7ff0316212411f8e3d0c521afc312826f0b0212046c48e8110860a9c4208465065e1c4466883b7108a14540d784d310220d6462341d59066211c02e83370e21073612087fe839708f43ff41c99c1e211c02e871103920a9c19b8832839301740484195832a03c412541b58ad615d44e64117822e0e1446d41178fc60dfc3ee410b81720cfc08b40d58b2a0edc1e0810a80730b3c20780df093e0a5c2c88507131600e4007405b8442105c0da801701a9015602a805a82b701540ad41c380aa354a0dfc0550bc106ee02a85e482d701540b541b980aa16a20dbc0550bc506c602a8564835f015434440c381860fda057c96b0ad2159c05741ad89e2356a0d3c5931315064e19b87408103) (q (ReplayFast.packedGroup 6 0x4be0c681870e310146028836306be004466b815480a30a541b1801106be290c4fc81490306048473b849f1d1e0d6c0288cd9025d04b626e8c94817f0ae42468871017e3a3c0968d16817f237c05f413f8276325c015858304de3a0470383a309a20fec6bb840309621a3c2ce859b0d0e14443188469036103be0b188ff072233e2027c0ef009d021e2ca8433010d047e3c086d70ef903660bb8171023e0362023c047074a3464023806b113622d40b388a702c2228468a88ad075604fa0b3c8b5008e0e9405788ad19ae0eac4014161808e0e9474987a31a1201ac44d86c30a3a01b40b3872f05360582023c0471996200a023c047076205ca023c047027f336440140478782059c1b9813f02fe294c14a804682ff0a54033413f98de220c09f8e4504d20f1c45a4173916a31bc0bf8173115905fe0b3872f113601fc4418563116905ce0b3889b18de220c39781731b6a21ca0b9c07f1325059e0b38cd11996200c029818b07820f0c1db889b116a22b413481630ac60c1c4a2416783c6220a09dc18b11a235fa00ac015035633ba093c50900d904466438c6a819f254c11f890681130d0c06788f4810b08fc073808508ea022469a8c670221031e1dc8e768153061403f80c680d7332c1d28cd1076202a440383a700d62002054c3b1075a0ea4458806b80d61c1c19a8091100501ae71783b1075a0e9474988870e660e3c0b383a50f4e05cc054806b024e21dc09d817e81531e9c443873302fe02a40af806c815302a4291417f8f4e08d473b806d04a60e0c0c1406b81d209bc0c2816b0c5a01ac73b806c82e736d43fc4167916202bc455416399be19d46674161852a223a0afc4dd099609246a1414b875a37ec1348d0c827b1a0c1298182822f12e42a94103969e2f7451c81a917bd016e2b4805a81ff06740bf40ef8666058a035c18b00d5037611e884e81af007c4eb40c583e6343a053c16713a5020e19a888880db01b4041806d0336165c6638c8d113a0cd4459406d814e332c1d8806c814f029c0ac8804814f0ec445b8cdd113a079c09f831d110a158c04888ae8107078c398406d916e221440288b300da224419588a30662227468a88af19be18b43118ccf05b201de1e0831280db01dc02e88b3116e01b4402407791661cc419a8295113901b64428cdf0c5a17743d28269030e01b43988335065e227445182a71a2a22a445780e90756029c1e8406d910a09a466f86270d6a3344669889d09ee0edc45740478f461cbc023888e80d3012c380406398de0ec43f28ccb00ae1f1c66f86270d6a09a406e86f9010601a4116806d0fc2160403b84af00c615043ef85171b6a1ef2041c083074a3424727806881070e9473b407d876e39da034cccb00ae020c3e983b10fca31bc3e38cdf0c5a188c06e80c50fb601a41eb83d90ad605b40b8831f06420b641548ccf01de1f7a034c0830fa6332c02b8c6f01ba03143ed82a70fba1be41d887e50f8e337c31686230bba09a403483a5076e1f7c09e85630252333467c814f068e01f46c885cf01ad0376665805707621f9463787c704d2337c0528cd100460edc3ef40c5862a01b408240c1845a01da041c06d0fc20cdc37c81e30f8e020c6658056810701b43f083370df206641d887e519be09a401183870fbd01b60f2808303ce1be403687d3065a271c3ed406d818201b43e340c181061654043c15f0921020e04380c5010608b470d4083810e003c12480870866317c0628057085a10743e387b3091a079c003879b0df2063406087e513c6337c04187aa818b13f400740878f8e01b40f386f90b2a1f4c19687db08e20f7c0b8849f0641020e31485f10f36079c37c87d3000e0cb40e287db00f7068c3b940218042079c007807b102e16546378e0f1a2e0f7c6608e4f02e2065404183610022205c010800f06ee0d7c6dc8087020e01b2041cc6f1af60ec41bb83b71b2a031203dc9751a4e020c01081e7001e271c2ca847318de063c7078d1707be015c0068e4f02de060c008837b1b7223bc426811707620edc137808f02c201b4081807b1afe262414040838042003c2ca8c6f1c1e0f7c727816f03060dec691402183ce003c2d1849f12c607940ef8d270106060c4ba81210022008444e872710f61e6c137818d0b0e0a244e3818f020e040c44a83d500ad0086007849f03ce258c0f28d27010625d400885a30242060c0e98ccb0992345c04880570042051c1ac835f02e6329c5eb8a3917ba0fec4eb400f852e377c21884331cee38042c98c6f1a7a0d840b6817106be06d46a1800f0a4e07a4107805b03b1031e22a814a8187064c48940779c9e1f9c433401b9322006c03b831e81670aac02f80dd1199021e5248a3902f227e4523848118a21a6435085bf1432111c07f806f144e021c0e04063831a018a03bc0770165013e42b804f12ba0cb43b040638b0611743f64061800223646ef806306c2345c03088d900c60d8c1b080c700063a4c653829501860b441ae86c90832043a061cc19182a306c6e683090a6a030a063c06306c20384668806680c700d403180c7052d035614a80ca80c70a54031803119a62d6403340cb86e6334c03340c791b2032c653835f0006031c6378e9307ae00cc64f856b1331032e06580c783ca018446c8d270572383c6468d17006605bc06a82290d06031a065c2950006) (ReplayFast.packedGroup 6 0x2c3b840cf80161d22066c00b0ddd02f6005875c816f002c38b40ab80161bc2052c00b0df9028e0058702812f002c399409580161c32049c00b0e31022e00586ec810b002c384407980161dea03bc00b0de901be005874480cf002c3a5405d80161c4a02cc00b0e35013e00587408083002c3a6403780161d9201ac00b0e5900b600586fe804f1d1c005c0010015005e01281bd0009002e4e4800b199631cc6688e01093e0a340cc800300ba079c04b89c5006a34bc0998183002e2e443bf836105d5002e700828d0332000c02e8d41012e33544e28093004e07d4341800b05ad009e01b807901c5005e0018026801f0adc685400b99a6000c6a080931c66048c700805d093e060c668836118f20edc00882f719ea2134031810700cd002602781a6800b295c0008a390016059c00489fb061a001452c83fd1436314c34f86a5145206b4528400b804a001452b83f9000228e44fd8a1b061a25cc34c869b0cb616746f581cf001e02142368d2f1952002c213400f804a000451c8005008e18e4036800b89e62942002c01700b212040048017040e295c0b38a5913f60c3450d844700de001450b8cab0016073c6f585f70cb6169c34c869114a6003c03b8040801704b400540058902005c52b8a1b088e27ec18680091452059c52c849707fa081c51c81a10426037c52582bb051e102401680ff0bd2179c2db8609065e00146ee4017804a121c52b400984060024095805914ae081452c80011472009427783f9002e00241848a530222046200bc121022214240318295002d02160128405142e100c52583e707f234bc0e7845b13f617b450d405980b2295c00480011472059c52c8a1b13f604ac042848101be292c1ac8a4f0f862942042c30d00de111c52c83fd18a61a64350863300ee29341888359001e00845278a5112da125446a407785c20c5c01c8a4a80b3295c529830914a600240b38a59143627ec434812b07fa03d2027c1670a1501360428059120e332c41d804d129a0eac02780530faa0dcc49d405980b201344a68c5f107639dc1d283c1078624ec4aa805318de241a029c1870ac6058c134830719f10136042805300ee24ec1db8ca11c5e332c026890680ef01dc042c3b112a901de1b980539996014c483804f0fa9014e1db819b19fa0162027c83b009e158c13f852d107a062c2c18a85050e189430a86290d7e183433185d30c5e1ba437580af076e252c73b8953019e148c09f8d39070601141a180851a8a02f428f88e6809f062c2c1852d04fe2a14143862d0c4620ec027894d199e0b6418180771275013e0c585830a5a09fc542828700a6013c4a1808b0eaa02ac04a86c312a50256296827f150a148c057894a81170ee417f838f0c4a176c31686490c52198c05280031a82025c2958341011604d445e89530c960d0c23581d10f5e166c3198d3905c6318c18c40538b0614b413f8a85050e189c35a893b061a07ec6a88db511cd013e027852d04fe345441e404f862a062c2c1852d04fe2a14143862d0c4620ec17f83391a2a192c4a68633199e3644077404d809e20ea01ac035045a000c0cc80971a82025404989c51a6e07d420b81b2804f040c5544025804a00045ee806114aa308c01384811a4e079431c8b7d1586075c2238c7b0156170409c80e50d4632e422d820507fa3092013c001051a2b0c611806114aa009405181e8804b00940eb8c22804b2b0c0308a55003a02940008bdd019a009423682d316fa30046548d6d00562152012cb7d019a018405b8153001229544e1806f033e017400e80a503c635b43cb80530dbe1df42db85b9004e050c0a08cc30a1a18b4026802502d502de000820d016d03360308a5500022f740868c16816f329c09340a3839e39445be40a1886618e2013c027016e1662039c11f1a020282027c05d0eaa0bfc0278047032e254c13f823d00e6028c06681251a5a149412340cd80ba1d5403f818702960f6c4aa40598b2e0164660883a80b3254c44781e30eaa0614066894908f21f540ed88cf117a09cc07381a51a6a023402c40cd825238bc4a640cb8ae62194078822d01c22d6201dccdb0075019e51d83171479017e00c89c080b318340df403580ba1a0a019c41f084601b2018c3610aa100be03785a51bd5005e6538111058e1f5a001c0cd00022364284801701aa0a5c00180590066017c017803118de04f40b785610aae046a00bc0170006032c14b401780b2017c018802f002e00cc01a817118de236400080cd0a1207a403389991a5a11dc14a856b02ca043a02cc17118de0334000805d13ca03840f480d906e62d640cb86d9006203c407687390ad630f46d4805918e105c66378e0f02df23640668d2703ce0004284803300ce1b2414a8cef00421a0c67a859505f103361ad835f06c631bc68b8e9307ae0f6466880330ad605b40b78205019a2662009c17902e20d6400983610021004e0098aaf03222aaa0b8c171061a0c2c5f94171956e0c245594013861a2f940098bea80d301a4023416782ce1edc637835b06c6081470b8cab06be25fc66881e882cf123c1af83d682c305c469e4155891a385a0a4c4d302a9045e2808149087a14040a48e171956045c02e8295102e082c1268ceb0235055669d8d871afd05267078117934231bc28082530402045c0b784a0826b05dc0b88135073d)))) (q (q (ReplayFast.packedGroup 6 0xedc06a808101160284069808f013a013c0468045075a0e0c0288a61048a04f2045c081011602046da80a300461ee405487808147028c19a806e814711543af8383012a0eb4617408b8fa201043af89288103011c0908081052a011c43c83370241020619a887a80d313a403440779a5a030a016c0470296035a011c3b101de31bc03b8ccb010200b4045802319bd020663780811b6a0462040c3b101de332c04580cd00ee337c31386b504d202e405584670102028c063834500c5033606683b101dd033605c80cd01b20cc41958063199203fa066cccb011602e414a806301d611541d6847d0556076c03b800d04d2033467d85930a1e03ec3b940cd9996003403b80cd011602e405181390842156c14240818c4a02e42c081c309a20202072c385030501a6212806881ab019c04c832f066a247c68a8018816702cc19480a0815b011c06a833706560442053c0ad0fb2029c07240e7839e02ea072c373127902b60568101020a02b4116828c815b03940268c6f1216246c31485f10202224c0c6832f128e02b44ab81ef03461dcc05d40ad82120924072804d18de242c48d832f128e224c31285db0c52183446980e7015a1fac46041098202000c0c6803c820b060444940698066011a007c00f00d1002e007800a809b003c0264103801e04ba023c00f008d03de007815681e3003c08740eb801e041206fc00f01bd03a600789ca80eb003c03a40a7801e029a06dc00f02ed035e007816a81ab003c0a940d3801e1472068c00f0971033e00781428193003c31e40c3801e0502060c00f195502fe007843c8177003c09f40b9801e04d2059c00f1239029600780d48143003c0674093801e024a04ec00f10590266007892e8123003c3c54079801e01e2047c00f0f9902360078924809f003c498403987b221841eb4021809e003e66e800e8027257c079400f8002079401082970176004c67a80391c1e003a01cc0a1052d003e09c8329001d004e0468001002611c401c88fd064100e6207849f013200e2046c9c70025021e090804b00ed004e00080030026024473185950921004e04882f507ea079414b802111c2345c1b080131caa04e40848329056e1e72009c0130305020605780a480cb017408185150a2501862bb8e1280a3000c01e404f98de04fa01ec00513f2013c5228a47007a290c0bc848713ce1a84340814d0a760ed2027c03d148627e40a68a470a7605e40288a49076a19fc34f8691143100f61af83610022292452389f906b228fc6c9800480530fe40308005083a0d640c1836106be2f5c0088be1194e035a00cc029120200640cc80628077244c00c8e0f00c500a6046890f00522454268801900c6383c489804f007600f446488c70fd603ac45c8d8508ce020201ec01900c600ec00dc6d90ad6065c078801b0166260200dc6d90ad60aac0cb811d1306027400d403b8032018c707817e8053006406d806280330234487804f10f6006462f89150ebe056448940198202030402b804f00522434047808d121e03a40c4832f1226077c45c8275003217440dc81290122244200cc019011a243c027887b008a062464b8087122900a600c80bb0326013c046890f10f6006405d89130ebe245462f80571cee03a40c4898705b203441db8917122204a46678679031e22e40af87ea8033013c4808019066e244a00cc901009e02fc48a83b10b260234487832d121a271c238842d005200ec62f80570186133c26a80b90216045413c88c9067e12a400c8773007a0192061c04f017e24541d88917011a243c196890d070203a443d81890202030c2eb811302be219a061c08d138e00a416c842d08e2164c48786670cf20dc41b78ccf05320d0c48882ef02fa136408540bf809e0234487832d121a21ec212875f0d72244c2bf89c7017e245a046c0f71202030c07b804f1202023409b80c9065a2432064c0fd01a6165423889c71c060324748844d130d04de07b81950006018c027890110f6012448a8e4f070a0cb448689c7017e014409b891681ef023462382a7121a013c19780f7122502360ca806310f6219c02788c901ce02bc0c48911011a22e402787eb121a0cbc0ef8912811b09cc0468ccb00ae04a40dd81bf0bfe18340564195832a24040ccce0f018506560278e0f054e370448940c199ce03020c9c47d027d01a602480688277131c43840538752014a08bc23f027500a605d802880a3045c028405b8aea016a011c269004506461c18db6813313fc04c40f5864e03d2009c2cf0025063e13a808d036d02ee2ca892308e2124424f88fd0d99006e05d801a831b1f64449804501c9002e0058a5e825f002c0974069801601a2061c00b0185055e0058156821f002c087410580160412006c00b001901c60058070830b002c4ee417f801620c2053c00b014d05de0058a8082e7002c11841718016130a003c00b000d05be0058aec8273002c09c416b801633120b2c00b08dd054e00588c28297002c32f4143801638a20a0c00b0ead04fe00581e8826b002c380412d80161caa095c00b0e39049e0058726824b002c38f412380161c1a090c00b0e45047e005873a8237002c390411980161bca088c00b0e510436005876c8207002c3b440ff80161bea07ac00b0e8503be005870481db002c39f40e580161d62071c00b0e49036600586f681ab) (ReplayFast.packedGroup 5 0xe60118047066a018a01bc20d0a1100ce0c1810700a100c60b182d90071009e1b18030803723cc0a2401982ce000400c8921003609840b68d3c803731bc00d80bb0002006473b8d4309b211dc02d8361007d006e0b0801991b2000472a80d102aa03040008019059e006c63780bb00be276c341401b830631bc05d805f1a5a018414a80f080331f2405f401393d203a40ec4007800e00640018012803331bc00680bb057202c403b400d98de332c00680190036009c19b8122804f006c15c80bf000e00340348025001608f405d80190b0e09bc0348ccb0762009c19b81650a9636d404280b709a61454019815d006e13d40ad86bb08ca182c02e807b1a6500de25780e1007e07ac10a860f0be6071a019c4d3001608f42c3826f13c238f40a481a30c4a14e429b8773035e1194032402799960ec419b80588037001c05d800d0032002c2c380690762061c00d8269004e08f44f081a306560cdc3b9810c804f002c1348ccb0762025c3fc832f0a961fac452401b857202fc03480248033002c2c380691996011c081823d051218a42f881c6801b002c034800719960ec4021800d008e040c024823d00f2024c1348013131a0292006c007066e002c1b9804319960ec44af80f305920cc401b812700ae02f4134818709a20372003c2b9017e006c006800f006601b401380bb000e0064011813901c9006600c801a800f002c007806d001a094c19b800f0572008c6ce812d015a036c07e863b1a5a001c17382af1c3a0fda013c00d0b0a003c1d881db051a009423c822d0032008c04b812502560e14269846700aa14c4354401b8006006c116802704fe034c19b8138804f0a34005401b800200f200cc3370019003e024804b0045003600780468017002c00d800d00760dcc00c400b80160034040802701da01143e2402781020124043400b801a019c05f800300ea298c00d83b10076006466c80bb009e3a4c534800b1992009c19b80a7102a2092013c041004e0eac04a400b8186002c1c28acc809f0034027801a80cf00342c9801b07ae013e1e0801900770cc419a80ec8037003402680a100760dcc006804d00361b0c050803b866600ea00dc08f014200340018081009a012404c80bf00ea090a006c00d052a0062006cccb00fa022c02783b1054e003405d801b0fd5003617f821d0102003403f833502720254033804100de033c0138023084211541c181910a2a3a0456c81470d7a150a03fc0810142023c04e808d01a60264022807f0706060c10c89fc811739dc1af80bb011601f603e80b28117164c69687eb01be1412027c0af009d01f619a80f4809f263c03e8ccb0762)) (q (ReplayFast.packedGroup 4 0x5a008c001007a02ec01c800d004a1dcc2648e3b0022080c23d8027003500460088033028e008c048832f0f0d0096000803d017600e40068d1303560314020820d040600940138184804b00045548b69004a2f7c0148ca717c22e7c4b481508083000405d8039001a344c0d580c5007a073c00f83b10309007e0128001007a004400f8aa916d22f7c014844701f205441878790807f098c4f98caf0f8100e600180011ca900ce0198010803702ec3b9801a806b003c0064031830a00140bd803c8037002c0b280c9065e006a016c00701950036637800d18be00343618031076200b401a889e805b002c00680bb006200d402b802d0c760b6473b8163076e226201ac335008d00c60068c5f0072002c1d8809702e2048c023818b001a324c31685dd0b26132c0af817305e600d402983ab12f6053c0448126801b01b4018803f001a038a01fc031076200e40368ccb001608fc0c580471c7a189c35a809702e2048c14a812700d6014c2ae80351b6a046a018c031078a335c018c047066e00c40418031008e0cd4016800b00da00e4153889701763a0c08b4031808e0cdc01882950ff900c60238337076200c414a80a680630f040058047066e0a54197888b1a2a00c4446403b83e6135c0ba825a807300ec14a80388077008c02383370f31) (q (ReplayFast.packedGroup 3 0x31bc053800b01ce0024012800715522f7c5b48bd3003a067c147802b005e02d40118013006e007a003c035001a09a4132807102620062002c00100220014146802c800b000c0b48011000a001c053813b18de15ca003c005001a000c0008011051a002c2b987b10476137401d87bb002a099469b80170036004a002cccb001a001c637800b0006003c002813b0002004401881331bbe008c00940198f76011408f4011803231bc008401f8006005c00f40118002377c00840138026008200ac0150041009e0e780f6804b02c40104023813e008200dc09b004100460018ccb00720034005801100e61a0c11d823d007e) (ReplayFast.packedGroup 1 0x180011caa00040028011000e000c01e8035009a003405f816f08422fd455a8b73004e000c728803c800f000c0008005007a00d400680110276))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19716 : (runProg 6 (evenMask 217) (s19716,get4 s19716 0) p19716).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h82 h84 h86 h88 h98 h104 h106 h108 h112
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u82 (R u65 Z71 65) 82) 98)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u94 := (R u88 (R u86 (R u82 Z1113 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u113 (R u98 (R u82 Z2577 82) 98) 113)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u90 := (R (R (R u82 (R (R Z914 u66 66) u81 81) 82) u84 84) u114 114)
  have u26 := (R u90 Z1288 90)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s19716 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5068 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 Z1318 90),(R Z6728 u70 70),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u49 Z2595 49),(R Z7702 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3542⟩,⟨⟨(R Z268 u22 22),(R Z5263 u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1627 u24 24),(R Z6920 u70 70),(R Z1627 u24 24),(R Z1627 u24 24)⟩,Z2859,Z3747⟩,⟨⟨Z565,Z5708,Z565,Z565⟩,⟨(R u40 Z1927 40),(R Z7081 u85 85),(R u40 Z1927 40),(R u40 Z1927 40)⟩,Z3112,Z4748⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z5854,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z2251,(R Z7453 u85 85),Z2251,Z2251⟩,(R u63 Z3266 63),Z4910⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5136,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1382,(R Z6790 u85 85),Z1382,Z1382⟩,⟨Z2665,(R Z7729 u94 94),Z2665,Z2665⟩,Z3604⟩,⟨⟨(R u79 Z344 79),(R Z5289 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1787,(R Z6967 u70 70),Z1787,Z1787⟩,(R u113 Z2947 113),Z3816⟩,⟨⟨(R Z615 u108 108),Z5731,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R (R Z2028 u104 104) u111 111),Z7115,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R u127 Z3162 127),(R Z4772 u84 84)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6163 u118 118),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2345 u111 111),(R Z7573 u108 108),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3323,(R Z4932 u84 84)⟩⟩,⟨⟨⟨Z139,Z5157,Z139,Z139⟩,⟨Z1414,(R Z6824 u108 108),Z1414,Z1414⟩,(R u49 Z2701 49),Z3663⟩,⟨⟨(R u65 Z437 65),Z5472,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1826,(R (R Z6988 u70 70) u94 94),Z1826,Z1826⟩,(R u106 Z2994 106),Z3861⟩,⟨⟨Z676,Z5763,Z676,Z676⟩,⟨(R (R u40 Z2056 40) u48 48),(R Z7166 u108 108),(R (R u40 Z2056 40) u48 48),(R (R u40 Z2056 40) u48 48)⟩,Z3200,Z4850⟩,⟨⟨(R (R Z992 u18 18) u24 24),(R (R Z6515 u94 94) u108 108),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u112 (R u106 Z2385 106) 112),(R Z7623 u108 108),(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,Z3380,Z5000⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z5220 u84 84),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z6874 u108 108),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,(R Z2779 u22 22),Z3716⟩,⟨⟨(R u106 (R u90 Z501 90) 106),Z5660,(R u106 (R u90 Z501 90) 106),(R u106 (R u90 Z501 90) 106)⟩,⟨Z1894,(R Z7033 u70 70),Z1894,Z1894⟩,(R u127 Z3057 127),Z4149⟩,⟨⟨(R u15 Z731 15),Z5802,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u106 (R u98 Z2180 98) 106),(R Z7411 u85 85),(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,(R u63 Z3242 63),Z4873⟩,⟨⟨(R u88 Z1216 88),(R Z6679 u108 108),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u49 Z2509 49),(R Z7642 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3460,Z5026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z5092,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u90 (R u82 Z1329 82) 90),Z6735,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R u49 Z2610 49),(R (R Z7707 u94 94) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3561⟩,⟨⟨(R Z273 u22 22),(R Z5268 u84 84),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1631 u24 24),(R (R Z6934 u70 70) u85 85),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u40 Z2873 40),Z3767⟩,⟨⟨Z581,Z5715,Z581,Z581⟩,⟨(R u40 Z1938 40),Z7099,(R u40 Z1938 40),(R u40 Z1938 40)⟩,(R Z3121 u108 108),Z4755⟩,⟨⟨(R u15 Z763 15),(R Z6011 u108 108),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z7465 u85 85),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,(R u63 Z3273 63),Z4915⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5140,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1392,(R Z6807 u94 94),Z1392,Z1392⟩,⟨Z2670,(R (R Z7789 u108 108) u118 118),Z2670,Z2670⟩,Z3616⟩,⟨⟨(R u40 Z360 40),(R Z5301 u84 84),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1797,(R (R Z6971 u70 70) u94 94),Z1797,Z1797⟩,(R u113 Z2956 113),Z3828⟩,⟨⟨(R u15 Z622 15),Z5742,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u40 Z2034 40),(R Z7122 u94 94),(R u40 Z2034 40),(R u40 Z2034 40)⟩,(R u127 Z3166 127),(R Z4776 u84 84)⟩,⟨⟨Z941,Z6242,Z941,Z941⟩,⟨Z2357,(R Z7579 u94 94),Z2357,Z2357⟩,Z3327,Z4955⟩⟩,⟨⟨⟨Z160,Z5163,Z160,Z160⟩,⟨(R u90 Z1424 90),Z6828,(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u49 Z2719 49),Z3686⟩,⟨⟨(R u65 Z450 65),Z5599,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u40 Z1836 40),(R Z7006 u70 70),(R u40 Z1836 40),(R u40 Z1836 40)⟩,(R u90 Z3004 90),Z3868⟩,⟨⟨Z689,Z5774,Z689,Z689⟩,⟨(R Z2104 u42 42),(R Z7172 u118 118),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R Z3224 u118 118),Z4856⟩,⟨⟨(R Z1045 u22 22),(R Z6583 u108 108),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u112 Z2389 112),Z7627,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3415,Z5004⟩⟩,⟨⟨⟨Z194,(R Z5245 u84 84),Z194,Z194⟩,⟨Z1516,Z6878,Z1516,Z1516⟩,(R u63 Z2820 63),Z3725⟩,⟨⟨(R u15 Z519 15),Z5670,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1901,Z7055,Z1901,Z1901⟩,Z3071,Z4577⟩,⟨⟨(R u15 Z737 15),Z5808,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2191,(R (R Z7423 u85 85) u94 94),Z2191,Z2191⟩,(R u127 Z3249 127),Z4878⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R Z6695 u118 118),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u49 Z2515 49),Z7675,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3467,Z5033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5118,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1341,Z6745,Z1341,Z1341⟩,⟨(R u113 Z2624 113),(R Z7720 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3579⟩,⟨⟨(R u15 Z320 15),(R Z5275 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6943 u70 70) u85 85),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2906 u104 104) u118 118),Z3794⟩,⟨⟨Z588,Z5720,Z588,Z588⟩,⟨(R u98 Z1955 98),Z7104,(R u98 Z1955 98),(R u98 Z1955 98)⟩,(R u63 Z3125 63),Z4759⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z6038 u70 70),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z2300,(R (R Z7480 u85 85) u108 108),Z2300,Z2300⟩,(R u127 Z3295 127),(R Z4922 u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5147,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1400,Z6814,Z1400,Z1400⟩,⟨Z2681,(R (R Z7846 u108 108) u118 118),Z2681,Z2681⟩,Z3620⟩,⟨⟨(R u88 Z396 88),(R Z5306 u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1812 u97 97),(R (R Z6977 u70 70) u108 108),(R Z1812 u97 97),(R Z1812 u97 97)⟩,Z2966,Z3843⟩,⟨⟨(R u79 Z647 79),Z5751,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u40 Z2042 40),(R Z7127 u94 94),(R u40 Z2042 40),(R u40 Z2042 40)⟩,Z3186,(R Z4782 u84 84)⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z6290,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R (R Z2370 u42 42) u48 48),(R Z7585 u94 94),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,Z3355,Z4981⟩⟩,⟨⟨⟨Z164,Z5169,Z164,Z164⟩,⟨(R u90 Z1436 90),(R (R Z6834 u94 94) u108 108),(R u90 Z1436 90),(R u90 Z1436 90)⟩,Z2755,Z3692⟩,⟨⟨(R Z480 u26 26),Z5615,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u98 Z1848 98),(R Z7024 u70 70),(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u63 Z3024 63),Z3878⟩,⟨⟨Z695,Z5782,Z695,Z695⟩,⟨(R u106 Z2110 106),Z7340,(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R (R Z3228 u94 94) u118 118),Z4860⟩,⟨⟨(R Z1153 u24 24),Z6599,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7632 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3432,Z5011⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5249 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6886 u70 70) u85 85),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z2840 127),Z3730⟩,⟨⟨(R u79 Z544 79),Z5679,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1912,Z7067,Z1912,Z1912⟩,Z3087,Z4736⟩,⟨⟨(R u79 Z744 79),Z5816,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2214,(R Z7430 u85 85),Z2214,Z2214⟩,(R u127 Z3254 127),Z4891⟩,⟨⟨(R Z1260 u26 26),(R Z6713 u70 70),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2530 113),(R Z7681 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3510,Z5049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5128,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1369,(R Z6781 u85 85),Z1369,Z1369⟩,⟨(R u113 Z2636 113),(R (R (R Z7725 u94 94) u108 108) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3595⟩,⟨⟨(R u79 Z335 79),(R Z5280 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1765,(R (R Z6960 u70 70) u94 94),Z1765,Z1765⟩,(R u49 Z2932 49),Z3810⟩,⟨⟨Z602,Z5726,Z602,Z602⟩,⟨Z2003,Z7109,Z2003,Z2003⟩,(R u63 Z3140 63),Z4765⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z6099 u70 70),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z2330,(R (R Z7486 u85 85) u118 118),Z2330,Z2330⟩,Z3317,(R Z4927 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5152,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1404,(R Z6818 u94 94),Z1404,Z1404⟩,⟨(R (R Z2696 u84 84) u114 114),(R Z7852 u118 118),(R (R Z2696 u84 84) u114 114),(R (R Z2696 u84 84) u114 114)⟩,Z3647⟩,⟨⟨(R u1 Z414 1),Z5455,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1818,(R Z6981 u70 70),Z1818,Z1818⟩,(R (R Z2989 u26 26) u42 42),Z3854⟩,⟨⟨(R u79 Z659 79),Z5756,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R u40 Z2051 40) u48 48),Z7151,(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,Z3196,Z4838⟩,⟨⟨Z979,(R Z6443 u118 118),Z979,Z979⟩,⟨(R u112 Z2376 112),Z7604,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3373,Z4991⟩⟩,⟨⟨⟨Z174,Z5190,Z174,Z174⟩,⟨Z1470,(R Z6838 u94 94),Z1470,Z1470⟩,(R Z2775 u22 22),Z3701⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z5638,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1871,(R (R (R Z7029 u70 70) u108 108) u118 118),Z1871,Z1871⟩,(R u127 Z3049 127),Z3883⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z5790,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u106 (R u98 Z2167 98) 106),(R Z7349 u94 94),(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,(R u63 Z3237 63),Z4867⟩,⟨⟨(R Z1181 u85 85),Z6659,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112),(R (R Z7638 u94 94) u108 108),(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112)⟩,Z3451,Z5020⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R Z5258 u84 84),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6896 u70 70) u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z2849 127),Z3741⟩,⟨⟨(R u79 Z555 79),Z5700,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1920 u97 97),(R Z7074 u85 85),(R Z1920 u97 97),(R Z1920 u97 97)⟩,Z3096,Z4742⟩,⟨⟨(R u79 Z749 79),Z5830,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R (R Z7439 u85 85) u94 94) u108 108),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,(R u127 Z3261 127),Z4901⟩,⟨⟨(R u90 Z1267 90),(R Z6719 u70 70),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u49 Z2542 49),(R Z7687 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3525,(R Z5061 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5070 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z6729 u70 70) u118 118),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u49 Z2597 49),(R (R Z7703 u94 94) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3543⟩,⟨⟨(R Z270 u22 22),(R Z5265 u84 84),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1628 u24 24),(R Z6928 u70 70),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u40 Z2862 40),Z3756⟩,⟨⟨Z569,Z5709,Z569,Z569⟩,⟨(R u40 Z1928 40),Z7095,(R u40 Z1928 40),(R u40 Z1928 40)⟩,Z3115,Z4749⟩,⟨⟨(R u15 Z759 15),Z5855,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2252,(R (R Z7459 u85 85) u118 118),Z2252,Z2252⟩,(R u63 Z3268 63),Z4911⟩⟩,⟨⟨⟨Z88,Z5137,Z88,Z88⟩,⟨Z1388,(R (R Z6791 u85 85) u118 118),Z1388,Z1388⟩,⟨Z2666,(R (R Z7730 u94 94) u118 118),Z2666,Z2666⟩,Z3613⟩,⟨⟨(R u79 Z346 79),(R Z5290 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1788,(R Z6968 u70 70),Z1788,Z1788⟩,(R u113 Z2952 113),Z3817⟩,⟨⟨(R Z617 u108 108),Z5738,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R Z2029 u111 111),(R Z7116 u118 118),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u127 Z3163 127),(R Z4773 u84 84)⟩,⟨⟨Z917,Z6166,Z917,Z917⟩,⟨(R Z2347 u111 111),Z7575,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3324,(R Z4934 u84 84)⟩⟩,⟨⟨⟨Z141,Z5159,Z141,Z141⟩,⟨(R Z1420 u26 26),Z6825,(R Z1420 u26 26),(R Z1420 u26 26)⟩,(R u49 Z2705 49),Z3665⟩,⟨⟨(R u65 Z446 65),Z5479,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1827,(R (R Z6989 u70 70) u94 94),Z1827,Z1827⟩,(R u90 Z2998 90),Z3863⟩,⟨⟨Z682,Z5765,Z682,Z682⟩,⟨Z2083,(R Z7168 u118 118),Z2083,Z2083⟩,Z3201,Z4851⟩,⟨⟨(R (R Z993 u18 18) u24 24),(R Z6521 u94 94),(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨(R u112 (R u106 Z2386 106) 112),(R Z7624 u108 108),(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,Z3397,Z5001⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R Z5236 u84 84),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨Z1503,(R Z6875 u108 108),Z1503,Z1503⟩,Z2806,Z3719⟩,⟨⟨(R u106 (R u90 Z504 90) 106),Z5661,(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨Z1896,(R (R Z7034 u70 70) u118 118),Z1896,Z1896⟩,(R u127 Z3061 127),Z4151⟩,⟨⟨(R u15 Z732 15),Z5804,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u106 (R u98 Z2182 98) 106),(R (R Z7412 u85 85) u94 94),(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,(R u63 Z3244 63),Z4874⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),(R (R Z6683 u108 108) u118 118),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u49 Z2510 49),Z7657,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3463,Z5027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z5093,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u90 Z1330 90),Z6736,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u113 Z2621 113),(R Z7709 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3572⟩,⟨⟨Z300,(R Z5269 u84 84),Z300,Z300⟩,⟨(R u88 Z1649 88),(R (R (R Z6935 u70 70) u85 85) u94 94),(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R Z2881 u24 24),Z3773⟩,⟨⟨Z582,Z5716,Z582,Z582⟩,⟨(R u40 Z1939 40),Z7101,(R u40 Z1939 40),(R u40 Z1939 40)⟩,(R Z3122 u108 108),Z4756⟩,⟨⟨(R u15 Z764 15),Z6019,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2267 u48 48),(R (R Z7466 u85 85) u118 118),(R Z2267 u48 48),(R Z2267 u48 48)⟩,(R u127 Z3291 127),Z4918⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5143,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1393,Z6809,Z1393,Z1393⟩,⟨Z2673,(R (R Z7810 u108 108) u118 118),Z2673,Z2673⟩,Z3617⟩,⟨⟨(R u40 Z366 40),(R Z5302 u84 84),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1798,(R Z6973 u70 70),Z1798,Z1798⟩,(R u113 Z2958 113),Z3830⟩,⟨⟨(R u15 Z634 15),Z5745,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u40 Z2036 40),(R (R Z7123 u94 94) u108 108),(R u40 Z2036 40),(R u40 Z2036 40)⟩,Z3175,(R Z4778 u84 84)⟩,⟨⟨Z960,Z6246,Z960,Z960⟩,⟨Z2358,(R Z7582 u94 94),Z2358,Z2358⟩,Z3328,Z4957⟩⟩,⟨⟨⟨Z161,Z5164,Z161,Z161⟩,⟨Z1426,(R Z6830 u94 94),Z1426,Z1426⟩,(R u113 Z2738 113),Z3689⟩,⟨⟨(R u65 Z452 65),Z5606,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u40 Z1837 40),(R Z7008 u70 70),(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u106 (R u90 Z3007 90) 106),Z3873⟩,⟨⟨Z690,Z5776,Z690,Z690⟩,⟨(R Z2105 u42 42),(R Z7299 u85 85),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R (R Z3225 u94 94) u118 118),Z4857⟩,⟨⟨(R Z1046 u22 22),Z6587,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u112 Z2390 112),(R Z7628 u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3417,Z5006⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5246 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z6879 u118 118),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,(R u63 Z2826 63),Z3726⟩,⟨⟨(R u15 Z531 15),Z5671,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1905,(R Z7057 u94 94),Z1905,Z1905⟩,Z3074,Z4579⟩,⟨⟨(R u15 Z741 15),Z5809,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2192,(R Z7425 u85 85),Z2192,Z2192⟩,(R u127 Z3250 127),Z4881⟩,⟨⟨Z1235,Z6699,Z1235,Z1235⟩,⟨(R u49 Z2518 49),(R Z7676 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3498,Z5034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5125,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1343,(R Z6746 u118 118),Z1343,Z1343⟩,⟨(R u113 Z2632 113),(R (R Z7721 u94 94) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3587⟩,⟨⟨(R u79 Z328 79),(R Z5276 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z6944 u70 70) u85 85) u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2912,Z3795⟩,⟨⟨Z590,Z5722,Z590,Z590⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z7105 u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,(R u63 Z3126 63),Z4760⟩,⟨⟨(R u79 Z789 79),(R (R Z6083 u70 70) u108 108),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2316,(R (R (R Z7481 u85 85) u108 108) u118 118),Z2316,Z2316⟩,(R u127 (R u112 Z3296 112) 127),(R Z4924 u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5148,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1401,Z6815,Z1401,Z1401⟩,⟨Z2690,(R (R Z7848 u108 108) u118 118),Z2690,Z2690⟩,Z3642⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z5310 u84 84),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R Z1813 u97 97),(R Z6978 u70 70),(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R Z2986 u42 42),Z3845⟩,⟨⟨(R u79 Z656 79),Z5752,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u40 Z2043 40),(R Z7143 u118 118),(R u40 Z2043 40),(R u40 Z2043 40)⟩,Z3188,(R Z4783 u84 84)⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z6291,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R (R Z2371 u42 42) u48 48),(R (R Z7586 u94 94) u118 118),(R (R Z2371 u42 42) u48 48),(R (R Z2371 u42 42) u48 48)⟩,Z3357,Z4982⟩⟩,⟨⟨⟨Z165,Z5171,Z165,Z165⟩,⟨(R Z1445 u84 84),(R Z6835 u94 94),(R Z1445 u84 84),(R Z1445 u84 84)⟩,Z2764,Z3694⟩,⟨⟨(R Z481 u42 42),Z5616,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1854,(R (R Z7025 u70 70) u118 118),Z1854,Z1854⟩,(R u63 Z3025 63),Z3879⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z5786,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u106 Z2112 106),(R Z7341 u118 118),(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R (R Z3229 u94 94) u118 118),Z4863⟩,⟨⟨(R Z1154 u24 24),(R Z6611 u108 108),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7634 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3434,Z5012⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5255 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6888 u70 70),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z2841 127),Z3732⟩,⟨⟨(R u79 Z545 79),Z5686,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1917,(R Z7069 u85 85),Z1917,Z1917⟩,Z3091,Z4739⟩,⟨⟨(R u79 Z745 79),Z5823,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2229,(R Z7431 u85 85),Z2229,Z2229⟩,(R u127 Z3256 127),Z4893⟩,⟨⟨(R u90 Z1262 90),(R Z6715 u70 70),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u113 Z2531 113),(R Z7683 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3512,Z5054⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z5129,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z1375,(R (R Z6782 u85 85) u94 94),Z1375,Z1375⟩,⟨Z2645,(R (R Z7726 u94 94) u108 108),Z2645,Z2645⟩,Z3598⟩,⟨⟨(R u79 Z340 79),(R Z5282 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1770,(R Z6963 u70 70),Z1770,Z1770⟩,(R u113 Z2940 113),Z3811⟩,⟨⟨Z608,Z5727,Z608,Z608⟩,⟨(R (R Z2024 u104 104) u111 111),Z7110,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R u127 Z3151 127),Z4767⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z6106,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z2338,(R Z7487 u85 85),Z2338,Z2338⟩,Z3318,(R Z4928 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5154,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1411,Z6820,Z1411,Z1411⟩,(R (R Z2697 u84 84) u114 114),Z3649⟩,⟨⟨(R u1 Z415 1),Z5462,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u40 Z1823 40),(R (R Z6983 u70 70) u94 94),(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R (R Z2990 u26 26) u42 42),Z3858⟩,⟨⟨(R u79 Z660 79),Z5758,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R u40 Z2052 40) u48 48),(R Z7161 u118 118),(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,Z3197,Z4839⟩,⟨⟨Z980,Z6447,Z980,Z980⟩,⟨(R u112 Z2378 112),(R Z7618 u108 108),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3375,Z4992⟩⟩,⟨⟨⟨Z176,Z5191,Z176,Z176⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z6854 u118 118),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,(R Z2776 u22 22),Z3703⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z5653,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1873,(R (R Z7030 u70 70) u108 108),Z1873,Z1873⟩,(R u127 Z3050 127),Z3885⟩,⟨⟨(R u15 Z726 15),Z5791,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u106 (R u98 Z2170 98) 106),(R Z7350 u94 94),(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,(R u63 Z3238 63),Z4868⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R Z6667 u118 118),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),(R Z7639 u94 94),(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,Z3452,Z5021⟩⟩,⟨⟨⟨Z249,(R Z5259 u84 84),Z249,Z249⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6898 u70 70),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z2850 127),Z3743⟩,⟨⟨(R u79 Z556 79),Z5705,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1922 u97 97),(R Z7078 u85 85),(R Z1922 u97 97),(R Z1922 u97 97)⟩,Z3099,Z4743⟩,⟨⟨(R u79 Z751 79),Z5831,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z7440 u85 85) u94 94),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,(R u127 (R Z3263 u111 111) 127),Z4902⟩,⟨⟨(R u90 Z1268 90),(R (R Z6720 u70 70) u94 94),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u49 Z2543 49),(R Z7699 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3536,(R Z5062 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5071 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z6730 u70 70),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u49 Z2598 49),(R Z7704 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3553⟩,⟨⟨(R Z271 u22 22),(R Z5266 u84 84),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1629,(R Z6929 u70 70),Z1629,Z1629⟩,(R u40 Z2865 40),Z3763⟩,⟨⟨Z579,Z5712,Z579,Z579⟩,⟨Z1933,(R Z7096 u94 94),Z1933,Z1933⟩,(R Z3118 u108 108),Z4750⟩,⟨⟨(R u15 Z760 15),Z5856,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2262,(R (R Z7463 u85 85) u108 108),Z2262,Z2262⟩,(R u63 Z3269 63),Z4912⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5138,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1389,(R Z6792 u85 85),Z1389,Z1389⟩,⟨Z2667,(R Z7731 u94 94),Z2667,Z2667⟩,Z3614⟩,⟨⟨Z353,(R Z5291 u84 84),Z353,Z353⟩,⟨Z1789,(R (R Z6969 u70 70) u118 118),Z1789,Z1789⟩,(R u113 Z2953 113),Z3823⟩,⟨⟨Z618,Z5740,Z618,Z618⟩,⟨(R u40 Z2031 40),Z7117,(R u40 Z2031 40),(R u40 Z2031 40)⟩,(R u127 Z3164 127),(R Z4774 u84 84)⟩,⟨⟨Z922,Z6167,Z922,Z922⟩,⟨Z2348,(R Z7576 u118 118),Z2348,Z2348⟩,Z3325,(R Z4935 u84 84)⟩⟩,⟨⟨⟨Z158,Z5160,Z158,Z158⟩,⟨(R u90 Z1421 90),Z6826,(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R u49 Z2706 49),Z3668⟩,⟨⟨(R u65 Z447 65),Z5597,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1828,(R (R (R Z6990 u70 70) u94 94) u118 118),Z1828,Z1828⟩,(R u106 (R u90 Z3001 90) 106),Z3864⟩,⟨⟨Z685,Z5766,Z685,Z685⟩,⟨Z2095,(R Z7170 u118 118),Z2095,Z2095⟩,Z3209,Z4853⟩,⟨⟨(R Z995 u24 24),(R (R Z6526 u94 94) u118 118),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u112 (R u106 Z2387 106) 112),(R (R Z7625 u108 108) u118 118),(R u112 (R u106 Z2387 106) 112),(R u112 (R u106 Z2387 106) 112)⟩,Z3412,Z5002⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R Z5237 u84 84),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨Z1504,(R (R Z6876 u108 108) u118 118),Z1504,Z1504⟩,(R u63 Z2814 63),Z3722⟩,⟨⟨Z512,Z5662,Z512,Z512⟩,⟨Z1899,(R Z7035 u70 70),Z1899,Z1899⟩,(R u127 Z3062 127),(R Z4209 u84 84)⟩,⟨⟨(R u15 Z734 15),Z5805,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z7415 u85 85),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,(R u63 Z3247 63),Z4875⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),(R Z6687 u108 108),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u49 Z2511 49),(R Z7658 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3464,Z5028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5115,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z6737 u94 94),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R u113 Z2622 113),(R Z7711 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3575⟩,⟨⟨(R u15 Z308 15),(R Z5272 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1655 u94 94),(R (R Z6938 u70 70) u85 85),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u88 Z2892 88),Z3774⟩,⟨⟨Z585,Z5717,Z585,Z585⟩,⟨(R u40 Z1940 40),(R Z7102 u108 108),(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R Z3123 u108 108),Z4757⟩,⟨⟨(R u15 Z766 15),(R Z6023 u118 118),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z7467 u85 85),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,(R u127 Z3292 127),Z4919⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5145,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1394,Z6812,Z1394,Z1394⟩,⟨Z2678,(R Z7817 u118 118),Z2678,Z2678⟩,Z3618⟩,⟨⟨(R Z374 u24 24),(R Z5304 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1799,(R Z6974 u70 70),Z1799,Z1799⟩,Z2961,Z3832⟩,⟨⟨(R u79 Z645 79),Z5746,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u40 Z2037 40),(R Z7125 u94 94),(R u40 Z2037 40),(R u40 Z2037 40)⟩,Z3177,(R Z4779 u84 84)⟩,⟨⟨Z963,(R Z6250 u94 94),Z963,Z963⟩,⟨Z2368,(R (R Z7583 u94 94) u108 108),Z2368,Z2368⟩,Z3352,Z4964⟩⟩,⟨⟨⟨Z162,Z5166,Z162,Z162⟩,⟨(R u90 Z1432 90),(R Z6831 u94 94),(R u90 Z1432 90),(R u90 Z1432 90)⟩,(R u113 Z2743 113),Z3690⟩,⟨⟨Z455,Z5607,Z455,Z455⟩,⟨Z1838,(R (R Z7011 u70 70) u108 108),Z1838,Z1838⟩,(R u106 (R u90 Z3010 90) 106),Z3874⟩,⟨⟨Z691,Z5780,Z691,Z691⟩,⟨(R Z2107 u42 42),Z7331,(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R Z3226 u94 94),Z4858⟩,⟨⟨(R Z1048 u22 22),Z6591,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2391 106),(R Z7630 u118 118),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3418,Z5009⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z5247 u84 84),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z6881 u118 118),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,(R u127 Z2834 127),Z3727⟩,⟨⟨(R u79 Z539 79),Z5677,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1906,Z7064,Z1906,Z1906⟩,Z3085,Z4733⟩,⟨⟨(R u79 Z742 79),Z5814,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2198,(R Z7426 u85 85),Z2198,Z2198⟩,(R u127 Z3252 127),Z4882⟩,⟨⟨(R Z1256 u26 26),Z6707,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u49 Z2522 49),(R Z7679 u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3500,Z5042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5126,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1364,Z6747,Z1364,Z1364⟩,⟨(R u113 Z2633 113),(R (R Z7723 u94 94) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3589⟩,⟨⟨(R u79 Z331 79),(R Z5277 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u106 (R u98 Z1749 98) 106),(R (R Z6945 u70 70) u85 85),(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,(R u49 Z2920 49),Z3797⟩,⟨⟨Z593,Z5723,Z593,Z593⟩,⟨Z1977,Z7106,Z1977,Z1977⟩,(R u63 Z3127 63),Z4762⟩,⟨⟨(R u79 Z790 79),(R Z6087 u70 70),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2318,(R (R Z7482 u85 85) u108 108),Z2318,Z2318⟩,(R u127 (R u112 Z3298 112) 127),(R Z4925 u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5149,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1402,(R Z6816 u118 118),Z1402,Z1402⟩,⟨(R Z2694 u114 114),(R Z7849 u118 118),(R Z2694 u114 114),(R Z2694 u114 114)⟩,Z3644⟩,⟨⟨Z406,(R Z5311 u84 84),Z406,Z406⟩,⟨(R Z1814 u97 97),(R Z6979 u70 70),(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R Z2987 u26 26),Z3847⟩,⟨⟨(R u79 Z657 79),Z5753,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u40 Z2046 40),Z7144,(R u40 Z2046 40),(R u40 Z2046 40)⟩,Z3194,Z4827⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z6318 u85 85),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R (R Z2374 u42 42) u48 48),(R Z7587 u94 94),(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,Z3359,Z4989⟩⟩,⟨⟨⟨Z166,Z5178,Z166,Z166⟩,⟨Z1447,(R Z6836 u94 94),Z1447,Z1447⟩,Z2767,Z3697⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z5623,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u98 Z1860 98),(R Z7026 u70 70),(R u98 Z1860 98),(R u98 Z1860 98)⟩,(R u63 Z3037 63),Z3880⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z5787,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u106 Z2115 106),(R Z7344 u94 94),(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u63 Z3233 63),Z4865⟩,⟨⟨(R u88 Z1161 88),(R Z6623 u118 118),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7635 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3437,Z5018⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5256 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6889 u70 70),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u127 Z2846 127),Z3735⟩,⟨⟨(R u79 Z550 79),Z5693,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1918 u97 97),(R Z7070 u85 85),(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z3093,Z4740⟩,⟨⟨(R u79 Z747 79),Z5825,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z7432 u85 85) u118 118),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,(R u127 Z3257 127),Z4895⟩,⟨⟨(R u90 Z1264 90),(R (R Z6716 u70 70) u85 85),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u113 Z2534 113),(R Z7685 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3517,Z5056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5130,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1376,(R Z6785 u85 85),Z1376,Z1376⟩,⟨Z2647,(R Z7727 u94 94),Z2647,Z2647⟩,Z3601⟩,⟨⟨(R u79 Z341 79),(R Z5283 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1782,(R Z6965 u70 70),Z1782,Z1782⟩,(R u113 Z2943 113),Z3813⟩,⟨⟨(R Z613 u108 108),Z5729,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z7113 u108 108),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R u127 Z3152 127),(R Z4769 u84 84)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6126 u94 94),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2339,(R (R Z7488 u85 85) u118 118),Z2339,Z2339⟩,Z3320,(R Z4929 u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5155,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1412,Z6821,Z1412,Z1412⟩,(R (R Z2699 u84 84) u114 114),Z3651⟩,⟨⟨(R u1 Z426 1),Z5470,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u40 Z1824 40),(R (R Z6986 u70 70) u94 94),(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R (R Z2991 u26 26) u42 42),Z3859⟩,⟨⟨Z669,Z5760,Z669,Z669⟩,⟨(R u40 Z2053 40),(R Z7164 u108 108),(R u40 Z2053 40),(R u40 Z2053 40)⟩,Z3198,Z4848⟩,⟨⟨Z990,(R Z6486 u118 118),Z990,Z990⟩,⟨(R u106 Z2379 106),Z7620,(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3376,Z4993⟩⟩,⟨⟨⟨Z185,Z5192,Z185,Z185⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z6872 u118 118),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,(R Z2777 u22 22),Z3704⟩,⟨⟨(R u106 Z489 106),Z5654,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1892,(R Z7031 u70 70),Z1892,Z1892⟩,(R u127 Z3051 127),Z3886⟩,⟨⟨(R u15 Z727 15),Z5793,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u106 (R u98 Z2171 98) 106),(R (R Z7351 u94 94) u118 118),(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,(R u63 Z3239 63),Z4870⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),Z6671,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R Z7640 u94 94),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,Z3456,Z5023⟩⟩,⟨⟨⟨Z258,(R Z5260 u84 84),Z258,Z258⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6899 u70 70) u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z2852 127),Z3745⟩,⟨⟨(R u79 Z557 79),Z5706,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1923 u97 97),(R Z7079 u85 85),(R Z1923 u97 97),(R Z1923 u97 97)⟩,Z3106,Z4745⟩,⟨⟨(R u79 Z752 79),Z5835,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2241 u111 111),(R (R Z7441 u85 85) u94 94),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3264,(R Z4904 u84 84)⟩,⟨⟨(R Z1287 u81 81),(R (R Z6726 u70 70) u108 108),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u49 Z2546 49),(R (R Z7700 u94 94) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3539,(R Z5063 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5072 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z6733 u85 85),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u49 Z2606 49),(R Z7706 u94 94),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3560⟩,⟨⟨(R Z272 u22 22),(R Z5267 u84 84),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1630 u24 24),(R Z6931 u70 70),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u40 Z2871 40),Z3765⟩,⟨⟨Z580,Z5714,Z580,Z580⟩,⟨Z1934,Z7098,Z1934,Z1934⟩,(R Z3120 u108 108),(R Z4751 u84 84)⟩,⟨⟨(R u15 Z761 15),Z5866,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z2263 u42 42) u48 48),(R Z7464 u85 85),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,(R u63 Z3271 63),Z4913⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5139,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1390,Z6806,Z1390,Z1390⟩,⟨Z2668,(R (R Z7732 u94 94) u118 118),Z2668,Z2668⟩,Z3615⟩,⟨⟨(R u40 Z357 40),(R Z5300 u84 84),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1796,(R Z6970 u70 70),Z1796,Z1796⟩,(R u113 Z2955 113),Z3826⟩,⟨⟨(R u15 Z621 15),Z5741,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u40 Z2033 40),(R Z7119 u94 94),(R u40 Z2033 40),(R u40 Z2033 40)⟩,(R u127 Z3165 127),(R Z4775 u84 84)⟩,⟨⟨Z926,(R Z6234 u85 85),Z926,Z926⟩,⟨Z2356,Z7577,Z2356,Z2356⟩,Z3326,(R Z4936 u84 84)⟩⟩,⟨⟨⟨Z159,Z5162,Z159,Z159⟩,⟨(R u90 Z1423 90),(R Z6827 u118 118),(R u90 Z1423 90),(R u90 Z1423 90)⟩,(R u49 Z2707 49),Z3670⟩,⟨⟨(R u65 Z449 65),Z5598,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u40 Z1835 40),(R (R Z6991 u70 70) u94 94),(R u40 Z1835 40),(R u40 Z1835 40)⟩,(R u106 Z3003 106),Z3866⟩,⟨⟨Z688,Z5767,Z688,Z688⟩,⟨Z2096,Z7171,Z2096,Z2096⟩,Z3215,Z4854⟩,⟨⟨(R (R Z996 u18 18) u24 24),(R Z6531 u94 94),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u112 Z2388 112),(R Z7626 u108 108),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3413,Z5003⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u84 84),(R Z5238 u84 84),(R (R Z193 u66 66) u84 84),(R (R Z193 u66 66) u84 84)⟩,⟨Z1510,(R Z6877 u108 108),Z1510,Z1510⟩,(R u63 Z2815 63),Z3724⟩,⟨⟨(R u15 Z518 15),Z5669,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1900,(R (R Z7036 u70 70) u118 118),Z1900,Z1900⟩,(R u127 Z3063 127),(R Z4211 u84 84)⟩,⟨⟨(R u15 Z735 15),Z5806,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2189,(R Z7422 u85 85),Z2189,Z2189⟩,(R u127 Z3248 127),Z4877⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),Z6691,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u49 Z2514 49),(R Z7665 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3465,Z5031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5116,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u90 Z1337 90) u94 94),Z6744,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R u113 Z2623 113),(R (R Z7718 u94 94) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3577⟩,⟨⟨(R u15 Z309 15),(R Z5274 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z6941 u70 70) u85 85) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u88 Z2903 88),Z3793⟩,⟨⟨Z586,Z5719,Z586,Z586⟩,⟨Z1944,Z7103,Z1944,Z1944⟩,Z3124,Z4758⟩,⟨⟨(R u79 Z786 79),Z6027,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2295,(R (R Z7477 u85 85) u118 118),Z2295,Z2295⟩,(R u127 (R u112 Z3293 112) 127),Z4920⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5146,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1399,(R Z6813 u108 108),Z1399,Z1399⟩,⟨Z2679,(R (R Z7844 u108 108) u118 118),Z2679,Z2679⟩,Z3619⟩,⟨⟨(R u88 Z385 88),(R Z5305 u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1808,(R Z6976 u70 70),Z1808,Z1808⟩,Z2965,Z3842⟩,⟨⟨(R u79 Z646 79),Z5750,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u40 Z2040 40),(R (R Z7126 u94 94) u118 118),(R u40 Z2040 40),(R u40 Z2040 40)⟩,Z3182,(R Z4781 u84 84)⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z6286 u118 118),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R (R Z2369 u42 42) u48 48),(R Z7584 u94 94),(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,Z3353,Z4980⟩⟩,⟨⟨⟨Z163,Z5167,Z163,Z163⟩,⟨(R u90 Z1433 90),(R Z6833 u94 94),(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R (R Z2750 u85 85) u118 118),Z3691⟩,⟨⟨Z459,Z5614,Z459,Z459⟩,⟨(R u98 Z1847 98),(R Z7015 u70 70),(R u98 Z1847 98),(R u98 Z1847 98)⟩,Z3018,Z3875⟩,⟨⟨Z694,Z5781,Z694,Z694⟩,⟨(R Z2108 u42 42),(R Z7332 u94 94),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R (R Z3227 u94 94) u118 118),Z4859⟩,⟨⟨Z1129,(R Z6595 u118 118),Z1129,Z1129⟩,⟨(R u106 Z2392 106),Z7631,(R u106 Z2392 106),(R u106 Z2392 106)⟩,Z3420,Z5010⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5248 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6883 u118 118),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u127 Z2837 127),Z3729⟩,⟨⟨(R u79 Z543 79),Z5678,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1911,(R Z7066 u118 118),Z1911,Z1911⟩,Z3086,(R Z4734 u84 84)⟩,⟨⟨(R u79 Z743 79),Z5815,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2212,(R (R Z7429 u85 85) u108 108),Z2212,Z2212⟩,(R u127 Z3253 127),Z4889⟩,⟨⟨(R Z1259 u26 26),(R Z6711 u118 118),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2524 49),(R (R Z7680 u108 108) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3508,Z5045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5127,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1366,(R Z6768 u94 94),Z1366,Z1366⟩,⟨(R u113 Z2635 113),(R (R Z7724 u94 94) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3591⟩,⟨⟨(R u79 Z334 79),(R Z5279 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R Z6959 u70 70),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,(R u49 Z2921 49),Z3799⟩,⟨⟨Z599,Z5724,Z599,Z599⟩,⟨(R u40 Z1978 40),(R Z7107 u94 94),(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R u63 Z3128 63),Z4763⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R (R Z6095 u70 70) u118 118),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨Z2319,(R (R Z7484 u85 85) u118 118),Z2319,Z2319⟩,(R u127 (R u112 Z3300 112) 127),(R Z4926 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5151,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1403,Z6817,Z1403,Z1403⟩,⟨(R (R Z2695 u84 84) u114 114),Z7850,(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,Z3645⟩,⟨⟨(R u1 Z408 1),(R Z5312 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1815 u97 97),(R (R Z6980 u70 70) u118 118),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R (R Z2988 u26 26) u42 42),Z3848⟩,⟨⟨(R u79 Z658 79),Z5755,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u40 Z2049 40),(R Z7150 u118 118),(R u40 Z2049 40),(R u40 Z2049 40)⟩,Z3195,Z4836⟩,⟨⟨Z978,(R Z6441 u118 118),Z978,Z978⟩,⟨(R u112 (R u106 Z2375 106) 112),(R Z7603 u118 118),(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,Z3372,Z4990⟩⟩,⟨⟨⟨Z167,Z5181,Z167,Z167⟩,⟨Z1452,(R (R Z6837 u94 94) u118 118),Z1452,Z1452⟩,Z2774,Z3699⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z5627,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z7028 u70 70) u108 108),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R u127 Z3045 127),Z3881⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z5788,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R Z2135 u97 97),(R (R Z7348 u94 94) u108 108),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u63 Z3235 63),Z4866⟩,⟨⟨(R u88 Z1162 88),(R Z6655 u108 108),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112),(R Z7637 u94 94),(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112)⟩,Z3439,Z5019⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5257 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6890 u70 70) u94 94),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u127 Z2847 127),Z3739⟩,⟨⟨(R u79 Z551 79),Z5695,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1919 u97 97),(R (R Z7071 u85 85) u94 94),(R Z1919 u97 97),(R Z1919 u97 97)⟩,Z3094,Z4741⟩,⟨⟨(R u79 Z748 79),Z5829,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z7436 u85 85) u94 94),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,(R u127 Z3259 127),Z4896⟩,⟨⟨(R u90 Z1265 90),(R Z6718 u70 70),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),Z7686,(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114)⟩,Z3524,(R Z5060 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5135,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1381,(R (R Z6788 u85 85) u108 108),Z1381,Z1381⟩,⟨Z2664,(R (R Z7728 u94 94) u118 118),Z2664,Z2664⟩,Z3602⟩,⟨⟨(R u79 Z343 79),(R Z5284 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1786,(R (R Z6966 u70 70) u108 108),Z1786,Z1786⟩,(R u113 Z2946 113),Z3814⟩,⟨⟨(R Z614 u108 108),Z5730,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R (R Z2027 u104 104) u111 111),Z7114,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R u127 Z3154 127),(R Z4771 u84 84)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6162 u118 118),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2344 u111 111),(R Z7567 u94 94),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3322,(R Z4931 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5156,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1413,Z6823,Z1413,Z1413⟩,Z2700,Z3661⟩,⟨⟨(R u65 Z434 65),Z5471,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u40 Z1825 40),(R (R (R Z6987 u70 70) u94 94) u108 108),(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z2992,Z3860⟩,⟨⟨Z671,Z5762,Z671,Z671⟩,⟨(R (R u40 Z2054 40) u48 48),(R (R Z7165 u108 108) u118 118),(R (R u40 Z2054 40) u48 48),(R (R u40 Z2054 40) u48 48)⟩,Z3199,Z4849⟩,⟨⟨(R (R Z991 u18 18) u24 24),(R Z6487 u118 118),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u106 Z2380 106),(R Z7621 u118 118),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3378,Z4999⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R Z5211 u84 84),(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨(R Z1496 u94 94),Z6873,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R Z2778 u22 22),Z3706⟩,⟨⟨(R u90 Z497 90),Z5655,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1893,(R (R Z7032 u70 70) u118 118),Z1893,Z1893⟩,(R u127 Z3056 127),(R Z4055 u84 84)⟩,⟨⟨(R u15 Z730 15),Z5794,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u106 (R u98 Z2179 98) 106),(R Z7352 u94 94),(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,(R u63 Z3241 63),Z4871⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R Z6675 u108 108),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112),(R (R Z7641 u94 94) u118 118),(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112)⟩,Z3458,Z5024⟩⟩,⟨⟨⟨Z262,(R Z5262 u84 84),Z262,Z262⟩,⟨Z1606,(R Z6900 u70 70),Z1606,Z1606⟩,Z2855,Z3746⟩,⟨⟨Z562,Z5707,Z562,Z562⟩,⟨Z1924,(R (R Z7080 u85 85) u118 118),Z1924,Z1924⟩,Z3108,Z4746⟩,⟨⟨(R u79 Z754 79),Z5836,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2250,(R (R Z7443 u85 85) u94 94),Z2250,Z2250⟩,(R u63 Z3265 63),Z4909⟩,⟨⟨(R u90 (R u82 Z1316 82) 90),(R Z6727 u70 70),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2594,(R Z7701 u94 94),Z2594,Z2594⟩,Z3540,(R Z5064 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19716 ok19716)
